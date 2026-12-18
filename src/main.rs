//! Waits for RAS disconnect notifications and redials the configured VPN
//! entry with `rasdial` when it is no longer connected. Shows a tray icon
//! with a "Pause" and an "Exit" menu while running. While paused,
//! disconnections are still logged but not redialled. Entries that only the
//! Azure VPN Client knows are dialled from its own phonebook.
//!
//! Usage: vpn-watch.exe "Entry name"
//! Log: %LOCALAPPDATA%\vpn-watch\vpn-watch.log

#![windows_subsystem = "windows"]

use std::ffi::OsString;
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::os::windows::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU32, Ordering};
use std::thread::{self, sleep};
use std::time::Duration;
use std::{mem, ptr};

use windows_sys::Win32::Foundation::{
    HWND, INVALID_HANDLE_VALUE, LPARAM, LRESULT, POINT, SYSTEMTIME, WAIT_OBJECT_0, WPARAM,
};
use windows_sys::Win32::NetworkManagement::Rras::{
    RASCN_Disconnection, RASCONNW, RasConnectionNotificationW, RasEnumConnectionsW,
};
use windows_sys::Win32::System::LibraryLoader::GetModuleHandleW;
use windows_sys::Win32::System::SystemInformation::GetLocalTime;
use windows_sys::Win32::System::Threading::{
    CreateEventW, INFINITE, SetEvent, WaitForSingleObject,
};
use windows_sys::Win32::UI::Shell::{
    NIF_ICON, NIF_MESSAGE, NIF_TIP, NIM_ADD, NIM_DELETE, NIM_MODIFY, NOTIFYICONDATAW,
    Shell_NotifyIconW,
};
use windows_sys::Win32::UI::WindowsAndMessaging::{
    AppendMenuW, CreateIconFromResourceEx, CreatePopupMenu, CreateWindowExW, DefWindowProcW,
    DestroyMenu, DestroyWindow, DispatchMessageW, GetCursorPos, GetMessageW, HICON,
    IDI_APPLICATION, LR_DEFAULTCOLOR, LoadIconW, MB_ICONERROR, MB_OK, MF_CHECKED, MF_STRING, MSG,
    MessageBoxW, PostQuitMessage, RegisterClassW, RegisterWindowMessageW, SetForegroundWindow,
    TPM_RIGHTBUTTON, TrackPopupMenu, TranslateMessage, WM_APP, WM_COMMAND, WM_DESTROY,
    WM_LBUTTONUP, WM_RBUTTONUP, WNDCLASSW,
};

const WM_TRAY: u32 = WM_APP + 1;
const ID_EXIT: usize = 1;
const ID_PAUSE: usize = 2;
const ICON_PNG: &[u8] = include_bytes!("../assets/icon.png");

static ENTRY: OnceLock<String> = OnceLock::new();
static PAUSED: AtomicBool = AtomicBool::new(false);
/// The RAS notification event; set on resume to wake the watcher.
static WATCH_EVENT: AtomicPtr<core::ffi::c_void> = AtomicPtr::new(ptr::null_mut());
static TASKBAR_CREATED: AtomicU32 = AtomicU32::new(0);
const ERROR_BUFFER_TOO_SMALL: u32 = 603;
const ERROR_CANNOT_FIND_PHONEBOOK_ENTRY: i32 = 623;
/// Phonebook of the Azure VPN Client, relative to %LOCALAPPDATA%.
const AZURE_VPN_PHONEBOOK: &str =
    r"Packages\Microsoft.AzureVpn_8wekyb3d8bbwe\LocalState\rasphone.pbk";
const CREATE_NO_WINDOW: u32 = 0x0800_0000;
/// Delays before each reconnect attempt; the last one repeats until success.
const RETRY_DELAYS_SECS: [u64; 5] = [3, 10, 30, 60, 300];

struct Logger(Option<File>);

impl Logger {
    fn open() -> Self {
        let file = std::env::var_os("LOCALAPPDATA").and_then(|base| {
            let dir = PathBuf::from(base).join("vpn-watch");
            fs::create_dir_all(&dir).ok()?;
            OpenOptions::new()
                .create(true)
                .append(true)
                .open(dir.join("vpn-watch.log"))
                .ok()
        });
        Logger(file)
    }

    fn log(&mut self, msg: &str) {
        let mut t: SYSTEMTIME = unsafe { mem::zeroed() };
        unsafe { GetLocalTime(&mut t) };
        let line = format!(
            "{:04}-{:02}-{:02} {:02}:{:02}:{:02} {msg}\n",
            t.wYear, t.wMonth, t.wDay, t.wHour, t.wMinute, t.wSecond
        );
        if let Some(f) = self.0.as_mut() {
            let _ = f.write_all(line.as_bytes());
        }
    }
}

/// Returns the names of all active RAS connections.
fn active_connections() -> Result<Vec<String>, u32> {
    let mut conns: Vec<RASCONNW> = Vec::new();
    let mut count = 0u32;
    let mut size = 0u32;
    loop {
        let n = (size as usize / mem::size_of::<RASCONNW>()).max(1);
        conns.resize_with(n, || {
            let mut c: RASCONNW = unsafe { mem::zeroed() };
            c.dwSize = mem::size_of::<RASCONNW>() as u32;
            c
        });
        size = (conns.len() * mem::size_of::<RASCONNW>()) as u32;
        let rc = unsafe { RasEnumConnectionsW(conns.as_mut_ptr(), &mut size, &mut count) };
        match rc {
            0 => break,
            ERROR_BUFFER_TOO_SMALL => continue,
            e => return Err(e),
        }
    }
    Ok(conns[..count as usize]
        .iter()
        .map(|c| {
            let len = c.szEntryName.iter().position(|&ch| ch == 0).unwrap_or(0);
            String::from_utf16_lossy(&c.szEntryName[..len])
        })
        .collect())
}

fn is_connected(entry: &str) -> bool {
    active_connections()
        .map(|names| names.iter().any(|n| n.eq_ignore_ascii_case(entry)))
        .unwrap_or(false)
}

fn azure_vpn_phonebook() -> Option<PathBuf> {
    let path = PathBuf::from(std::env::var_os("LOCALAPPDATA")?).join(AZURE_VPN_PHONEBOOK);
    path.is_file().then_some(path)
}

/// Runs `rasdial` for the entry and returns its exit code. Without a
/// phonebook, `rasdial` only searches the Windows default ones.
fn rasdial(entry: &str, phonebook: Option<&Path>) -> Result<Option<i32>, String> {
    let mut cmd = Command::new("rasdial");
    cmd.arg(entry);
    if let Some(pbk) = phonebook {
        let mut arg = OsString::from("/PHONEBOOK:");
        arg.push(pbk);
        cmd.arg(arg);
    }
    let out = cmd
        .creation_flags(CREATE_NO_WINDOW)
        .output()
        .map_err(|e| format!("cannot run rasdial: {e}"))?;
    Ok(out.status.code())
}

/// Dials the entry with its saved settings and credentials, falling back to
/// the Azure VPN Client phonebook if no default phonebook has the entry.
fn dial(entry: &str) -> Result<(), String> {
    let mut code = rasdial(entry, None)?;
    if code == Some(ERROR_CANNOT_FIND_PHONEBOOK_ENTRY)
        && let Some(pbk) = azure_vpn_phonebook()
    {
        code = rasdial(entry, Some(&pbk))?;
    }
    if code == Some(0) {
        Ok(())
    } else {
        Err(format!("rasdial exit code {code:?}"))
    }
}

fn is_paused() -> bool {
    PAUSED.load(Ordering::Relaxed)
}

fn reconnect(entry: &str, log: &mut Logger) {
    for attempt in 1.. {
        let delay = RETRY_DELAYS_SECS[(attempt - 1).min(RETRY_DELAYS_SECS.len() - 1)];
        sleep(Duration::from_secs(delay));
        if is_paused() {
            log.log("paused, reconnecting cancelled");
            return;
        }
        if is_connected(entry) {
            log.log("connected again (not by this tool)");
            return;
        }
        match dial(entry) {
            Ok(()) => {
                log.log(&format!("reconnected on attempt {attempt}"));
                return;
            }
            Err(e) => log.log(&format!("attempt {attempt} failed: {e}")),
        }
    }
}

/// Connects `entry` if needed, then blocks forever, redialling it whenever it
/// is disconnected.
fn watch(entry: &str, mut log: Logger) {
    log.log(&format!("watching \"{entry}\""));

    let event = unsafe { CreateEventW(ptr::null(), 0, 0, ptr::null()) };
    if event.is_null() {
        log.log("CreateEventW failed");
        std::process::exit(1);
    }
    // INVALID_HANDLE_VALUE: notify on disconnection of any RAS connection.
    let rc =
        unsafe { RasConnectionNotificationW(INVALID_HANDLE_VALUE, event, RASCN_Disconnection) };
    if rc != 0 {
        log.log(&format!("RasConnectionNotificationW failed: {rc}"));
        std::process::exit(1);
    }
    WATCH_EVENT.store(event, Ordering::Relaxed);

    // Registered before connecting, so a drop during the first dial is not missed.
    if !is_connected(entry) {
        log.log("not connected at start, connecting");
        reconnect(entry, &mut log);
    }

    loop {
        if unsafe { WaitForSingleObject(event, INFINITE) } != WAIT_OBJECT_0 {
            log.log("wait failed");
            std::process::exit(1);
        }
        if is_connected(entry) {
            continue;
        }
        if is_paused() {
            log.log("disconnected, paused: not reconnecting");
            continue;
        }
        log.log("disconnected, reconnecting");
        reconnect(entry, &mut log);
    }
}

fn wide(s: &str) -> Vec<u16> {
    s.encode_utf16().chain(Some(0)).collect()
}

/// Creates the icon from the embedded PNG (Windows accepts PNG data as an
/// icon resource), falling back to the default application icon.
fn tray_icon() -> HICON {
    // 0x0003_0000: the icon resource format version Windows expects.
    let icon = unsafe {
        CreateIconFromResourceEx(
            ICON_PNG.as_ptr(),
            ICON_PNG.len() as u32,
            1,
            0x0003_0000,
            0,
            0,
            LR_DEFAULTCOLOR,
        )
    };
    if icon.is_null() {
        unsafe { LoadIconW(ptr::null_mut(), IDI_APPLICATION) }
    } else {
        icon
    }
}

fn tooltip() -> Vec<u16> {
    let entry = ENTRY.get().map(String::as_str).unwrap_or("");
    let suffix = if is_paused() { " (paused)" } else { "" };
    wide(&format!("VPN-Watch: {entry}{suffix}"))
}

/// Adds, updates or removes the tray icon of `hwnd`.
fn set_tray_icon(hwnd: HWND, action: u32) {
    let mut nid: NOTIFYICONDATAW = unsafe { mem::zeroed() };
    nid.cbSize = mem::size_of::<NOTIFYICONDATAW>() as u32;
    nid.hWnd = hwnd;
    nid.uID = 1;
    if action == NIM_ADD {
        nid.uFlags = NIF_ICON | NIF_MESSAGE;
        nid.uCallbackMessage = WM_TRAY;
        nid.hIcon = tray_icon();
    }
    if action != NIM_DELETE {
        nid.uFlags |= NIF_TIP;
        let tip = tooltip();
        let n = tip.len().min(nid.szTip.len() - 1);
        nid.szTip[..n].copy_from_slice(&tip[..n]);
    }
    unsafe { Shell_NotifyIconW(action, &nid) };
}

fn show_menu(hwnd: HWND) {
    unsafe {
        let menu = CreatePopupMenu();
        let pause_flags = if is_paused() {
            MF_STRING | MF_CHECKED
        } else {
            MF_STRING
        };
        AppendMenuW(menu, pause_flags, ID_PAUSE, wide("Pause").as_ptr());
        AppendMenuW(menu, MF_STRING, ID_EXIT, wide("Exit").as_ptr());
        let mut pt = POINT { x: 0, y: 0 };
        GetCursorPos(&mut pt);
        // Required so the menu closes when clicking elsewhere.
        SetForegroundWindow(hwnd);
        TrackPopupMenu(menu, TPM_RIGHTBUTTON, pt.x, pt.y, 0, hwnd, ptr::null());
        DestroyMenu(menu);
    }
}

fn toggle_pause(hwnd: HWND) {
    let paused = !PAUSED.fetch_xor(true, Ordering::Relaxed);
    let mut log = Logger::open();
    if paused {
        log.log("paused");
    } else {
        log.log("resumed");
        // Wake the watcher so it redials if the entry dropped while paused.
        let event = WATCH_EVENT.load(Ordering::Relaxed);
        if !event.is_null() {
            unsafe { SetEvent(event) };
        }
    }
    set_tray_icon(hwnd, NIM_MODIFY);
}

unsafe extern "system" fn wnd_proc(
    hwnd: HWND,
    msg: u32,
    wparam: WPARAM,
    lparam: LPARAM,
) -> LRESULT {
    match msg {
        WM_TRAY => {
            let event = lparam as u32;
            if event == WM_RBUTTONUP || event == WM_LBUTTONUP {
                show_menu(hwnd);
            }
            0
        }
        WM_COMMAND if wparam & 0xffff == ID_EXIT => {
            unsafe { DestroyWindow(hwnd) };
            0
        }
        WM_COMMAND if wparam & 0xffff == ID_PAUSE => {
            toggle_pause(hwnd);
            0
        }
        WM_DESTROY => {
            set_tray_icon(hwnd, NIM_DELETE);
            unsafe { PostQuitMessage(0) };
            0
        }
        // Explorer was restarted: the icon is gone and must be added again.
        m if m != 0 && m == TASKBAR_CREATED.load(Ordering::Relaxed) => {
            set_tray_icon(hwnd, NIM_ADD);
            0
        }
        _ => unsafe { DefWindowProcW(hwnd, msg, wparam, lparam) },
    }
}

/// Shows the tray icon and runs the message loop until "Exit" is chosen.
fn run_tray() {
    unsafe {
        TASKBAR_CREATED.store(
            RegisterWindowMessageW(wide("TaskbarCreated").as_ptr()),
            Ordering::Relaxed,
        );
        let class_name = wide("VpnWatchTray");
        let mut wc: WNDCLASSW = mem::zeroed();
        wc.lpfnWndProc = Some(wnd_proc);
        wc.hInstance = GetModuleHandleW(ptr::null());
        wc.lpszClassName = class_name.as_ptr();
        RegisterClassW(&wc);
        // A hidden top-level window (not message-only) so that it receives
        // the TaskbarCreated broadcast.
        let hwnd = CreateWindowExW(
            0,
            class_name.as_ptr(),
            class_name.as_ptr(),
            0,
            0,
            0,
            0,
            0,
            ptr::null_mut(),
            ptr::null_mut(),
            wc.hInstance,
            ptr::null(),
        );
        set_tray_icon(hwnd, NIM_ADD);

        let mut msg: MSG = mem::zeroed();
        while GetMessageW(&mut msg, ptr::null_mut(), 0, 0) > 0 {
            TranslateMessage(&msg);
            DispatchMessageW(&msg);
        }
    }
}

fn main() {
    let Some(entry) = std::env::args().nth(1) else {
        // No console (windows subsystem), so tell the user in a message box.
        Logger::open().log("no VPN entry given, exiting");
        unsafe {
            MessageBoxW(
                ptr::null_mut(),
                wide("Usage: vpn-watch.exe \"Entry name\"").as_ptr(),
                wide("VPN-Watch").as_ptr(),
                MB_OK | MB_ICONERROR,
            )
        };
        std::process::exit(2);
    };
    let _ = ENTRY.set(entry.clone());

    let log = Logger::open();
    thread::spawn(move || watch(&entry, log));
    run_tray();
    Logger::open().log("exit");
}
