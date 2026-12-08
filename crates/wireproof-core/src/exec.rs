//! Bounded subprocess execution: hard wall-clock timeout, output byte caps and
//! process-group kill, shared by the Lean driver, the command ingestor and the
//! numeric sandbox.
//!
//! The child is started in its own process group (Unix) so that a timeout or an
//! output overflow kills the whole tree, not just the direct child.

use std::io::Read;
use std::process::{Child, Command, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

/// Limits for [`run_bounded`].
#[derive(Debug, Clone, Copy)]
pub struct ExecLimits {
    /// Hard wall-clock limit; the process group is killed when it expires.
    pub timeout: Duration,
    /// Maximum bytes captured per stream; exceeding it kills the process group.
    pub max_output_bytes: usize,
}

/// Captured result of a bounded run.
#[derive(Debug, Clone)]
pub struct ExecOutput {
    /// Exit code, when the process exited normally.
    pub exit_code: Option<i32>,
    /// Terminating signal (Unix), when killed by one.
    pub signal: Option<i32>,
    /// Captured stdout (at most `max_output_bytes`).
    pub stdout: Vec<u8>,
    /// Captured stderr (at most `max_output_bytes`).
    pub stderr: Vec<u8>,
    /// Whether stdout exceeded the cap.
    pub stdout_truncated: bool,
    /// Whether stderr exceeded the cap.
    pub stderr_truncated: bool,
    /// Whether the timeout fired.
    pub timed_out: bool,
    /// Wall-clock duration.
    pub elapsed: Duration,
}

impl ExecOutput {
    /// Exited normally with status 0, no timeout, no truncation.
    pub fn success(&self) -> bool {
        self.exit_code == Some(0)
            && !self.timed_out
            && !self.stdout_truncated
            && !self.stderr_truncated
    }

    /// Lossy UTF-8 stdout.
    pub fn stdout_text(&self) -> String {
        String::from_utf8_lossy(&self.stdout).into_owned()
    }

    /// Lossy UTF-8 stderr.
    pub fn stderr_text(&self) -> String {
        String::from_utf8_lossy(&self.stderr).into_owned()
    }
}

const POLL: Duration = Duration::from_millis(5);
const READER_GRACE: Duration = Duration::from_secs(2);

/// Spawns `cmd` with null stdin and piped stdout/stderr and waits at most
/// `limits.timeout`. Stdio configuration on `cmd` is overwritten.
pub fn run_bounded(cmd: &mut Command, limits: &ExecLimits) -> std::io::Result<ExecOutput> {
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        cmd.process_group(0);
    }
    let start = Instant::now();
    let mut child = cmd.spawn()?;
    let overflow = Arc::new(AtomicBool::new(false));
    let stdout_rx = spawn_reader(
        child.stdout.take(),
        limits.max_output_bytes,
        overflow.clone(),
    );
    let stderr_rx = spawn_reader(
        child.stderr.take(),
        limits.max_output_bytes,
        overflow.clone(),
    );

    let mut timed_out = false;
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break status;
        }
        if overflow.load(Ordering::SeqCst) {
            kill_tree(&mut child);
            break child.wait()?;
        }
        if start.elapsed() >= limits.timeout {
            timed_out = true;
            kill_tree(&mut child);
            break child.wait()?;
        }
        thread::sleep(POLL);
    };

    let (stdout, stdout_truncated) = collect(stdout_rx);
    let (stderr, stderr_truncated) = collect(stderr_rx);
    #[cfg(unix)]
    let signal = {
        use std::os::unix::process::ExitStatusExt;
        status.signal()
    };
    #[cfg(not(unix))]
    let signal = None;
    Ok(ExecOutput {
        exit_code: status.code(),
        signal,
        stdout,
        stderr,
        stdout_truncated,
        stderr_truncated,
        timed_out,
        elapsed: start.elapsed(),
    })
}

type ReaderResult = (Vec<u8>, bool);

fn spawn_reader<R: Read + Send + 'static>(
    stream: Option<R>,
    cap: usize,
    overflow: Arc<AtomicBool>,
) -> mpsc::Receiver<ReaderResult> {
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || {
        let mut buf = Vec::new();
        let mut truncated = false;
        if let Some(mut s) = stream {
            let mut chunk = [0u8; 8192];
            loop {
                match s.read(&mut chunk) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => {
                        let room = cap.saturating_sub(buf.len());
                        if n > room {
                            buf.extend_from_slice(&chunk[..room]);
                            truncated = true;
                            overflow.store(true, Ordering::SeqCst);
                            break;
                        }
                        buf.extend_from_slice(&chunk[..n]);
                    }
                }
            }
        }
        let _ = tx.send((buf, truncated));
    });
    rx
}

fn collect(rx: mpsc::Receiver<ReaderResult>) -> ReaderResult {
    // A grandchild that escaped the process group may keep the pipe open; do
    // not wait for it forever.
    rx.recv_timeout(READER_GRACE).unwrap_or((Vec::new(), true))
}

/// Kills the child's whole process group (the child is not reaped yet, so its
/// pid — the group id — cannot have been recycled).
#[allow(unsafe_code)]
fn kill_tree(child: &mut Child) {
    #[cfg(unix)]
    {
        if let Ok(pgid) = i32::try_from(child.id()) {
            // SAFETY: killpg has no memory-safety preconditions; `pgid` is the id
            // of a process group we created and whose leader is still unreaped.
            unsafe {
                libc::killpg(pgid, libc::SIGKILL);
            }
        }
    }
    let _ = child.kill();
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    fn limits(secs: u64, cap: usize) -> ExecLimits {
        ExecLimits {
            timeout: Duration::from_secs(secs),
            max_output_bytes: cap,
        }
    }

    #[test]
    fn captures_output_and_status() {
        let out = run_bounded(
            Command::new("sh").args(["-c", "echo hello; echo oops >&2; exit 3"]),
            &limits(10, 1024),
        )
        .unwrap();
        assert_eq!(out.exit_code, Some(3));
        assert_eq!(out.stdout_text(), "hello\n");
        assert_eq!(out.stderr_text(), "oops\n");
        assert!(!out.timed_out && !out.success());
    }

    #[test]
    fn timeout_kills_the_process_group() {
        let start = Instant::now();
        let out = run_bounded(
            // The grandchild `sleep` holds stdout open; group kill must reap it.
            Command::new("sh").args(["-c", "sleep 30 & sleep 30; echo never"]),
            &ExecLimits {
                timeout: Duration::from_millis(300),
                max_output_bytes: 1024,
            },
        )
        .unwrap();
        assert!(out.timed_out);
        assert_eq!(out.exit_code, None);
        assert_eq!(out.signal, Some(libc::SIGKILL));
        assert!(
            start.elapsed() < Duration::from_secs(5),
            "{:?}",
            start.elapsed()
        );
        assert!(!out.stdout_text().contains("never"));
    }

    #[test]
    fn output_cap_kills_runaway_writers() {
        let start = Instant::now();
        let out = run_bounded(&mut Command::new("yes"), &limits(20, 4096)).unwrap();
        assert!(out.stdout_truncated);
        assert_eq!(out.stdout.len(), 4096);
        assert!(!out.success());
        assert!(start.elapsed() < Duration::from_secs(5));
    }

    #[test]
    fn missing_binary_is_an_io_error() {
        assert!(
            run_bounded(
                &mut Command::new("/nonexistent/wireproof-bin"),
                &limits(1, 10)
            )
            .is_err()
        );
    }
}
