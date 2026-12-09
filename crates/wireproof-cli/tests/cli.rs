//! End-to-end tests of the `wireproof` binary on `examples/thermal_beam`.
//! Offline: the Lean steps use `--mock-pass` / `--mock-lean` (the statement
//! lock is still enforced); live Lean runs are `#[ignore]`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::Value;
use wireproof_core::graph::Composition;
use wireproof_lean::{emit_lean, verify_statement_lock};

fn bin() -> Command {
    Command::new(env!("CARGO_BIN_EXE_wireproof"))
}

fn example() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/thermal_beam")
}

fn copy_tree(src: &Path, dst: &Path) {
    fs::create_dir_all(dst).unwrap();
    for entry in fs::read_dir(src).unwrap() {
        let entry = entry.unwrap();
        if entry.file_name().to_string_lossy().starts_with('.') {
            continue;
        }
        let to = dst.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_tree(&entry.path(), &to);
        } else {
            fs::copy(entry.path(), &to).unwrap();
        }
    }
}

struct Sandbox {
    _tmp: tempfile::TempDir,
    root: PathBuf,
    ex: PathBuf,
}

impl Sandbox {
    fn new() -> Self {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().to_path_buf();
        let ex = root.join("thermal_beam");
        copy_tree(&example(), &ex);
        Self {
            _tmp: tmp,
            root,
            ex,
        }
    }

    fn p(&self, rel: &str) -> String {
        self.ex.join(rel).to_string_lossy().into_owned()
    }

    fn out(&self, name: &str) -> String {
        self.root.join(name).to_string_lossy().into_owned()
    }
}

fn run(args: &[&str]) -> Output {
    let out = bin().args(args).output().unwrap();
    eprintln!(
        "$ wireproof {}\n{}{}",
        args.join(" "),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    out
}

fn ok(args: &[&str]) -> String {
    let out = run(args);
    assert_eq!(out.status.code(), Some(0), "wireproof {}", args.join(" "));
    String::from_utf8(out.stdout).unwrap()
}

fn json(args: &[&str]) -> Value {
    serde_json::from_str(&ok(args)).unwrap()
}

/// Whether the numeric sandbox (fixed PATH) can find python3.
fn python_available() -> bool {
    wireproof_runner::SAFE_PATH
        .split(':')
        .any(|d| Path::new(d).join("python3").is_file())
}

const CHILD: &str = "registry/compositions/thermal_stiffened_beam.json";
const DIFF: &str = "registry/mutations/thermal_stiffened_beam.diff.json";

#[test]
fn init_and_doctor() {
    let sb = Sandbox::new();
    let reg = sb.out("reg");
    ok(&["init", &reg]);
    for f in [
        "index.jsonl",
        "objects",
        "maps",
        "compositions",
        "mutations",
    ] {
        assert!(Path::new(&reg).join(f).exists(), "{f} missing");
    }
    let report = json(&["doctor", "--json"]);
    let tools: Vec<&str> = report
        .as_array()
        .unwrap()
        .iter()
        .map(|t| t["tool"].as_str().unwrap())
        .collect();
    assert_eq!(tools, ["lean", "lake", "python3"]);
}

#[test]
fn validate_mutate_draw_reproduce_the_checked_in_artifacts() {
    let sb = Sandbox::new();
    for c in [
        "registry/compositions/beam_flexure.json",
        "registry/compositions/thermal_expansion.json",
        CHILD,
    ] {
        let r = json(&["validate", &sb.p(c), "--json"]);
        assert_eq!(r["ok"], true, "{c}");
        assert_eq!(r["error_count"], 0);
    }
    let child = sb.out("child.json");
    let diff = sb.out("diff.json");
    let text = ok(&[
        "mutate",
        &sb.p("registry/compositions/beam_flexure.json"),
        "--with",
        &sb.p("registry/compositions/thermal_expansion.json"),
        "--op",
        &sb.p("registry/mutations/thermal_stiffened_beam.json"),
        "--out",
        &child,
        "--diff-out",
        &diff,
    ]);
    assert!(text.contains("validation: ok"));
    assert_eq!(fs::read(&child).unwrap(), fs::read(sb.p(CHILD)).unwrap());
    assert_eq!(fs::read(&diff).unwrap(), fs::read(sb.p(DIFF)).unwrap());

    let svg = sb.out("child.svg");
    ok(&["draw", &child, "--diff", &diff, "--out", &svg]);
    assert_eq!(
        fs::read(&svg).unwrap(),
        fs::read(sb.p("thermal_stiffened_beam.svg")).unwrap(),
        "SVG rendering is not deterministic or the checked-in diagram is stale"
    );
    // A diff for another composition is refused.
    let out = run(&[
        "draw",
        &sb.p("registry/compositions/beam_flexure.json"),
        "--diff",
        &diff,
        "--out",
        &svg,
    ]);
    assert_eq!(out.status.code(), Some(2));

    // Single-op mutations work without a plan.
    let op = sb.out("op.json");
    fs::write(
        &op,
        r#"{"op": "expose_output", "node": "rigidity", "port": "D"}"#,
    )
    .unwrap();
    ok(&[
        "mutate",
        &sb.p("registry/compositions/beam_flexure.json"),
        "--op",
        &op,
        "--out",
        &sb.out("single.json"),
    ]);
}

#[test]
fn emit_and_verify_enforce_the_statement_lock() {
    let sb = Sandbox::new();
    let lean = sb.out("child.lean");
    let lock = sb.out("lock.json");
    let text = ok(&[
        "emit-lean",
        &sb.p(CHILD),
        "--out",
        &lean,
        "--manifest",
        &lock,
    ]);
    assert!(text.contains("10 locked theorem(s)"));
    let manifest: wireproof_lean::StatementLockManifest =
        serde_json::from_str(&fs::read_to_string(&lock).unwrap()).unwrap();
    // The checked-in proofs keep every emitted statement.
    let proofs = fs::read_to_string(sb.p("coupled_beam.lean")).unwrap();
    verify_statement_lock(&manifest, &proofs).unwrap();
    let comp: Composition =
        serde_json::from_str(&fs::read_to_string(sb.p(CHILD)).unwrap()).unwrap();
    assert_eq!(emit_lean(&comp).unwrap().manifest, manifest);
    assert!(!proofs.contains("sorry"));

    let cert = json(&[
        "verify",
        &sb.p(CHILD),
        "--lean-file",
        &sb.p("coupled_beam.lean"),
        "--mock-pass",
        "--json",
        "--out",
        &sb.out("cert.json"),
    ]);
    assert_eq!(cert["passed"], true);
    assert_eq!(cert["theorems"].as_array().unwrap().len(), 10);
    assert_eq!(cert["statement_lock_digest"], manifest.digest());

    // Tampering is rejected before any verifier runs (even the mock).
    for (from, to) in [
        (
            "1 ≤ thermal_stiffening.D_eff D0 k eps_th / D0",
            "0 ≤ thermal_stiffening.D_eff D0 k eps_th / D0",
        ),
        (
            "0 < D0 → 0 ≤ k → 0 ≤ eps_th → 1 ≤",
            "0 ≤ k → 0 ≤ eps_th → 1 ≤",
        ),
        ("  intro E I hE hI\n  exact Rat.mul_pos hE hI", "  sorry"),
        ("theorem rigidity_pos", "theorem rigidity_pos'"),
        ("  D0 * (1 + k * eps_th)", "  D0 * (2 + k * eps_th)"),
    ] {
        assert!(proofs.contains(from), "fixture drifted: {from}");
        let bad = sb.out("bad.lean");
        fs::write(&bad, proofs.replacen(from, to, 1)).unwrap();
        let out = run(&["verify", &sb.p(CHILD), "--lean-file", &bad, "--mock-pass"]);
        assert_eq!(
            out.status.code(),
            Some(1),
            "accepted tampering {from:?} -> {to:?}"
        );
        assert!(String::from_utf8_lossy(&out.stdout).contains("REJECTED"));
    }
}

#[test]
fn bench_faults_and_rank_connections() {
    let sb = Sandbox::new();
    let r = json(&["bench-faults", &sb.p(CHILD), "--json"]);
    assert_eq!(r["meets_target"], true);
    assert_eq!(r["detection_rate"], 1.0);
    assert_eq!(r["false_positive_rate"], 0.0);
    let r = json(&[
        "rank-connections",
        &sb.p("registry"),
        "--top",
        "3",
        "--certified",
        "beam_rigidity",
        "--certified",
        "tip_deflection",
        "--json",
    ]);
    assert_eq!(r["map_count"], 4);
    assert_eq!(r["ranked"].as_array().unwrap().len(), 3);
    assert!(r["pruning_efficiency"].as_f64().unwrap() > 0.5);
    assert_eq!(r["ranked"][0]["src_map"], "beam_rigidity");
    assert_eq!(r["ranked"][0]["dst_map"], "tip_deflection");
}

#[test]
fn numeric_check_passes_and_is_bound_to_the_child() {
    if !python_available() {
        eprintln!(
            "skipping: python3 not found on {}",
            wireproof_runner::SAFE_PATH
        );
        return;
    }
    let sb = Sandbox::new();
    let receipt = sb.out("receipt.json");
    let text = ok(&[
        "test-numeric",
        &sb.p("check_spec.json"),
        "--composition",
        &sb.p(CHILD),
        "--out",
        &receipt,
    ]);
    assert!(text.starts_with("PASSED"));
    let r: Value = serde_json::from_str(&fs::read_to_string(&receipt).unwrap()).unwrap();
    let ratio = r["metrics"]
        .as_array()
        .unwrap()
        .iter()
        .find(|m| m["metric"] == "stiffness_ratio_fd")
        .unwrap();
    assert!((ratio["observed"].as_f64().unwrap() - 1.045).abs() < 1e-6);
    // Bound to the child, not to a parent.
    let out = run(&[
        "test-numeric",
        &sb.p("check_spec.json"),
        "--composition",
        &sb.p("registry/compositions/beam_flexure.json"),
    ]);
    assert_eq!(out.status.code(), Some(2));
}

#[test]
fn host_secrets_never_reach_a_numeric_check() {
    let sb = Sandbox::new();
    let canary = "sk-wireproof-e2e-canary-41c7";
    let spec = serde_json::json!({
        "id": "canary",
        "composition_digest": "0".repeat(64),
        "command": ["sh", "-c",
            "n=$(env | grep -c 'sk-wireproof-e2e-canary'); \
             k=$(env | grep -c -E '^(OPENAI_API_KEY|AWS_SECRET_ACCESS_KEY|WIREPROOF_E2E_SECRET)='); \
             echo \"{\\\"metrics\\\": {\\\"leaked_values\\\": $n, \\\"leaked_keys\\\": $k}}\""],
        "expectations": [
            {"metric": "leaked_values", "min_bound": 0, "max_bound": 0},
            {"metric": "leaked_keys", "min_bound": 0, "max_bound": 0}
        ]
    });
    let spec_path = sb.out("canary.json");
    fs::write(&spec_path, spec.to_string()).unwrap();
    let receipt = sb.out("canary_receipt.json");
    let out = bin()
        .args(["test-numeric", &spec_path, "--out", &receipt])
        .env("OPENAI_API_KEY", canary)
        .env("AWS_SECRET_ACCESS_KEY", canary)
        .env("WIREPROOF_E2E_SECRET", canary)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(0), "{stdout}");
    let r: Value = serde_json::from_str(&fs::read_to_string(&receipt).unwrap()).unwrap();
    for m in r["metrics"].as_array().unwrap() {
        assert_eq!(m["observed"], 0.0, "{m}");
    }
    assert!(!fs::read_to_string(&receipt).unwrap().contains(canary));
}

/// `wireproof test-numeric check_spec.json` / `run workflow.toml` from inside
/// the example directory: a bare file name has an empty parent directory.
#[test]
fn bare_file_names_resolve_against_the_current_directory() {
    let sb = Sandbox::new();
    let child: Value = serde_json::from_str(&fs::read_to_string(sb.p(CHILD)).unwrap()).unwrap();
    let digest = serde_json::from_value::<Composition>(child)
        .unwrap()
        .content_digest();
    let spec = serde_json::json!({
        "id": "bare",
        "composition_digest": digest,
        "command": ["sh", "-c",
            "test -f check_beam.py && echo '{\"metrics\": {\"staged\": 1}}'"],
        "expectations": [{"metric": "staged", "min_bound": 1, "max_bound": 1}],
        "stage_files": ["check_beam.py"]
    });
    fs::write(sb.p("bare_spec.json"), spec.to_string()).unwrap();
    let workflow = fs::read_to_string(sb.p("workflow.toml"))
        .unwrap()
        .replace("spec = \"check_spec.json\"", "spec = \"bare_spec.json\"");
    assert!(workflow.contains("bare_spec.json"));
    fs::write(sb.p("bare.toml"), workflow).unwrap();

    let in_example = |args: &[&str]| {
        let out = bin().args(args).current_dir(&sb.ex).output().unwrap();
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.status.code(), Some(0), "wireproof {args:?}\n{text}");
        text
    };
    let text = in_example(&["test-numeric", "bare_spec.json", "--composition", CHILD]);
    assert!(text.starts_with("PASSED"), "{text}");
    let run_dir = sb.out("bare_run");
    let text = in_example(&["run", "bare.toml", "--mock-lean", "--run-dir", &run_dir]);
    assert!(text.contains("COMPLETED"), "{text}");
}

#[test]
fn run_pauses_resumes_and_refuses_to_overwrite() {
    let sb = Sandbox::new();
    let wf = sb.p("workflow.toml");
    let run_dir = sb.out("run");
    let text = ok(&[
        "run",
        &wf,
        "--mock-lean",
        "--run-dir",
        &run_dir,
        "--until",
        "lean_emitted",
    ]);
    assert!(text.contains("PAUSED after `lean_emitted`"), "{text}");
    let resumed = run(&["run", &wf, "--mock-lean", "--run-dir", &run_dir, "--resume"]);
    let stdout = String::from_utf8_lossy(&resumed.stdout);
    if python_available() {
        assert_eq!(resumed.status.code(), Some(0), "{stdout}");
        assert!(stdout.contains("COMPLETED"), "{stdout}");
        let state: Value = serde_json::from_str(
            &fs::read_to_string(Path::new(&run_dir).join("run_state.json")).unwrap(),
        )
        .unwrap();
        assert_eq!(state["status"]["status"], "completed");
        assert_eq!(state["resumed"], 1);
        assert_eq!(state["history"].as_array().unwrap().len(), 5);
        assert!(Path::new(&run_dir).join("registry/index.jsonl").exists());
    } else {
        // Without python3 the numeric stage fails transiently and stays resumable.
        assert_eq!(resumed.status.code(), Some(1), "{stdout}");
        assert!(stdout.contains("transient, resumable"), "{stdout}");
    }
    // Recorded runs are never overwritten by a fresh run.
    let again = run(&["run", &wf, "--mock-lean", "--run-dir", &run_dir]);
    assert_eq!(again.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&again.stderr).contains("already exists"));
    // Swapping the verifier on resume is refused.
    let swapped = run(&["run", &wf, "--run-dir", &run_dir, "--resume"]);
    assert_eq!(swapped.status.code(), Some(2));
}

#[test]
fn exit_codes_distinguish_failures_from_errors() {
    let sb = Sandbox::new();
    let mut comp: Value = serde_json::from_str(
        &fs::read_to_string(sb.p("registry/compositions/beam_flexure.json")).unwrap(),
    )
    .unwrap();
    comp["maps"]["tip_deflection"]["inputs"][2]["dimension"] = serde_json::json!({"length": 1});
    let bad = sb.out("bad.json");
    fs::write(&bad, comp.to_string()).unwrap();
    let out = run(&["validate", &bad]);
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out.stdout).contains("DimensionMismatch"));
    assert_eq!(
        run(&["validate", &sb.out("missing.json")]).status.code(),
        Some(2)
    );
    assert_eq!(run(&["frobnicate"]).status.code(), Some(2));
}

/// `WIREPROOF_LEAN_BIN=/path/to/lean cargo test -p wireproof-cli -- --ignored`
#[test]
#[ignore = "requires a Lean 4 toolchain"]
fn live_lean_verifies_the_worked_example() {
    let lean = std::env::var("WIREPROOF_LEAN_BIN").unwrap_or_else(|_| "lean".into());
    let sb = Sandbox::new();
    let text = ok(&[
        "verify",
        &sb.p(CHILD),
        "--lean-file",
        &sb.p("coupled_beam.lean"),
        "--lean",
        &lean,
    ]);
    assert!(text.starts_with("VERIFIED 10 theorem(s)"), "{text}");
    for parent in ["beam_flexure", "thermal_expansion"] {
        let p = sb.p(&format!("registry/compositions/{parent}.json"));
        assert!(ok(&["verify", &p, "--lean", &lean]).starts_with("VERIFIED"));
    }
    // The emitter's default `grind` proofs do not suffice for the child:
    // this is what the proof-repair loop is for.
    let out = run(&["verify", &sb.p(CHILD), "--lean", &lean]);
    assert_eq!(out.status.code(), Some(1));
    if python_available() {
        let run_dir = sb.out("live-run");
        let text = ok(&[
            "run",
            &sb.p("workflow.toml"),
            "--lean",
            &lean,
            "--run-dir",
            &run_dir,
        ]);
        assert!(text.contains("COMPLETED"), "{text}");
    }
}

/// `extract`, `register` and `repair`, fully offline: the LLM is a loopback
/// HTTP server on 127.0.0.1 answering scripted chat completions.
mod library_commands {
    use std::collections::BTreeMap;
    use std::io::{BufRead, BufReader, Read, Write};
    use std::net::TcpListener;
    use std::sync::mpsc;
    use std::thread;
    use std::time::{Duration, Instant};

    use serde_json::json;
    use wireproof_core::graph::LawMap;

    use super::*;

    fn map_json(sb: &Sandbox, id: &str) -> Value {
        serde_json::from_str(
            &fs::read_to_string(sb.p(&format!("registry/maps/{id}.json"))).unwrap(),
        )
        .unwrap()
    }

    fn code(args: &[&str]) -> (Option<i32>, String, String) {
        let out = run(args);
        (
            out.status.code(),
            String::from_utf8(out.stdout).unwrap(),
            String::from_utf8(out.stderr).unwrap(),
        )
    }

    #[test]
    fn register_auto_detects_validates_and_verify_catches_tampering() {
        let sb = Sandbox::new();
        let reg = sb.out("reg");
        let map = sb.p("registry/maps/beam_rigidity.json");
        let report = json(&["register", &reg, &map, &sb.p(CHILD), "--json"]);
        assert_eq!(report["ok"], true);
        let entries = report["registered"].as_array().unwrap();
        assert_eq!(entries[0]["kind"], "law_map");
        assert_eq!(entries[1]["kind"], "composition");
        assert!(entries.iter().all(|e| e["new"] == true));
        let comp: Composition =
            serde_json::from_str(&fs::read_to_string(sb.p(CHILD)).unwrap()).unwrap();
        assert_eq!(entries[1]["digest"], json!(comp.content_digest()));
        assert_eq!(entries[1]["id"], json!(comp.id));
        // Idempotent.
        let again = json(&["register", &reg, &map, "--json"]);
        assert_eq!(again["registered"][0]["new"], false);
        assert_eq!(again["registered"][0]["seq"], 0);

        // One invalid file stores nothing.
        let index = Path::new(&reg).join("index.jsonl");
        let lines = || fs::read_to_string(&index).unwrap().lines().count();
        let mut bad = map_json(&sb, "tip_deflection");
        bad["outputs"] = json!([]);
        let bad_path = sb.out("bad_map.json");
        fs::write(&bad_path, bad.to_string()).unwrap();
        let tip = sb.p("registry/maps/tip_deflection.json");
        let (status, text, _) = code(&["register", &reg, &tip, &bad_path]);
        assert_eq!(status, Some(1));
        assert!(text.contains("MissingOutput") && text.contains("nothing was registered"));
        assert_eq!(lines(), 2);
        // Unknown shapes and mismatched kinds are usage errors.
        let junk = sb.out("junk.json");
        fs::write(&junk, "{}").unwrap();
        assert_eq!(code(&["register", &reg, &junk]).0, Some(2));
        assert_eq!(
            code(&["register", &reg, &sb.p(CHILD), "--kind", "map"]).0,
            Some(2)
        );
        assert_eq!(code(&["register", &reg]).0, Some(2));

        let text = ok(&["register", &reg, "--verify"]);
        assert!(
            text.starts_with("INTACT") && text.contains("2 entries"),
            "{text}"
        );
        // Tamper with the stored law map: verification fails, nothing more is stored.
        let blob = Path::new(&reg)
            .join("objects")
            .join(format!("{}.json", entries[0]["digest"].as_str().unwrap()));
        let tampered = fs::read_to_string(&blob)
            .unwrap()
            .replace("Flexural", "Fl3xural");
        fs::write(&blob, tampered).unwrap();
        let (status, text, _) = code(&["register", &reg, "--verify", "--json"]);
        assert_eq!(status, Some(1));
        let report: Value = serde_json::from_str(&text).unwrap();
        assert_eq!(report["ok"], false);
        assert_eq!(report["verify"]["problems"].as_array().unwrap().len(), 1);
        assert_eq!(code(&["register", &reg, &tip, "--verify"]).0, Some(1));
        assert_eq!(lines(), 2);
    }

    /// One request the mock endpoint received.
    struct Request {
        line: String,
        authorization: Option<String>,
        body: Value,
    }

    /// Answers `replies` (assistant message contents) in order, one per
    /// connection, then reports what it was sent.
    fn llm_server(replies: Vec<String>) -> (String, mpsc::Receiver<Vec<Request>>) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        listener.set_nonblocking(true).unwrap();
        let (tx, rx) = mpsc::channel();
        thread::spawn(move || {
            let mut seen = Vec::new();
            let deadline = Instant::now() + Duration::from_secs(30);
            for content in replies {
                let mut stream = loop {
                    match listener.accept() {
                        Ok((s, _)) => break s,
                        Err(_) if Instant::now() < deadline => {
                            thread::sleep(Duration::from_millis(2));
                        }
                        Err(_) => {
                            let _ = tx.send(seen);
                            return;
                        }
                    }
                };
                stream.set_nonblocking(false).unwrap();
                let mut reader = BufReader::new(stream.try_clone().unwrap());
                let mut line = String::new();
                reader.read_line(&mut line).unwrap();
                let (mut len, mut authorization) = (0, None);
                loop {
                    let mut h = String::new();
                    reader.read_line(&mut h).unwrap();
                    let Some((k, v)) = h.trim_end().split_once(':') else {
                        break;
                    };
                    match k.to_ascii_lowercase().as_str() {
                        "content-length" => len = v.trim().parse().unwrap(),
                        "authorization" => authorization = Some(v.trim().to_string()),
                        _ => {}
                    }
                }
                let mut body = vec![0; len];
                reader.read_exact(&mut body).unwrap();
                let reply = json!({
                    "id": "cmpl-1",
                    "model": "mock-model",
                    "choices": [{"index": 0, "finish_reason": "stop",
                                 "message": {"role": "assistant", "content": content}}],
                    "usage": {"prompt_tokens": 1, "completion_tokens": 1}
                })
                .to_string();
                write!(
                    stream,
                    "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{reply}",
                    reply.len()
                )
                .unwrap();
                seen.push(Request {
                    line: line.trim_end().to_string(),
                    authorization,
                    body: serde_json::from_slice(&body).unwrap(),
                });
            }
            let _ = tx.send(seen);
        });
        (format!("http://{addr}/v1"), rx)
    }

    fn received(rx: &mpsc::Receiver<Vec<Request>>) -> Vec<Request> {
        rx.recv_timeout(Duration::from_secs(30)).unwrap()
    }

    fn user_prompt(req: &Request) -> String {
        req.body["messages"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|m| m["role"] == "user")
            .map(|m| m["content"].as_str().unwrap().to_string())
            .collect()
    }

    /// Two valid maps and five candidates that must not get through: three
    /// caught by the extractor, two only by the CLI's extra checks.
    fn mixed_reply(sb: &Sandbox) -> String {
        let mut escape = map_json(sb, "tip_deflection");
        escape["id"] = json!("../escape");
        let mut no_outputs = map_json(sb, "thermal_expansion");
        no_outputs["id"] = json!("no_outputs");
        no_outputs["outputs"] = json!([]);
        let mut dup_assumptions = map_json(sb, "thermal_stiffening");
        dup_assumptions["id"] = json!("dup_assumptions");
        let a = json!({"id": "a", "expression": "x > 0"});
        dup_assumptions["assumptions"] = json!([a, a]);
        let mut twin = map_json(sb, "beam_rigidity");
        twin["name"] = json!("same id, other name");
        json!({"maps": [
            map_json(sb, "beam_rigidity"),
            map_json(sb, "tip_deflection"),
            escape,
            no_outputs,
            dup_assumptions,
            {"id": "broken"},
            twin,
        ]})
        .to_string()
    }

    #[test]
    fn extract_validates_writes_registers_and_feeds_rank_connections() {
        let sb = Sandbox::new();
        let doc = sb.out("paper.txt");
        fs::write(
            &doc,
            "Flexural rigidity D = E I; tip deflection w = F L^3 / (3 D).",
        )
        .unwrap();
        let (base, rx) = llm_server(vec![mixed_reply(&sb)]);
        let (maps_dir, reg) = (sb.out("extracted"), sb.out("reg"));
        let report = json(&[
            "extract",
            &doc,
            "--base-url",
            &base,
            "--model",
            "mock-model",
            "--max-retries",
            "0",
            "--out-dir",
            &maps_dir,
            "--registry",
            &reg,
            "--json",
        ]);

        let reqs = received(&rx);
        assert_eq!(reqs.len(), 1);
        assert_eq!(reqs[0].line, "POST /v1/chat/completions HTTP/1.1");
        assert_eq!(reqs[0].authorization, None);
        assert!(user_prompt(&reqs[0]).contains("tip deflection w = F L^3"));

        let digest = report["response_sha256"].as_str().unwrap();
        assert!(digest.len() == 64 && digest.bytes().all(|b| b.is_ascii_hexdigit()));
        let accepted = report["accepted"].as_array().unwrap();
        let ids: Vec<&str> = accepted.iter().map(|a| a["id"].as_str().unwrap()).collect();
        assert_eq!(ids, ["beam_rigidity", "tip_deflection"]);
        for a in accepted {
            let file = Path::new(&maps_dir).join(format!("{}.json", a["id"].as_str().unwrap()));
            assert_eq!(a["written"], json!(file));
            let map: LawMap = serde_json::from_str(&fs::read_to_string(&file).unwrap()).unwrap();
            assert_eq!(a["digest"], json!(map.content_digest()));
            assert_eq!(a["registered"]["digest"], a["digest"]);
            assert_eq!(a["registered"]["kind"], "law_map");
            assert!(
                map.provenance.is_some(),
                "provenance is filled in from the document"
            );
        }
        let rejected: BTreeMap<&str, &str> = report["rejected"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| {
                (
                    r["candidate"].as_str().unwrap(),
                    r["reason"].as_str().unwrap(),
                )
            })
            .collect();
        assert_eq!(rejected.len(), 5, "{rejected:?}");
        assert!(rejected["../escape"].contains("[A-Za-z0-9_]"));
        assert!(rejected["no_outputs"].contains("output"));
        assert!(rejected["dup_assumptions"].contains("DuplicateAssumptionId"));
        assert!(rejected["broken"].starts_with("schema"));
        assert!(rejected["beam_rigidity"].contains("duplicate"));
        // Nothing was written outside --out-dir, nothing extra inside it.
        assert!(!sb.root.join("escape.json").exists());
        assert_eq!(fs::read_dir(&maps_dir).unwrap().count(), 2);

        // The registry is immediately usable downstream.
        let ranked = json(&["rank-connections", &reg, "--json"]);
        assert_eq!(ranked["map_count"], 2);
        assert!(
            ranked["ranked"]
                .as_array()
                .unwrap()
                .iter()
                .any(|c| c["src_map"] == "beam_rigidity" && c["dst_map"] == "tip_deflection"),
            "{ranked}"
        );
        assert!(json(&["register", &reg, "--verify", "--json"])["ok"] == true);
    }

    #[cfg(unix)]
    #[test]
    fn extract_runs_the_ingest_command_and_exits_1_without_valid_maps() {
        let sb = Sandbox::new();
        let doc = sb.out("paper.txt");
        fs::write(&doc, "lowercase source text").unwrap();
        let mut reply: Value = serde_json::from_str(&mixed_reply(&sb)).unwrap();
        let maps = reply["maps"].as_array_mut().unwrap();
        maps.drain(..2);
        maps.pop(); // the duplicate of an accepted id
        let (base, rx) = llm_server(vec![reply.to_string()]);
        let (maps_dir, reg) = (sb.out("extracted"), sb.out("reg"));
        let out = run(&[
            "extract",
            &doc,
            "--base-url",
            &base,
            "--model",
            "mock-model",
            "--max-retries",
            "0",
            "--out-dir",
            &maps_dir,
            "--registry",
            &reg,
            "--json",
            "--ingest-cmd",
            "sh",
            "-c",
            "tr a-z A-Z < \"$1\"",
            "sh",
            "{input}",
            ";",
        ]);
        assert_eq!(out.status.code(), Some(1));
        let report: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(report["extractor"], "command:sh");
        assert_eq!(report["accepted"], json!([]));
        assert_eq!(report["rejected"].as_array().unwrap().len(), 4);
        assert!(user_prompt(&received(&rx)[0]).contains("LOWERCASE SOURCE TEXT"));
        assert!(!Path::new(&maps_dir).exists() && !Path::new(&reg).exists());

        // The document can never become the program.
        let (status, _, err) = code(&[
            "extract",
            &doc,
            "--base-url",
            &base,
            "--model",
            "m",
            "--ingest-cmd",
            "{input}",
        ]);
        assert_eq!(status, Some(2));
        assert!(err.contains("argv[0]"), "{err}");
    }

    #[test]
    fn extract_takes_the_key_from_an_environment_variable_only() {
        let sb = Sandbox::new();
        let doc = sb.out("paper.txt");
        fs::write(&doc, "text").unwrap();
        let secret = "sk-wireproof-test-0123456789";
        // A raw key flag does not exist.
        let (status, _, err) = code(&[
            "extract",
            &doc,
            "--base-url",
            "http://127.0.0.1:9/v1",
            "--model",
            "m",
            "--api-key",
            secret,
        ]);
        assert_eq!(status, Some(2));
        assert!(err.contains("--api-key"), "{err}");
        // A named but unset variable fails before any request.
        let (status, _, err) = code(&[
            "extract",
            &doc,
            "--base-url",
            "http://127.0.0.1:9/v1",
            "--model",
            "m",
            "--api-key-env",
            "WIREPROOF_TEST_UNSET_KEY",
        ]);
        assert_eq!(status, Some(2));
        assert!(err.contains("WIREPROOF_TEST_UNSET_KEY"), "{err}");

        let (base, rx) = llm_server(vec![r#"{"maps": []}"#.into()]);
        let out = bin()
            .args([
                "extract",
                &doc,
                "--base-url",
                &base,
                "--model",
                "m",
                "--max-retries",
                "0",
            ])
            .args(["--api-key-env", "WIREPROOF_TEST_KEY"])
            .env("WIREPROOF_TEST_KEY", secret)
            .output()
            .unwrap();
        assert_eq!(
            out.status.code(),
            Some(1),
            "an empty `maps` array extracts nothing"
        );
        let reqs = received(&rx);
        assert_eq!(
            reqs[0].authorization.as_deref(),
            Some(format!("Bearer {secret}").as_str())
        );
        for stream in [&out.stdout, &out.stderr] {
            assert!(!String::from_utf8_lossy(stream).contains(secret));
        }
    }

    fn repair_args<'a>(sb: &'a Sandbox, base: &'a str, out: &'a str) -> Vec<String> {
        [
            "repair",
            &sb.p(CHILD),
            "--out",
            out,
            "--trace-out",
            &sb.out("trace.json"),
            "--base-url",
            base,
            "--model",
            "mock-model",
            "--max-retries",
            "0",
            "--json",
        ]
        .map(String::from)
        .to_vec()
    }

    fn run_owned(args: &[String]) -> (Option<i32>, Value) {
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        let out = run(&args);
        let v = serde_json::from_slice(&out.stdout).unwrap_or(Value::Null);
        (out.status.code(), v)
    }

    #[test]
    fn repair_splices_a_reply_that_honours_the_lock() {
        let sb = Sandbox::new();
        let (base, rx) = llm_server(vec!["```lean\nby\n  simp [mul_comm]\n```".into()]);
        let out = sb.out("repaired.lean");
        let mut args = repair_args(&sb, &base, &out);
        args.push("--mock-fail-then-pass".into());
        let (status, report) = run_owned(&args);
        assert_eq!(status, Some(0), "{report}");
        assert_eq!(report["outcome"]["kind"], "repaired");
        assert_eq!(report["verifier_calls"], 2);
        assert_eq!(
            report["trace"]["attempts"][0]["outcome"]["kind"],
            "verified"
        );
        let trace: Value =
            serde_json::from_str(&fs::read_to_string(sb.out("trace.json")).unwrap()).unwrap();
        assert_eq!(trace, report["trace"]);

        let comp: Composition =
            serde_json::from_str(&fs::read_to_string(sb.p(CHILD)).unwrap()).unwrap();
        let emitted = emit_lean(&comp).unwrap();
        let first = emitted.manifest.theorems.keys().next().unwrap().clone();
        let reqs = received(&rx);
        assert_eq!(reqs.len(), 1);
        assert!(user_prompt(&reqs[0]).contains(first.rsplit('.').next().unwrap()));
        let source = fs::read_to_string(&out).unwrap();
        assert!(source.contains("simp [mul_comm]"));
        verify_statement_lock(&emitted.manifest, &source).unwrap();
        ok(&["verify", &sb.p(CHILD), "--lean-file", &out, "--mock-pass"]);
    }

    #[test]
    fn repair_aborts_on_tampered_replies_before_the_verifier_sees_them() {
        for reply in [
            "```lean\nsorry\n```",
            "```lean\nexact absurd trivial (axiom_cheat)\naxiom cheat : False\n```",
            "```lean\nhave h := s!\"{1}\"\ntrivial\n```",
            // A body that smuggles in a declaration with a weakened statement.
            "```lean\ntrivial\n\ntheorem deflection_nonneg : True := by\n  trivial\n```",
        ] {
            let sb = Sandbox::new();
            let (base, rx) = llm_server(vec![reply.into()]);
            let out = sb.out("repaired.lean");
            let mut args = repair_args(&sb, &base, &out);
            args.push("--mock-fail-then-pass".into());
            let (status, report) = run_owned(&args);
            assert_eq!(status, Some(1), "{reply}: {report}");
            assert_eq!(report["outcome"]["kind"], "aborted_on_tamper", "{reply}");
            assert_eq!(
                report["verifier_calls"], 1,
                "only the initial source was verified"
            );
            let attempt = &report["trace"]["attempts"][0];
            assert_eq!(attempt["outcome"]["kind"], "rejected");
            assert!(attempt["candidate_digest"].is_string());
            assert!(!Path::new(&out).exists(), "nothing is written on failure");
            assert!(Path::new(&sb.out("trace.json")).exists());
            assert_eq!(received(&rx).len(), 1);
        }
    }

    /// The same boundary with the real subprocess driver: a stand-in `lean`
    /// logs every file it is asked to check, and only ever sees the original.
    #[cfg(unix)]
    #[test]
    fn repair_never_runs_lean_on_a_tampered_candidate() {
        use std::os::unix::fs::PermissionsExt;

        let sb = Sandbox::new();
        let comp: Composition =
            serde_json::from_str(&fs::read_to_string(sb.p(CHILD)).unwrap()).unwrap();
        let emitted = emit_lean(&comp).unwrap();
        let locked = verify_statement_lock(&emitted.manifest, &emitted.source).unwrap();
        let first = emitted.manifest.theorems.keys().next().unwrap();
        let line = locked.theorem(first).unwrap().last_line;
        let log = sb.out("lean.log");
        let lean = sb.out("fake-lean");
        fs::write(
            &lean,
            format!(
                "#!/bin/sh\nif [ \"$1\" = --version ]; then echo 'Lean (version 0.0.0-fake)'; exit 0; fi\n\
                 echo \"$1\" >> '{log}'\necho \"$1:{line}:2: error: unsolved goals\"\nexit 1\n"
            ),
        )
        .unwrap();
        fs::set_permissions(&lean, fs::Permissions::from_mode(0o755)).unwrap();

        // Without `#print axioms` output every theorem fails its audit, so
        // the loop asks for one body per theorem; one of them cheats.
        let n = emitted.manifest.theorems.len();
        let mut replies = vec!["```lean\ntrivial\n```".to_string(); n];
        replies[n / 2] = "```lean\nsorry\n```".into();
        let (base, rx) = llm_server(replies);
        let out = sb.out("repaired.lean");
        let mut args = repair_args(&sb, &base, &out);
        args.extend(["--lean".into(), lean]);
        let (status, report) = run_owned(&args);
        assert_eq!(status, Some(1), "{report}");
        assert_eq!(report["outcome"]["kind"], "aborted_on_tamper");
        assert_eq!(report["verifier_calls"], 1);
        assert_eq!(received(&rx).len(), n);
        assert_eq!(fs::read_to_string(&log).unwrap().lines().count(), 1);
        assert!(!Path::new(&out).exists());
    }

    #[test]
    fn repair_rejects_a_tampered_starting_file_without_an_endpoint() {
        let sb = Sandbox::new();
        let comp: Composition =
            serde_json::from_str(&fs::read_to_string(sb.p(CHILD)).unwrap()).unwrap();
        let tampered = emit_lean(&comp)
            .unwrap()
            .source
            .replacen(":= by\n", ":= by\n  sorry\n", 1);
        let lean_file = sb.out("tampered.lean");
        fs::write(&lean_file, tampered).unwrap();
        let out = sb.out("repaired.lean");
        // Nothing listens on this port: the lock check comes first.
        let mut args = repair_args(&sb, "http://127.0.0.1:9/v1", &out);
        args.extend([
            "--lean-file".into(),
            lean_file,
            "--mock-fail-then-pass".into(),
        ]);
        let (status, report) = run_owned(&args);
        assert_eq!(status, Some(1));
        assert!(report["violations"].is_array(), "{report}");
        assert!(!Path::new(&out).exists());
    }
}

fn bprg_example() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/bio_proofreading_bprg")
}

#[test]
fn bio_proofreading_bprg_example_offline() {
    let tmp = tempfile::tempdir().unwrap();
    let ex = tmp.path().join("bio_proofreading_bprg");
    copy_tree(&bprg_example(), &ex);
    let p = |rel: &str| ex.join(rel).to_string_lossy().into_owned();
    let out = |name: &str| tmp.path().join(name).to_string_lossy().into_owned();

    for c in [
        "parents/bio_proofreading_renewal.json",
        "parents/cs_execution_reset.json",
        "child.json",
    ] {
        let r = json(&["validate", &p(c), "--json"]);
        assert_eq!(r["ok"], true, "{c}");
        assert_eq!(r["error_count"], 0, "{c}");
    }

    let child = out("child.json");
    let diff = out("diff.json");
    let text = ok(&[
        "mutate",
        &p("parents/bio_proofreading_renewal.json"),
        "--with",
        &p("parents/cs_execution_reset.json"),
        "--op",
        &p("mutation.json"),
        "--out",
        &child,
        "--diff-out",
        &diff,
    ]);
    assert!(text.contains("validation: ok"), "{text}");
    assert_eq!(
        fs::read(&child).unwrap(),
        fs::read(p("child.json")).unwrap()
    );
    assert_eq!(fs::read(&diff).unwrap(), fs::read(p("diff.json")).unwrap());

    let svg = out("cross_domain.svg");
    ok(&["draw", &child, "--diff", &diff, "--out", &svg]);
    assert_eq!(
        fs::read(&svg).unwrap(),
        fs::read(p("cross_domain.svg")).unwrap()
    );

    let faults = json(&["bench-faults", &p("child.json"), "--json"]);
    assert_eq!(faults["meets_target"], true);
    assert_eq!(faults["detection_rate"], 1.0);
    assert_eq!(faults["false_positive_rate"], 0.0);

    // Registering only parent compositions still feeds rank-connections directly.
    let reg = out("reg");
    ok(&[
        "register",
        &reg,
        &p("parents/bio_proofreading_renewal.json"),
        &p("parents/cs_execution_reset.json"),
        "--verify",
    ]);
    let ranked = json(&[
        "rank-connections",
        &reg,
        "--cross-domain-only",
        "--top",
        "10",
        "--json",
    ]);
    assert_eq!(ranked["map_count"], 10);
    assert!(ranked["pruning_efficiency"].as_f64().unwrap() > 0.6);
    let pairs = ranked["ranked"].as_array().unwrap();
    assert_eq!(pairs.len(), 10);
    assert!(
        pairs.iter().all(|c| {
            c["src_domain"].is_string()
                && c["dst_domain"].is_string()
                && c["src_domain"] != c["dst_domain"]
        }),
        "{ranked}"
    );

    // Statement lock accepts unparenthesized `let` statements in bprg_bridge.lean.
    let cert = json(&[
        "verify",
        &p("child.json"),
        "--lean-file",
        &p("bprg_bridge.lean"),
        "--mock-pass",
        "--json",
    ]);
    assert_eq!(cert["passed"], true);
    assert_eq!(cert["theorems"].as_array().unwrap().len(), 8);

    if python_available() {
        let text = ok(&[
            "test-numeric",
            &p("check_spec.json"),
            "--composition",
            &p("child.json"),
        ]);
        assert!(text.starts_with("PASSED"), "{text}");

        let run_dir = out("bprg-run");
        let text = ok(&[
            "run",
            &p("workflow.toml"),
            "--mock-lean",
            "--run-dir",
            &run_dir,
        ]);
        assert!(text.contains("COMPLETED"), "{text}");
    }
}

#[cfg(unix)]
#[test]
fn wireproof_lean_bin_env_is_honored_by_doctor() {
    use std::os::unix::fs::PermissionsExt;

    let tmp = tempfile::tempdir().unwrap();
    let fake = tmp.path().join("fake-lean");
    fs::write(&fake, "#!/bin/sh\necho 'Lean (version 0.0.0-env-test)'\n").unwrap();
    fs::set_permissions(&fake, fs::Permissions::from_mode(0o755)).unwrap();

    let out = bin()
        .args(["doctor", "--json"])
        .env("WIREPROOF_LEAN_BIN", &fake)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    let tools: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(tools[0]["tool"], "lean");
    assert_eq!(tools[0]["available"], true);
    assert_eq!(tools[0]["detail"], "Lean (version 0.0.0-env-test)");
}

#[test]
#[ignore = "requires a Lean 4 toolchain"]
fn live_lean_verifies_bio_proofreading_bprg() {
    let lean = std::env::var("WIREPROOF_LEAN_BIN").unwrap_or_else(|_| "lean".into());
    let tmp = tempfile::tempdir().unwrap();
    let ex = tmp.path().join("bio_proofreading_bprg");
    copy_tree(&bprg_example(), &ex);
    let p = |rel: &str| ex.join(rel).to_string_lossy().into_owned();

    let out = bin()
        .args([
            "verify",
            &p("child.json"),
            "--lean-file",
            &p("bprg_bridge.lean"),
            "--json",
        ])
        .env("WIREPROOF_LEAN_BIN", &lean)
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let cert: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(cert["passed"], true);
    assert_eq!(cert["theorems"].as_array().unwrap().len(), 8);
    assert_eq!(
        cert["diagnostics"].as_array().unwrap().len(),
        0,
        "expected zero warnings/errors: {}",
        cert["diagnostics"]
    );

    if python_available() {
        let run_dir = tmp.path().join("live-bprg-run");
        let out = bin()
            .args([
                "run",
                &p("workflow.toml"),
                "--run-dir",
                &run_dir.to_string_lossy(),
            ])
            .env("WIREPROOF_LEAN_BIN", &lean)
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&out.stdout);
        assert_eq!(
            out.status.code(),
            Some(0),
            "{text}{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(text.contains("COMPLETED"), "{text}");
    }
}
