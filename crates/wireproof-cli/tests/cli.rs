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

/// `register`, fully offline.
mod library_commands {
    use serde_json::json;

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
}
