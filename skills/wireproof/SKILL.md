---
name: wireproof
description: Build, validate, mutate, formally verify (Lean 4), and numerically check typed mathematical or physical models with the `wireproof` CLI. Use when authoring `LawMap`/`Composition`/`MutationPlan` JSONs, discovering cross-domain connections via `rank-connections`, proving statement-locked Lean 4 `Rat` theorems, running sandboxed numerical checks, or resuming checkpointed workflows.
---

# `wireproof` Workflow

Use `wireproof` to turn typed domain laws into dimensionally checked compositions with statement-locked Lean 4 proofs and sandboxed numerical verification.

For full JSON schemas, `MutationOp` variants, `workflow.toml` syntax, and troubleshooting, read `docs/GUIDE.md` in the `wireproof` repository (and inspect `examples/thermal_beam/` or `examples/pdelta_retry_bridge/` as live templates).

## Steps

1. **Inspect environment and locate the binary**
   - Run `wireproof doctor --json` (or `cargo run -q -p wireproof-cli -- doctor --json`) to check `lean`, `lake`, and `python3` availability.
   - If `lean` is installed outside `PATH`, pass `--lean /path/to/lean` (or `WIREPROOF_LEAN_BIN`). For offline CI or mock runs without Lean, use `--mock-lean` / `--mock-pass`.
   - **Done when:** `doctor` succeeds and you know whether verification runs live Lean 4 or `--mock-lean`.

2. **Author and validate parent compositions**
   - Write each parent `Composition` JSON with exact integer SI `dimension` exponents (`{}` for dimensionless), adjacently tagged `domain` bounds (`{"kind": "interval", "value": {...}}`), `equation`, `lean_expr` (Lean 4 `Rat` term over input symbols), and `claims`.
   - Run `wireproof validate <parent.json>` on every parent.
   - **Done when:** every parent reports `VALID` with `0 error(s)`.

3. **Discover cross-domain bridges (when composing across registries)**
   - Run `wireproof rank-connections <registry_dir> --top 10` on a content-addressed registry directory (`index.jsonl` + `objects/`, e.g. from `wireproof run` or `wireproof init`).
   - Prefer `GuaranteedSubset` edges for proof reuse; for `PartialOverlap { guard_required }`, add the required domain narrowing or assumption guard in the mutation plan.
   - **Done when:** every candidate cross-domain wire has a verified dimensional match and admissible domain classification.

4. **Mutate, validate, draw, and fault-benchmark the child**
   - Run `wireproof mutate <parent_a.json> [--with <parent_b.json>] --op <mutation.json> --out <child.json> --diff-out <diff.json>`.
   - Record the emitted child `sha256` digest.
   - Run `wireproof draw <child.json> --diff <diff.json> --out <diagram.svg>` and `wireproof bench-faults <child.json>`.
   - **Done when:** child validates with `0 error(s)` and `bench-faults` reports `8/8 (100%)` detection with `0%` false positives.

5. **Emit and prove statement-locked Lean 4 claims**
   - Run `wireproof emit-lean <child.json> --out <emitted.lean> --manifest <lock.json>`.
   - Copy `<emitted.lean>` to `<proofs.lean>` and edit **only** the indented tactic blocks after `:= by`. Keep every declaration, header, and theorem statement identical to `<emitted.lean>`.
   - Core Lean 4 `Rat` proofs need no Mathlib: use `grind`, `Rat.mul_nonneg`, `Rat.mul_pos`, `Rat.mul_le_mul_of_nonneg_left`, and for division rewrite via `rw [Rat.div_def]` + `Rat.mul_inv_cancel` (core Lean 4 omits `Rat.div_nonneg`).
   - Run `wireproof verify <child.json> --lean-file <proofs.lean> [--lean <path> | --mock-pass]`.
   - **Done when:** `verify` reports `VERIFIED` for all theorems with only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

6. **Bind and run the sandboxed numerical check**
   - Write `<check_spec.json>` with `composition_digest` set to the child's exact 64-char SHA-256 hex digest, `stage_files` confined to the spec directory, and a deterministic solver printing `{"metrics": {"<name>": <f64>, ...}}`.
   - Run `wireproof test-numeric <check_spec.json> --composition <child.json>`.
   - **Done when:** `test-numeric` exits `0` (`PASSED`) with all metrics finite and within declared bounds/tolerances.

7. **Run the checkpointed end-to-end workflow**
   - Wire `parents`, `mutation`, `[lean]`, and `[numeric]` in `workflow.toml` and execute `wireproof run workflow.toml [--lean <path> | --mock-lean] --run-dir <dir>`.
   - Use `--until <stage>` and `--resume` to checkpoint or recover after transient failures; start a fresh `--run-dir` whenever inputs or tolerances legitimately change.
   - **Done when:** `wireproof run` reports `COMPLETED` and registers all artifacts in `<run_dir>/registry`.

## Hard Security Boundaries

- **Statement lock:** Only `:= by` tactic lines indented strictly right of `theorem` may change. String literals containing `{`, banned escape hatches (`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `lcProof`, `#` commands), and altered headers fail closed before Lean runs.
- **Sandbox:** Checks execute in a fresh temp directory with `env_clear()` + minimal `PATH`, hard timeout + process-group kill, and frozen Rust grading (`NaN`/`Inf`/missing metrics always fail).
- **Supervisor:** Recorded verdicts and input digests are immutable across `--resume`; a failing verdict is final.
