# `wireproof` User & Authoring Guide

This guide explains how `wireproof` turns domain laws—whether hand-authored or extracted from technical documents—into dimensionally typed, cross-domain compositions verified by Lean 4 and sandboxed numerical solvers.

---

## 1. Architecture & Where Raw Facts Enter

`wireproof` deliberately separates **fact acquisition** (pluggable, untrusted until validated) from **correlation, proof verification, and numerical grading** (100% deterministic Rust + Lean 4):

```text
  Documents / Specs / Human Knowledge
       │
       ├──► Hand-authored JSON `LawMap`s / `Composition`s
       └──► `wireproof-llm` (optional library boundary)
              • `DocumentIngestor` (`PlainTextIngestor` or user-configured `CommandIngestor`)
              • `OpenAiCompatClient` (local or remote endpoint, secret-redacted)
              • `extract_law_maps` (strict schema + domain validation; records SHA-256 provenance)
       │
       ▼
  Content-Addressed Registry (`wireproof-core/registry.rs`)
    `index.jsonl` + `objects/<sha256>.json` (re-hashed on every read)
       │
       ├──► Deterministic Cross-Domain Ranker (`rank-connections`)
       │      Exact SI dimensions (`wireproof-si`, Anneal-verified) + interval domains
       │      + assumption non-contradiction → prunes ~80% invalid pairs, ranks bridges
       │
       ├──► Structural Mutation & Diff (`mutate`) + Static Validator (`validate`, `bench-faults`)
       │
       ├──► Statement-Locked Lean 4 Kernel (`emit-lean`, `verify`)
       │      SHA-256 header & skeleton lock + banned-token guard BEFORE Lean runs
       │      + `#print axioms` audit (`propext`, `Classical.choice`, `Quot.sound` only)
       │
       ├──► Sandboxed Numerical Solver (`test-numeric`)
       │      `env_clear()` + temp workdir + hard timeout (`waitid`/`killpg`) + frozen Rust grader
       │
       └──► Atomic Checkpointed Supervisor (`run [--until ...] [--resume]`)
              Persists `run_state.json` atomically; refuses tampered inputs, artifacts, or verdicts
```

Key takeaway: LLMs (or human authors) only **propose** candidate `LawMap` JSON objects or tactic bodies. Every structural correlation, dimensional check, domain subset proof-reuse claim, theorem statement lock, and numerical pass/fail verdict executes in deterministic Rust and Lean 4.

---

## 2. Authoring JSON Artifacts

All structs use `#[serde(deny_unknown_fields)]` and canonical SHA-256 content digests.

### 2.1 `Dimension` (Exact SI Base Exponents)

Omitted fields default to `0` (`{}` is dimensionless):

```json
{ "mass": 1, "length": 2, "time": -3, "current": -2 }
```

Fields: `mass` (kg), `length` (m), `time` (s), `current` (A), `temperature` (K), `amount` (mol), `luminosity` (cd), plus optional `"custom": "label"` for non-SI quantities (which only scale by dimensionless factors).

### 2.2 `DomainBound` (Adjacently Tagged)

```json
{ "kind": "real" }
{ "kind": "positive" }
{ "kind": "non_negative" }
{
  "kind": "interval",
  "value": { "min": 0, "max": 0.8, "min_inclusive": true, "max_inclusive": true }
}
{ "kind": "discrete_set", "value": ["laminar", "turbulent"] }
{ "kind": "predicate", "value": "symmetric_positive_definite" }
```

`NaN`, `±Inf`, inverted intervals (`min > max`), and empty degenerate intervals (`(a, a)`) are rejected statically.

### 2.3 `LawMap` & `Composition`

A `Composition` bundles `nodes`, a `maps` dictionary keyed by `map_id`, `wires`, `boundary_inputs`, `boundary_outputs`, `claims`, and `parent_ids`:

```json
{
  "id": "my_parent",
  "name": "Human-readable title",
  "nodes": [{ "instance_id": "n1", "map_id": "m1", "label": "y = a * x" }],
  "maps": {
    "m1": {
      "id": "m1",
      "version": "1.0.0",
      "name": "Linear scaling",
      "inputs": [
        {
          "name": "a", "symbol": "a", "dimension": {},
          "domain": { "kind": "positive" }, "unit_label": "1", "description": "Gain"
        },
        {
          "name": "x", "symbol": "x", "dimension": { "length": 1 },
          "domain": { "kind": "non_negative" }, "unit_label": "m", "description": "Input"
        }
      ],
      "outputs": [
        {
          "name": "y", "symbol": "y", "dimension": { "length": 1 },
          "domain": { "kind": "non_negative" }, "unit_label": "m", "description": "Output"
        }
      ],
      "assumptions": [{ "id": "a_pos", "expression": "a > 0", "description": "Positive gain" }],
      "equation": "y = a * x",
      "lean_expr": "a * x"
    }
  },
  "wires": [],
  "boundary_inputs": [{ "node": "n1", "port": "a" }, { "node": "n1", "port": "x" }],
  "boundary_outputs": [{ "node": "n1", "port": "y" }],
  "claims": [
    {
      "id": "output_nonneg",
      "name": "Output is non-negative",
      "statement_lean": "∀ (a x : Rat), 0 < a → 0 ≤ x → 0 ≤ m1.y a x",
      "description": "Positive gain preserves non-negativity.",
      "proof_lean": "intro a x ha hx\nexact Rat.mul_nonneg (Rat.le_of_lt ha) hx"
    }
  ],
  "parent_ids": []
}
```

### 2.4 `MutationPlan` (`wireproof mutate`)

Pass one or more parent compositions (`wireproof mutate parentA.json --with parentB.json --op plan.json --out child.json --diff-out diff.json`). Supported `ops` tags:

- `add_node`: `{ "op": "add_node", "node": { ... }, "map": { ... } }`
- `remove_node`: `{ "op": "remove_node", "instance_id": "..." }`
- `replace_map`: `{ "op": "replace_map", "instance_id": "...", "new_map": { ... } }`
- `rewire`: `{ "op": "rewire", "remove": { ... }?, "add": { "from_node", "from_port", "to_node", "to_port", "scale"?, "feedback"? } }`
- `splice_node`: `{ "op": "splice_node", "existing_wire": { ... }, "node": { ... }, "map": { ... }, "in_port": "...", "out_port": "..." }`
- `update_domain`: `{ "op": "update_domain", "map_id": "...", "port_name": "...", "new_domain": { ... } }`
- `add_claim`: `{ "op": "add_claim", "id": "...", "name": "...", "statement_lean": "...", "description": "...", "required_assumptions": [...]?, "proof_lean": "..."? }`
- `expose_input` / `expose_output`: `{ "op": "expose_input", "node": "...", "port": "..." }`

### 2.5 `NumericCheckSpec` & `workflow.toml`

`check_spec.json` binds to the child composition's SHA-256 digest and declares `stage_files` (confined to the spec directory):

```json
{
  "id": "my_check",
  "composition_digest": "<64-char hex sha256 from wireproof validate/mutate>",
  "command": ["python3", "-I", "check.py"],
  "timeout_secs": 30,
  "max_output_bytes": 65536,
  "expectations": [
    { "metric": "ratio", "expected": 1.5, "rel_tol": 1e-6, "min_bound": 1.0, "max_bound": 2.0 }
  ],
  "stage_files": ["check.py"]
}
```

The command writes `{"metrics": {"ratio": 1.5000001}}` to stdout. Every non-finite (`NaN`/`Inf`), missing, or out-of-bounds value fails closed.

```toml
name = "my_workflow"

[composition]
parents = ["parents/a.json", "parents/b.json"]
mutation = "mutation.json"

[lean]
source = "proofs.lean"   # optional; omit to use the emitted module directly
command = ["lean"]
timeout_secs = 120

[numeric]
spec = "check_spec.json"

[supervisor]
max_transient_retries = 2
```

---

## 3. Proving Claims in Core Lean 4 (No Mathlib Required)

`wireproof emit-lean` generates a self-contained Lean 4 module over `Rat` with `grind` as the default tactic stub.

- **Linear inequalities & algebraic identities:** `intro ...; grind` usually succeeds directly.
- **Products of non-negatives / positives:** `Rat.mul_nonneg`, `Rat.mul_pos`, `Rat.mul_le_mul_of_nonneg_left`, `Rat.le_of_lt`.
- **Division (`a / b`):** Core Lean 4 does not define `Rat.div_nonneg`. Rewrite with `rw [Rat.div_def]` (`a * b⁻¹`) and cancel inverses with `Rat.mul_inv_cancel b (by grind)`:

```lean
-- Proving b > 0 → a * b⁻¹ ≤ c by contradiction:
by_cases h : a * b⁻¹ ≤ c
· exact h
· have hdiff : 0 < a * b⁻¹ - c := by grind
  have hmul : 0 < b * (a * b⁻¹ - c) := Rat.mul_pos hb hdiff
  have h1 : b * (a * b⁻¹) = a := by
    rw [Rat.mul_comm b, Rat.mul_assoc, Rat.mul_comm b⁻¹, Rat.mul_inv_cancel b (by grind), Rat.mul_one]
  grind
```

### Statement-Lock Rules

When editing `proofs.lean` after `wireproof emit-lean`:
1. Edit **only** tactic lines inside `:= by`, indented strictly to the right of `theorem`.
2. Keep every header, definition, structure, namespace, and theorem signature byte-compatible with the emitted lock manifest.
3. Never use `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `lcProof`, `#` commands, or string literals containing `{`.

---

## 4. Cross-Domain Discovery Workflow

1. Run `wireproof run workflow.toml` (or populate a registry via `wireproof init`) to store certified `LawMap`s from multiple domains.
2. Run `wireproof rank-connections <registry_dir> --top 10` to enumerate all directed `(src.out -> dst.in)` port pairs, prune incompatible SI dimensions and disjoint domains, and inspect:
   - `GuaranteedSubset` bridges (directly composable with proof reuse);
   - `PartialOverlap { guard_required }` bridges (composable once an explicit guard or narrower domain assumption is added).
3. Author a `MutationPlan` wiring the discovered bridge, verify with `wireproof mutate` + `bench-faults`, emit and prove claims in Lean 4, and cross-check with a sandboxed numerical solver.

See complete worked examples in [examples/thermal_beam](../examples/thermal_beam/README.md) and [examples/pdelta_retry_bridge](../examples/pdelta_retry_bridge/README.md).

---

## 5. Troubleshooting

| Error | Cause & Fix |
|---|---|
| `statement lock violated: statement of ... changed` | A theorem header or non-proof `def` drifted from `emit-lean`. Re-run `wireproof emit-lean` and copy only your `:= by` tactic bodies. |
| `statement lock violated: string literal with '{'` | Interpolated strings (`s!"..."`, `dbg_trace "..."`) are rejected before Lean runs. Remove `{` from any string literal in proofs. |
| `axiom audit: ... depends on non-standard axioms sorryAx` | A tactic failed earlier in the theorem, causing Lean to synthesize `sorryAx`. Fix the preceding compiler diagnostic. |
| `input 'check_spec.json' changed since the run started` | Supervisor enforces verdict immutability on `--resume`. Restore original inputs or start a fresh `--run-dir`. |
| `composition_digest mismatch` | Update `check_spec.json`'s `composition_digest` to the SHA-256 printed by `wireproof mutate` / `validate`. |
| `0 maps, 0 untyped port pairs` in `rank-connections` | Pass a content-addressed registry directory (`index.jsonl` + `objects/`), such as `<run_dir>/registry`, not a folder of loose map JSON files. |
