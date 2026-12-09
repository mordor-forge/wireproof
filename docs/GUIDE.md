# `wireproof` User & Authoring Guide

This guide explains how `wireproof` turns domain laws—whether hand-authored or extracted from technical documents—into dimensionally typed, cross-domain compositions verified by Lean 4 and sandboxed numerical solvers.

---

## 1. Architecture & Where Raw Facts Enter

`wireproof` deliberately separates **fact acquisition** (pluggable, untrusted until validated) from **correlation, proof verification, and numerical grading** (100% deterministic Rust + Lean 4):

```text
  Documents / Specs / Human Knowledge
       │
       ├──► Hand-authored JSON `LawMap`s / `Composition`s
       │      └──► `register` (validated before storage)
       └──► `wireproof-llm` via `extract` (optional, untrusted until validated)
              • `DocumentIngestor` (`PlainTextIngestor` or user-configured `CommandIngestor`)
              • `OpenAiCompatClient` (local or remote endpoint, secret-redacted)
              • `extract_law_maps` + `validate_law_map` (strict schema + domain validation;
                records SHA-256 provenance)
       │
       ▼
  Content-Addressed Registry (`wireproof-core/registry.rs`; `register --verify`)
    `index.jsonl` + `objects/<sha256>.json` (re-hashed on every read)
       │
       ├──► Deterministic Cross-Domain Ranker (`rank-connections`)
       │      Exact SI dimensions (`wireproof-si`, Anneal-verified) + interval domains
       │      + assumption non-contradiction → prunes ~80% invalid pairs, ranks bridges
       │
       ├──► Structural Mutation & Diff (`mutate`) + Static Validator (`validate`, `bench-faults`)
       │
       ├──► Statement-Locked Lean 4 Kernel (`emit-lean`, `verify`, `repair`)
       │      SHA-256 header & skeleton lock + banned-token guard BEFORE Lean runs
       │      (also before every LLM-proposed repair candidate)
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
      "lean_expr": "a * x",
      "domain_tag": "mechanics"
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

### Repairing Proofs with an LLM (`wireproof repair`)

When `verify` reports failing theorems, `repair` can ask an OpenAI-compatible model for new tactic bodies:

```bash
wireproof repair child.json --lean-file proofs.lean --out repaired.lean --trace-out trace.json \
  --base-url http://127.0.0.1:8080/v1 --model local --lean "$(command -v lean)"
```

- **What the model sees:** only the failing theorem and its compiler diagnostics.
- **What changes:** only the body after `:= by` is spliced in.
- **When candidates are checked:** the statement lock is checked on the starting file and on every candidate before Lean runs. A reply that breaks the lock ends the run as `aborted_on_tamper` (exit 1) and Lean never sees it. Examples: adding `sorry` or an axiom, using `s!"…"`, or smuggling in a declaration.
- **How long it runs:** `--max-attempts` (1–10, default 3) bounds the rounds.
- **Outputs:**
  - `--out` is written only when the result verifies.
  - `--trace-out` always records every prompt digest, response and verdict.
  - `--json` adds `verifier_calls`, so you can confirm a rejected reply never reached Lean.
- **Exit codes:** `0` verified, `1` not verified (exhausted, aborted or unrepairable), `2` when Lean or the endpoint could not be used at all.
- **Choosing a verifier:** use the same flags as `verify` (`--lean`, `--lake-project`, `--timeout-secs`). `--mock-fail-then-pass` replaces Lean with an offline mock that fails the first theorem once.
- **Endpoint flags:** the same as `extract`, but the request timeout is `--llm-timeout-secs`.

---

## 4. Cross-Domain Discovery Workflow

1. Populate a registry with `LawMap`s from several domains:
   - `wireproof extract <doc> … --registry <reg>` proposes maps from a document;
   - `wireproof register <reg> <map.json|composition.json>…` stores hand-authored ones;
   - `wireproof run workflow.toml` stores certified runs in `<run_dir>/registry`.

   Check integrity at any time with `wireproof register <reg> --verify` (exit 1 on a corrupt or tampered blob).
2. Run `wireproof rank-connections <registry_dir> --top 10` (add `--cross-domain-only` when maps declare `domain_tag`) to enumerate directed `(src.out -> dst.in)` port pairs across both standalone `LawMap`s and `LawMap`s embedded in registered `Composition`s, prune incompatible SI dimensions and disjoint domains, and inspect:
   - `GuaranteedSubset` bridges (directly composable with proof reuse);
   - `PartialOverlap { guard_required }` bridges (composable once an explicit guard or narrower domain assumption is added).
3. Author a `MutationPlan` wiring the discovered bridge, verify with `wireproof mutate` + `bench-faults`, emit and prove claims in Lean 4, and cross-check with a sandboxed numerical solver.

### Extracting Law Maps from Documents (`wireproof extract`)

```bash
wireproof extract paper.pdf --base-url http://127.0.0.1:8080/v1 --model local \
  --out-dir maps/ --registry reg/ --json \
  --ingest-cmd pdftotext -layout '{input}' -
```

- **Ingestion:**
  - Without `--ingest-cmd`, the document is read as UTF-8 text (8 MiB cap).
  - `--ingest-cmd` runs an extractor of your choice with a cleared environment, a 60 s timeout and a 16 MiB output cap. `{input}` must be in an argument, never the program.
  - Quote `'{input}'`: fish expands the braces otherwise.
  - The flag consumes every following argument, so put it last or end it with `\;`.
- **The endpoint:**
  - Any OpenAI-compatible URL works, local or remote.
  - For a keyed endpoint, `export` the key and pass `--api-key-env VAR`. There is deliberately no flag that takes the key itself.
  - `--max-chars` (default 100 000) bounds the text sent to the model.
- **Validation:** a candidate is accepted only if it:
  - passes the schema;
  - passes `validate_law_map`: non-empty id and name, at least one output, unique ports, well-formed domains, unique assumption ids;
  - has an id usable as a file name (`[A-Za-z0-9_][A-Za-z0-9_.-]*`, at most 128 bytes).

  Everything else is listed under `rejected` with a reason.
- **Outputs:**
  - Accepted maps go to `<out-dir>/<id>.json` (atomic writes) and/or into `--registry`, which `rank-connections` reads directly.
  - Each map's `provenance` records the document.
  - The model's raw reply is pinned by `response_sha256`.
- **Exit codes:** `0` with at least one accepted map, `1` when the model answered but nothing passed, `2` on usage, I/O or endpoint errors.

See complete worked examples in [examples/thermal_beam](../examples/thermal_beam/README.md), [examples/pdelta_retry_bridge](../examples/pdelta_retry_bridge/README.md), and [examples/bio_proofreading_bprg](../examples/bio_proofreading_bprg/README.md).

---

## 5. Troubleshooting

| Error | Cause & Fix |
|---|---|
| `statement lock violated: statement of ... changed` | A theorem header or non-proof `def` drifted from `emit-lean`. Re-run `wireproof emit-lean` and copy only your `:= by` tactic bodies. |
| `statement lock violated: string literal with '{'` | Interpolated strings (`s!"..."`, `dbg_trace "..."`) are rejected before Lean runs. Remove `{` from any string literal in proofs. |
| `axiom audit: ... depends on non-standard axioms sorryAx` | A tactic failed earlier in the theorem, causing Lean to synthesize `sorryAx`. Fix the preceding compiler diagnostic. |
| `input 'check_spec.json' changed since the run started` | Supervisor enforces verdict immutability on `--resume`. Restore original inputs or start a fresh `--run-dir`. |
| `composition_digest mismatch` | Update `check_spec.json`'s `composition_digest` to the SHA-256 printed by `wireproof mutate` / `validate`. |
| `` --api-key-env: environment variable `X` is not set `` | `export X=…` in the shell that runs `wireproof`. Never pass the key itself on the command line. |
| `extractor failed … unrecognized option '--json'` | `--ingest-cmd` consumed the flags after it. Put it last or end it with `\;`. |
| `NO VALID MAPS` from `extract` (exit 1) | The model answered, but every candidate failed validation. Read the `rejected` reasons (`--json`) and tighten the document or try another model. |
| `ABORTED: a response broke the statement lock` from `repair` | The model tried to weaken a proof (for example `sorry`, an axiom or a new declaration). Nothing was written. Inspect `--trace-out`, then retry with another model or fix the proof by hand. |
| `CORRUPT registry` from `register --verify` | A stored object no longer hashes to its digest. Restore the registry from version control or rebuild it with `register`/`extract`. |
| `0 maps, 0 untyped port pairs` in `rank-connections` | Pass a content-addressed registry directory (`index.jsonl` + `objects/`), such as `<run_dir>/registry`, not a folder of loose map JSON files. |
