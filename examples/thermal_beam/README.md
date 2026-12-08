# Worked example: thermally stiffened cantilever

A cleanroom example that exercises every wireproof crate end to end. Two
certified parent graphs are merged and mutated into a coupled child. The
child's statements are locked and proven in core Lean 4. A sandboxed
finite-difference solver then cross-checks the closed form.

![coupled graph](thermal_stiffened_beam.svg)

## The physics

| Graph | Law map(s) | Ports and admissible domains |
|---|---|---|
| Parent A `thermal_expansion` | `eps_th = alpha * dT` | `alpha ∈ (0, 5e-5]` 1/K, `dT ∈ [0, 400]` K → `eps_th ∈ [0, 0.02]` |
| Parent B `beam_flexure` | `D = E * I`; `delta = F L^3 / (3 D)` | `E, I > 0`, `F ≥ 0`, `L ∈ [0.1, 10]` m → `D > 0`, `delta ≥ 0` |
| Child `thermal_stiffened_beam` | adds `D_eff = D0 (1 + k eps_th)` | `D0 > 0`, `k ∈ [0, 50]`, `eps_th ∈ [0, 0.02]` → `D_eff > 0` |

The mutation plan (`registry/mutations/thermal_stiffened_beam.json`) does four things:

1. It splices `thermal_stiffening` into the beam's `rigidity.D → deflection.D` wire.
2. It wires `thermal.eps_th → stiffening.eps_th`.
3. It exposes the sensitivity `k` as a boundary input.
4. It adds six claims:
   - the stiffening factor and `D_eff` are positive;
   - the stiffness ratio has the closed form `D_eff / D0 = 1 + k eps_th`;
   - the ratio is at least 1 and monotone in `eps_th`;
   - for every admissible input of the coupled graph, the tip deflection is non-negative. This proof composes the component proofs.

## Files

| File | Role |
|---|---|
| `registry/maps/*.json` | The four typed law maps |
| `registry/compositions/{beam_flexure,thermal_expansion}.json` | Parents, with their proofs in `proof_lean` |
| `registry/mutations/thermal_stiffened_beam.json` | Mutation plan: the claims' statements only |
| `registry/compositions/thermal_stiffened_beam.json` | Child produced by `wireproof mutate`; its digest is `12cb0bce…02f2` |
| `registry/mutations/thermal_stiffened_beam.diff.json` | Exact parent → child diff |
| `coupled_beam.lean` | The emitted module with hand-written tactic proofs: 10 theorems, 0 `sorry` |
| `check_beam.py`, `check_spec.json` | Stdlib finite-difference check and its frozen pass criteria, bound to the child digest |
| `workflow.toml` | The checkpointed pipeline driven by `wireproof run` |
| `thermal_stiffened_beam.svg` | Diagram of the child, with mutation highlights |

The emitter's default proof is `grind`. It cannot prove the nonlinear and
division claims alone, so `coupled_beam.lean` replaces those tactic bodies.
The statement lock guarantees that only the bodies differ from the emitted
module. The checked-in child, diff, SVG and Lean statements are regenerated
and compared byte for byte by the CLI end-to-end tests.

## Run it

From the repository root:

```sh
W="cargo run -q -p wireproof-cli --"
E=examples/thermal_beam
T=$(mktemp -d)                                    # scratch output

$W validate     $E/registry/compositions/beam_flexure.json
$W mutate       $E/registry/compositions/beam_flexure.json \
                --with $E/registry/compositions/thermal_expansion.json \
                --op $E/registry/mutations/thermal_stiffened_beam.json \
                --out $T/child.json --diff-out $T/diff.json
$W emit-lean    $T/child.json --out $T/child.lean --manifest $T/lock.json
$W verify       $E/registry/compositions/thermal_stiffened_beam.json \
                --lean-file $E/coupled_beam.lean --mock-pass   # or drop --mock-pass with Lean 4 on PATH
$W test-numeric $E/check_spec.json --composition $E/registry/compositions/thermal_stiffened_beam.json
$W draw         $T/child.json --diff $T/diff.json --out $T/child.svg
$W bench-faults $E/registry/compositions/thermal_stiffened_beam.json
$W rank-connections $E/registry --top 5 \
                --certified beam_rigidity --certified tip_deflection --certified thermal_expansion
$W run          $E/workflow.toml --mock-lean                   # or --lean /path/to/lean
```

`wireproof run` writes only inside `examples/thermal_beam/.wireproof/thermal_stiffened_beam/`
(override with `--run-dir`). Use `--until lean_emitted` to pause, `--resume`
to continue, and delete the run directory to start over.

## Reference outputs

These were recorded with Lean 4.36.0 and Python 3.14:

- **Validation:** all three graphs are valid, with 0 errors and 0 warnings.
- **Mutation diff:**
  - maps: 3 preserved, 1 added;
  - nodes: +1;
  - wires: 4 changes;
  - claims: +6;
  - assumptions: 5 preserved, 3 new.
- **Lean:** all 10 theorems are verified. Each depends only on `propext`, `Classical.choice` and `Quot.sound`.
- **Numeric check:**
  - `stiffness_ratio_fd = 1.0450000000046` (analytic 1.045);
  - relative error 4.4e-12;
  - FD tip deflection 3.062 mm (relative error 1.2e-7).
- **Fault bench:** 8 of 8 injected faults detected (100%), with 0% false positives on the equivalent rewrite.
- **Connection ranking:** of 30 untyped port pairs, 25 are pruned by dimension and 5 remain feasible (83.3% pruned).
