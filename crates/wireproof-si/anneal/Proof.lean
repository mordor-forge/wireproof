/-
Proof of the Anneal contracts on the scalar kernels in `../src/kernel.rs`.

`Spec.lean` is generated from the `anneal::spec` attributes there; this file
proves its envelope claim. Each kernel's MIR body runs the same 16 steps: it
widens both `i8` arguments to `i16`, calls the sysroot `wrapping_add` /
`wrapping_sub` / `wrapping_mul`, and returns. The proof follows that trace once
for all three bodies (`exec_kernel`), shows the `i16` result cannot wrap
(`result_value`), and discharges each contract (`body_sat`). `laws` then
derives the identity, commutativity and inverse laws from exactness.

Checked by `cargo anneal verify --request crates/wireproof-si/anneal/request.json`.
-/
prelude
import Expected
import Anneal.MirWp
import Anneal.Framework
import Init.Omega
import Init.RCases

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Anneal.MirWp
  Anneal.Framework Spec

/-! ## Arguments -/

/-- `b` holds a valid `i8`: only its low 8 bits may be set. -/
private def IsI8 (b : BitVec 128) : Prop := truncateBits .i8 b = b

/-- The integer value of the `i8` with bits `b`. -/
private noncomputable def i8Value (b : BitVec 128) : Int :=
  decodeScalar ⟨.i8, true, b⟩

/-- The call `kernel(a, b)` on two `i8` arguments. -/
private def call (b₁ b₂ : BitVec 128) : Query :=
  { args := [.scalar ⟨.i8, true, b₁⟩, .scalar ⟨.i8, true, b₂⟩] }

/-! ## Integers -/

private theorem i8Value_range {b : BitVec 128} (h : IsI8 b) :
    -128 ≤ i8Value b ∧ i8Value b < 128 := by
  have hLt : b.toNat < intWidthModulus .i8 := by
    have h1 := toNat_truncateBits .i8 b
    rw [show truncateBits .i8 b = b from h] at h1
    rw [h1]
    exact Nat.mod_lt _ (intWidth_modulus_pos .i8)
  have hM : intWidthModulus .i8 = 256 := rfl
  have hH : intWidthHalfModulus .i8 = 128 := rfl
  unfold i8Value
  cases Nat.lt_or_ge b.toNat (intWidthHalfModulus .i8) with
  | inl hNn =>
    rw [decodeScalar_signed_of_lt_half hNn]
    rw [hH] at hNn
    rw [Int.ofNat_eq_natCast]
    omega
  | inr hNeg =>
    rw [decodeScalar_signed_of_ge_half hNeg hLt, Int.negSucc_eq]
    rw [hH] at hNeg
    rw [hM] at hLt ⊢
    omega

private theorem decode_i16 (x : Int) (hlo : -32768 ≤ x) (hhi : x < 32768) :
    decodeScalar ⟨.i16, true, truncateBits .i16 (bvOfInt 128 x)⟩ = x := by
  have hM : intWidthModulus .i16 = 65536 := rfl
  have hH : intWidthHalfModulus .i16 = 32768 := rfl
  cases x with
  | ofNat n =>
    have hn : n < 32768 := by rw [Int.ofNat_eq_natCast] at hhi; omega
    have hT := truncateBits_bvOfInt_ofNat_toNat .i16 n
    have hMod : Nat.mod n 65536 = n := Nat.mod_eq_of_lt (by omega)
    rw [hM, hMod] at hT
    rw [decodeScalar_signed_of_lt_half (by rw [hT, hH]; exact hn), hT]
  | negSucc m =>
    have hm : m < 32768 := by rw [Int.negSucc_eq] at hlo; omega
    have hT := truncateBits_bvOfInt_negSucc_toNat .i16 m
    have hMod : Nat.mod m 65536 = m := Nat.mod_eq_of_lt (by omega)
    rw [hM, hMod] at hT
    rw [decodeScalar_signed_of_ge_half (by rw [hT, hH]; omega) (by rw [hT, hM]; omega),
      hT, hM]
    exact congrArg Int.negSucc (by omega)

private theorem mul_range {a b : Int} (ha : -128 ≤ a ∧ a < 128) (hb : -128 ≤ b ∧ b < 128) :
    -32768 ≤ a * b ∧ a * b < 32768 := by
  have hA : a.natAbs ≤ 128 := by omega
  have hB : b.natAbs ≤ 128 := by omega
  have hAB : (a * b).natAbs ≤ 16384 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hA hB
  omega


/-! ## Values -/

private abbrev arg8 (b : BitVec 128) : Val := .scalar ⟨.i8, true, b⟩
private abbrev val16 (b : BitVec 128) : Val := .scalar ⟨.i16, true, b⟩
private abbrev imm (v : Val) : LocalSlot := .immediate (some v)
private abbrev unset : LocalSlot := .immediate none

/-- The bits of `a as i16` for the `i8` with bits `b`, as `evalIntToIntCast`
computes them. -/
private noncomputable def widen (b : BitVec 128) : BitVec 128 :=
  truncateBits .i16
    (BitVec.ofNat 128 (bvOfInt 128 (decodeScalar ⟨.i8, true, b⟩)).toNat)

private theorem widen_eq (b : BitVec 128) :
    widen b = truncateBits .i16 (bvOfInt 128 (i8Value b)) := by
  unfold widen i8Value
  congr 1
  apply bitVec_eq_of_toNat_eq
  exact Nat.mod_eq_of_lt (bvOfInt 128 _).isLt

private theorem decode_widen {b : BitVec 128} (h : IsI8 b) :
    decodeScalar ⟨.i16, true, widen b⟩ = i8Value b := by
  have hr := i8Value_range h
  rw [widen_eq]
  exact decode_i16 _ (by omega) (by omega)

/-- The operation of body `d`. -/
private def opAt : Nat → Int → Int → Int
  | 0 => fun a b => a + b
  | 1 => fun a b => a - b
  | _ => fun a b => a * b

/-- The value body `d` returns, as `evalBinOp` computes it on the widened
operands. -/
private noncomputable def result (d : Nat) (b₁ b₂ : BitVec 128) : Val :=
  val16 (truncateBits .i16 (bvOfInt 128
    (opAt d (decodeScalar ⟨.i16, true, widen b₁⟩)
      (decodeScalar ⟨.i16, true, widen b₂⟩))))

/-! ## Execution trace -/

private noncomputable abbrev st (d blk i : Nat) (ls : List LocalSlot) : State :=
  { frames := [{ defId := d, blockIdx := blk, stmtIdx := i, locals := ls }]
    callerMem := ⟨[]⟩, mem := entryMemory }

private theorem write_ok {ls ls' : List LocalSlot} {lid : LocalId} {ty : MirTy}
    {v : Val} {old : Option Val}
    (hCheck : checkVal v ty = true)
    (hOld : Trusted.MirSemantics.getElem? ls lid = some (.immediate old))
    (hSet : Trusted.MirSemantics.setElem? ls lid (.immediate (some v)) =
      some ls') :
    writePlace ls entryMemory lid ty v = .ok (ls', entryMemory) := by
  unfold writePlace
  rw [ite_bool_false (by rw [hCheck]; rfl), hOld, hSet]

private theorem valid_args {b₁ b₂ : BitVec 128} (h₁ : IsI8 b₁) (h₂ : IsI8 b₂) :
    checkArgsMatch [arg8 b₁, arg8 b₂] [.int .i8 true, .int .i8 true] = true := by
  rw [checkArgsMatch_cons_iff]
  refine ⟨arg8 b₁, [arg8 b₂], rfl, checkVal_int_iff.mpr ⟨b₁, rfl, h₁⟩, ?_⟩
  rw [checkArgsMatch_cons_iff]
  exact ⟨arg8 b₂, [], rfl, checkVal_int_iff.mpr ⟨b₂, rfl, h₂⟩, rfl⟩

private theorem args_inv {args : List Val}
    (hMatch : checkArgsMatch args [.int .i8 true, .int .i8 true] = true) :
    ∃ b₁ b₂ : BitVec 128, args = [arg8 b₁, arg8 b₂] ∧ IsI8 b₁ ∧ IsI8 b₂ := by
  rw [checkArgsMatch_cons_iff] at hMatch
  let ⟨v₁, r₁, hC₁, hv₁, hR₁⟩ := hMatch
  rw [checkArgsMatch_cons_iff] at hR₁
  let ⟨v₂, r₂, hC₂, hv₂, hR₂⟩ := hR₁
  rw [checkArgsMatch_nil_iff] at hR₂
  subst hC₁ hC₂ hR₂
  let ⟨b₁, hb₁, hT₁⟩ := checkVal_int_iff.mp hv₁
  let ⟨b₂, hb₂, hT₂⟩ := checkVal_int_iff.mp hv₂
  subst hb₁ hb₂
  exact ⟨b₁, b₂, rfl, hT₁, hT₂⟩

/-- The three kernel bodies: 0 = `exp_add`, 1 = `exp_sub`, 2 = `exp_mul`. -/
private abbrev IsKernel (d : Nat) : Prop := d = 0 ∨ d = 1 ∨ d = 2

private noncomputable abbrev P (d : Nat) : Program :=
  entryProgForBody Captured.program d

/-- The locals of a kernel frame: `_0`, the arguments `_1`, `_2`, then
`_3` to `_6`. -/
private noncomputable abbrev locs (b₁ b₂ : BitVec 128)
    (r x3 x4 x5 x6 : LocalSlot) : List LocalSlot :=
  [r, imm (arg8 b₁), imm (arg8 b₂), x3, x4, x5, x6]

/-- `_3` / `_5` once they hold `a as i16` / `b as i16`. -/
private noncomputable abbrev wide (b : BitVec 128) : LocalSlot :=
  imm (val16 (widen b))

/-- An assignment step of block 0 whose only symbolic part is the final
`writePlace` of a value `v` that `checkVal` accepts. -/
private theorem write_step {d i : Nat} {ls lsW ls' : List LocalSlot}
    {lid : LocalId} {ty : MirTy} {v : Val} {old : Option Val}
    (hEval : evalStep (P d) 0 (st d 0 i ls) =
      match writePlace lsW entryMemory lid ty v with
      | .error k => StepResult.fault k
      | .ok (l, m) => StepResult.step ({
          frames := [{ defId := d, blockIdx := 0, stmtIdx := i + 1, locals := l }]
          callerMem := ⟨[]⟩, mem := m } : State))
    (hCheck : checkVal v ty = true)
    (hOld : Trusted.MirSemantics.getElem? lsW lid = some (.immediate old))
    (hSet : Trusted.MirSemantics.setElem? lsW lid (.immediate (some v)) =
      some ls') :
    evalStep (P d) 0 (st d 0 i ls) = .step (st d 0 (i + 1) ls') := by
  rw [hEval, write_ok hCheck hOld hSet]

/-- `execOutcomeState`, sealed. After the last explicit argument of a lemma,
Lean whnf-normalizes its conclusion to look for more binders; on a concrete
body, `execOutcomeState … (fuel + 3)` would then run the interpreter on
symbolic values. Lemmas about one concrete body conclude with `Runs`. -/
@[irreducible] private def Runs (p : Program) (onDone : TerminalOut → Prop)
    (onFault : FaultKind → Prop) (fuel : Nat) (s : State) : Prop :=
  execOutcomeState p onDone onFault fuel s

private theorem runs_eq (p : Program) (onDone : TerminalOut → Prop)
    (onFault : FaultKind → Prop) (fuel : Nat) (s : State) :
    Runs p onDone onFault fuel s = execOutcomeState p onDone onFault fuel s := by
  unfold Runs; rfl

-- Block 0 terminator: `_0 = wrapping_{add,sub,mul}(move _3, move _5)`.
--
-- One lemma per body: the premises are named goals closed in an order where
-- their metavariables are already assigned (elaborating them eagerly makes
-- Lean unfold the symbolic values), and named goals cannot be shared across
-- the bodies of a case split.

set_option maxHeartbeats 1000000 in
private theorem call_step_0 {b₁ b₂ : BitVec 128} {r : Val} (hr : r = result 0 b₁ b₂) {fuel : Nat}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    (hRest : execOutcomeState (P 0) onDone onFault fuel
      (st 0 1 0 (locs b₁ b₂ (imm r) unset .dead unset .dead))) :
    Runs (P 0) onDone onFault (fuel + 3)
      (st 0 0 10 (locs b₁ b₂ unset (wide b₁) .dead (wide b₂) .dead)) := by
  unfold Runs
  have hR : checkVal r (.int .i16 true) = true := by
    rw [hr]; exact checkVal_int_iff.mpr ⟨_, rfl, truncateBits_idem _ _⟩
  refine stepV1_sysrootNum_exec_ok (body := Captured.body_0)
      (bb := ?bb) (sysOp := ?op) (args := ?args) (dst := ?dst) (tgt := ?tgt)
      (uw := ?uw) (mem1 := ?mem1)
      (v1 := val16 (widen b₁)) (v2 := val16 (widen b₂)) (resVal := r)
      (callerLocals1 := locs b₁ b₂ unset unset .dead unset .dead)
      (callerLocals2 := locs b₁ b₂ (imm r) unset .dead unset .dead)
      (oldOpt := none)
      ?h1 ?h2 ?h3 ?h4 ?h5 ?h6 ?h7 ?h8 ?h9 ?h10 ?h11 ?h12 ?h13 ?h14
      ?hBin ?hR ?hSet ?hRest
  case h1 => rfl
  case h2 => rfl
  case h3 => rfl
  case h4 => rfl
  case h5 => rfl
  case h6 => rfl
  case h7 => rfl
  case h8 => rfl
  case h9 => rfl
  case h10 => rfl
  case h11 => rfl
  case h12 => rfl
  case h13 => rfl
  case h14 => rfl
  case hBin => rw [hr]; exact evalBinOp_add_eq .i16 true (widen b₁) (widen b₂)
  case hR => exact hR
  case hSet => rfl
  case hRest => exact hRest

set_option maxHeartbeats 1000000 in
private theorem call_step_1 {b₁ b₂ : BitVec 128} {r : Val} (hr : r = result 1 b₁ b₂) {fuel : Nat}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    (hRest : execOutcomeState (P 1) onDone onFault fuel
      (st 1 1 0 (locs b₁ b₂ (imm r) unset .dead unset .dead))) :
    Runs (P 1) onDone onFault (fuel + 3)
      (st 1 0 10 (locs b₁ b₂ unset (wide b₁) .dead (wide b₂) .dead)) := by
  unfold Runs
  have hR : checkVal r (.int .i16 true) = true := by
    rw [hr]; exact checkVal_int_iff.mpr ⟨_, rfl, truncateBits_idem _ _⟩
  refine stepV1_sysrootNum_exec_ok (body := Captured.body_1)
      (bb := ?bb) (sysOp := ?op) (args := ?args) (dst := ?dst) (tgt := ?tgt)
      (uw := ?uw) (mem1 := ?mem1)
      (v1 := val16 (widen b₁)) (v2 := val16 (widen b₂)) (resVal := r)
      (callerLocals1 := locs b₁ b₂ unset unset .dead unset .dead)
      (callerLocals2 := locs b₁ b₂ (imm r) unset .dead unset .dead)
      (oldOpt := none)
      ?h1 ?h2 ?h3 ?h4 ?h5 ?h6 ?h7 ?h8 ?h9 ?h10 ?h11 ?h12 ?h13 ?h14
      ?hBin ?hR ?hSet ?hRest
  case h1 => rfl
  case h2 => rfl
  case h3 => rfl
  case h4 => rfl
  case h5 => rfl
  case h6 => rfl
  case h7 => rfl
  case h8 => rfl
  case h9 => rfl
  case h10 => rfl
  case h11 => rfl
  case h12 => rfl
  case h13 => rfl
  case h14 => rfl
  case hBin => rw [hr]; exact evalBinOp_sub_eq .i16 true (widen b₁) (widen b₂)
  case hR => exact hR
  case hSet => rfl
  case hRest => exact hRest

set_option maxHeartbeats 1000000 in
private theorem call_step_2 {b₁ b₂ : BitVec 128} {r : Val} (hr : r = result 2 b₁ b₂) {fuel : Nat}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    (hRest : execOutcomeState (P 2) onDone onFault fuel
      (st 2 1 0 (locs b₁ b₂ (imm r) unset .dead unset .dead))) :
    Runs (P 2) onDone onFault (fuel + 3)
      (st 2 0 10 (locs b₁ b₂ unset (wide b₁) .dead (wide b₂) .dead)) := by
  unfold Runs
  have hR : checkVal r (.int .i16 true) = true := by
    rw [hr]; exact checkVal_int_iff.mpr ⟨_, rfl, truncateBits_idem _ _⟩
  refine stepV1_sysrootNum_exec_ok (body := Captured.body_2)
      (bb := ?bb) (sysOp := ?op) (args := ?args) (dst := ?dst) (tgt := ?tgt)
      (uw := ?uw) (mem1 := ?mem1)
      (v1 := val16 (widen b₁)) (v2 := val16 (widen b₂)) (resVal := r)
      (callerLocals1 := locs b₁ b₂ unset unset .dead unset .dead)
      (callerLocals2 := locs b₁ b₂ (imm r) unset .dead unset .dead)
      (oldOpt := none)
      ?h1 ?h2 ?h3 ?h4 ?h5 ?h6 ?h7 ?h8 ?h9 ?h10 ?h11 ?h12 ?h13 ?h14
      ?hBin ?hR ?hSet ?hRest
  case h1 => rfl
  case h2 => rfl
  case h3 => rfl
  case h4 => rfl
  case h5 => rfl
  case h6 => rfl
  case h7 => rfl
  case h8 => rfl
  case h9 => rfl
  case h10 => rfl
  case h11 => rfl
  case h12 => rfl
  case h13 => rfl
  case h14 => rfl
  case hBin => rw [hr]; exact evalBinOp_mul_eq .i16 true (widen b₁) (widen b₂)
  case hR => exact hR
  case hSet => rfl
  case hRest => exact hRest

section Trace

set_option maxHeartbeats 1000000

variable {d : Nat} (hd : IsKernel d) {b₁ b₂ : BitVec 128}

include hd

-- Block 0, statements 0 to 9.

private theorem s0 : evalStep (P d) 0 (st d 0 0 (locs b₁ b₂ unset .dead .dead .dead .dead)) =
    .step (st d 0 1 (locs b₁ b₂ unset unset .dead .dead .dead)) := by
  rcases hd with rfl | rfl | rfl <;> rfl

private theorem s1 : evalStep (P d) 0 (st d 0 1 (locs b₁ b₂ unset unset .dead .dead .dead)) =
    .step (st d 0 2 (locs b₁ b₂ unset unset unset .dead .dead)) := by
  rcases hd with rfl | rfl | rfl <;> rfl

private theorem s2 (h₁ : IsI8 b₁) :
    evalStep (P d) 0 (st d 0 2 (locs b₁ b₂ unset unset unset .dead .dead)) =
    .step (st d 0 3 (locs b₁ b₂ unset unset (imm (arg8 b₁)) .dead .dead)) := by
  have hC : checkVal (arg8 b₁) (.int .i8 true) = true :=
    checkVal_int_iff.mpr ⟨b₁, rfl, h₁⟩
  rcases hd with rfl | rfl | rfl <;>
    (refine write_step (lsW := locs b₁ b₂ unset unset unset .dead .dead)
      (lid := 4) (old := none) ?_ hC rfl rfl; rfl)

private theorem s3 :
    evalStep (P d) 0 (st d 0 3 (locs b₁ b₂ unset unset (imm (arg8 b₁)) .dead .dead)) =
    .step (st d 0 4 (locs b₁ b₂ unset (wide b₁) unset .dead .dead)) := by
  have hC : checkVal (val16 (widen b₁)) (.int .i16 true) = true :=
    checkVal_int_iff.mpr ⟨_, rfl, truncateBits_idem _ _⟩
  rcases hd with rfl | rfl | rfl <;>
    (refine write_step (lsW := locs b₁ b₂ unset unset unset .dead .dead)
      (lid := 3) (old := none) ?_ hC rfl rfl; rfl)

private theorem s4 :
    evalStep (P d) 0 (st d 0 4 (locs b₁ b₂ unset (wide b₁) unset .dead .dead)) =
    .step (st d 0 5 (locs b₁ b₂ unset (wide b₁) .dead .dead .dead)) := by
  rcases hd with rfl | rfl | rfl <;> rfl

private theorem s5 :
    evalStep (P d) 0 (st d 0 5 (locs b₁ b₂ unset (wide b₁) .dead .dead .dead)) =
    .step (st d 0 6 (locs b₁ b₂ unset (wide b₁) .dead unset .dead)) := by
  rcases hd with rfl | rfl | rfl <;> rfl

private theorem s6 :
    evalStep (P d) 0 (st d 0 6 (locs b₁ b₂ unset (wide b₁) .dead unset .dead)) =
    .step (st d 0 7 (locs b₁ b₂ unset (wide b₁) .dead unset unset)) := by
  rcases hd with rfl | rfl | rfl <;> rfl

private theorem s7 (h₂ : IsI8 b₂) :
    evalStep (P d) 0 (st d 0 7 (locs b₁ b₂ unset (wide b₁) .dead unset unset)) =
    .step (st d 0 8 (locs b₁ b₂ unset (wide b₁) .dead unset (imm (arg8 b₂)))) := by
  have hC : checkVal (arg8 b₂) (.int .i8 true) = true :=
    checkVal_int_iff.mpr ⟨b₂, rfl, h₂⟩
  rcases hd with rfl | rfl | rfl <;>
    (refine write_step (lsW := locs b₁ b₂ unset (wide b₁) .dead unset unset)
      (lid := 6) (old := none) ?_ hC rfl rfl; rfl)

private theorem s8 :
    evalStep (P d) 0
      (st d 0 8 (locs b₁ b₂ unset (wide b₁) .dead unset (imm (arg8 b₂)))) =
    .step (st d 0 9 (locs b₁ b₂ unset (wide b₁) .dead (wide b₂) unset)) := by
  have hC : checkVal (val16 (widen b₂)) (.int .i16 true) = true :=
    checkVal_int_iff.mpr ⟨_, rfl, truncateBits_idem _ _⟩
  rcases hd with rfl | rfl | rfl <;>
    (refine write_step (lsW := locs b₁ b₂ unset (wide b₁) .dead unset unset)
      (lid := 5) (old := none) ?_ hC rfl rfl; rfl)

private theorem s9 :
    evalStep (P d) 0 (st d 0 9 (locs b₁ b₂ unset (wide b₁) .dead (wide b₂) unset)) =
    .step (st d 0 10 (locs b₁ b₂ unset (wide b₁) .dead (wide b₂) .dead)) := by
  rcases hd with rfl | rfl | rfl <;> rfl

private theorem call_step {r : Val} (hr : r = result d b₁ b₂) {fuel : Nat}
    {onDone : TerminalOut → Prop} {onFault : FaultKind → Prop}
    (hRest : execOutcomeState (P d) onDone onFault fuel
      (st d 1 0 (locs b₁ b₂ (imm r) unset .dead unset .dead))) :
    Runs (P d) onDone onFault (fuel + 3)
      (st d 0 10 (locs b₁ b₂ unset (wide b₁) .dead (wide b₂) .dead)) := by
  rcases hd with rfl | rfl | rfl
  · exact call_step_0 hr hRest
  · exact call_step_1 hr hRest
  · exact call_step_2 hr hRest

-- Block 1: `StorageDead(_5)`, `StorageDead(_3)`, `return`.

private theorem s11 :
    evalStep (P d) 0
      (st d 1 0 (locs b₁ b₂ (imm (result d b₁ b₂)) unset .dead unset .dead)) =
    .step (st d 1 1 (locs b₁ b₂ (imm (result d b₁ b₂)) unset .dead .dead .dead)) := by
  rcases hd with rfl | rfl | rfl <;> rfl

private theorem s12 :
    evalStep (P d) 0
      (st d 1 1 (locs b₁ b₂ (imm (result d b₁ b₂)) unset .dead .dead .dead)) =
    .step (st d 1 2 (locs b₁ b₂ (imm (result d b₁ b₂)) .dead .dead .dead .dead)) := by
  rcases hd with rfl | rfl | rfl <;> rfl

private theorem s13 :
    evalStep (P d) 0
      (st d 1 2 (locs b₁ b₂ (imm (result d b₁ b₂)) .dead .dead .dead .dead)) =
    .done (.returned ⟨result d b₁ b₂, ⟨[]⟩⟩) := by
  rcases hd with rfl | rfl | rfl <;> rfl

end Trace

/-- Body `d` returns `result d b₁ b₂` after 16 steps. -/
private theorem exec_kernel {d : Nat} (hd : IsKernel d) {b₁ b₂ : BitVec 128}
    (h₁ : IsI8 b₁) (h₂ : IsI8 b₂) :
    execProg (P d) 16 (call b₁ b₂)
      (fun o => o = .returned ⟨result d b₁ b₂, ⟨[]⟩⟩) := by
  have hInit : initState (P d) (call b₁ b₂) =
      .ok (st d 0 0 (locs b₁ b₂ unset .dead .dead .dead .dead)) := by
    rcases hd with rfl | rfl | rfl
    · exact initState_entryProgForBody (p := Captured.program) (defId := 0)
        (body := Captured.body_0) rfl rfl (valid_args h₁ h₂)
    · exact initState_entryProgForBody (p := Captured.program) (defId := 1)
        (body := Captured.body_1) rfl rfl (valid_args h₁ h₂)
    · exact initState_entryProgForBody (p := Captured.program) (defId := 2)
        (body := Captured.body_2) rfl rfl (valid_args h₁ h₂)
  unfold execProg
  rw [hInit]
  refine stepV1_exec_step (s0 hd) ?_
  refine stepV1_exec_step (s1 hd) ?_
  refine stepV1_exec_step (s2 hd h₁) ?_
  refine stepV1_exec_step (s3 hd) ?_
  refine stepV1_exec_step (s4 hd) ?_
  refine stepV1_exec_step (s5 hd) ?_
  refine stepV1_exec_step (s6 hd) ?_
  refine stepV1_exec_step (s7 hd h₂) ?_
  refine stepV1_exec_step (s8 hd) ?_
  refine stepV1_exec_step (s9 hd) ?_
  rw [← runs_eq]
  refine call_step hd rfl ?_
  refine stepV1_exec_step (s11 hd) ?_
  refine stepV1_exec_step (s12 hd) ?_
  exact stepV1_exec_done (s13 hd) rfl

/-! ## The returned value -/

private theorem opAt_range {d : Nat} (hd : IsKernel d) {a b : Int}
    (ha : -128 ≤ a ∧ a < 128) (hb : -128 ≤ b ∧ b < 128) :
    -32768 ≤ opAt d a b ∧ opAt d a b < 32768 := by
  rcases hd with rfl | rfl | rfl
  · show -32768 ≤ a + b ∧ a + b < 32768
    omega
  · show -32768 ≤ a - b ∧ a - b < 32768
    omega
  · exact mul_range ha hb

/-- The returned `i16` is exact: its value is `opAt d a b`, unwrapped. -/
private theorem result_value {d : Nat} (hd : IsKernel d) {b₁ b₂ : BitVec 128}
    (h₁ : IsI8 b₁) (h₂ : IsI8 b₂) :
    specInt (result d b₁ b₂) = opAt d (i8Value b₁) (i8Value b₂) := by
  have hS : ∀ s, specInt (.scalar s) = decodeScalar s := fun _ => rfl
  unfold result val16
  rw [hS, decode_widen h₁, decode_widen h₂]
  have hr := opAt_range hd (i8Value_range h₁) (i8Value_range h₂)
  exact decode_i16 _ hr.1 hr.2

private theorem result_valid (d : Nat) (b₁ b₂ : BitVec 128) :
    checkVal (result d b₁ b₂) (.int .i16 true) = true :=
  checkVal_int_iff.mpr ⟨_, rfl, truncateBits_idem _ _⟩

/-- A call of body `d` is well formed, cannot diverge, and every run returns
`result d b₁ b₂`. -/
private theorem kernel_run {d : Nat} (hd : IsKernel d) {b₁ b₂ : BitVec 128}
    (h₁ : IsI8 b₁) (h₂ : IsI8 b₂) :
    WellFormed (P d) (call b₁ b₂) ∧
      Behavior (P d) (call b₁ b₂) (.returned ⟨result d b₁ b₂, ⟨[]⟩⟩) ∧
      ¬ Diverges (P d) (call b₁ b₂) ∧
      ∀ out, Behavior (P d) (call b₁ b₂) out →
        out = .returned ⟨result d b₁ b₂, ⟨[]⟩⟩ := by
  have h := spec_and_behavior_of_wp_eq (wpProg_of_execProg (exec_kernel hd h₁ h₂))
  exact ⟨h.1, h.2.1, h.2.2.1, fun out hB => ((h.2.2.2 _ rfl).2 out hB).symm⟩

/-! ## Constants -/

/-- `i8` argument bits for `0`, `1` and `-1`. -/
private def zeroI8 : BitVec 128 := BitVec.ofNat 128 0
private def oneI8 : BitVec 128 := BitVec.ofNat 128 1
private def minusOneI8 : BitVec 128 := BitVec.ofNat 128 255

private theorem zero_isI8 : IsI8 zeroI8 := truncateBits_of_toNat_lt (by decide)
private theorem one_isI8 : IsI8 oneI8 := truncateBits_of_toNat_lt (by decide)
private theorem minusOne_isI8 : IsI8 minusOneI8 := truncateBits_of_toNat_lt (by decide)

private theorem zero_val : i8Value zeroI8 = 0 := by
  unfold i8Value
  rw [decodeScalar_signed_of_lt_half (w := .i8) (b := zeroI8) (by decide)]
  rfl

private theorem one_val : i8Value oneI8 = 1 := by
  unfold i8Value
  rw [decodeScalar_signed_of_lt_half (w := .i8) (b := oneI8) (by decide)]
  rfl

private theorem minusOne_val : i8Value minusOneI8 = -1 := by
  unfold i8Value
  rw [decodeScalar_signed_of_ge_half (w := .i8) (b := minusOneI8) (by decide)
    (by decide)]
  rfl

/-! ## The contracts -/

/-- What `BodySatisfiesEntry` needs about body `d`, for every call in its
entry domain: well formed, no divergence, an exact valid `i16` on return, and
neither unwinding nor aborting. -/
private theorem kernel_entry {d : Nat} (hd : IsKernel d) {body : Body}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies d = some body)
    (q : Query) (hDom : ValidEntryArgs body q.args ∧ q.callerMem = ⟨[]⟩) :
    WellFormed (P d) q ∧ ¬ Diverges (P d) q ∧
    (∀ r m, (∃ out, Behavior (P d) q out ∧ mapMirTerminalOut out = .returned r m) →
      ValidMirReturnVal body r m ∧
      specInt r = opAt d (specInt (specArg q 0)) (specInt (specArg q 1))) ∧
    (∀ m, ¬ ∃ out, Behavior (P d) q out ∧ mapMirTerminalOut out = .unwound m) ∧
    (∀ m, ¬ ∃ out, Behavior (P d) q out ∧ mapMirTerminalOut out = .aborted m) := by
  obtain ⟨args, cm⟩ := q
  obtain ⟨hValid, hCm⟩ := hDom
  dsimp only at hValid hCm
  subst hCm
  have hArgs : checkArgsMatch args [.int .i8 true, .int .i8 true] = true := by
    rcases hd with rfl | rfl | rfl <;>
    · injection hBody with hEq
      subst hEq
      exact hValid
  obtain ⟨b₁, b₂, rfl, h₁, h₂⟩ := args_inv hArgs
  have hRun := kernel_run hd h₁ h₂
  refine ⟨hRun.1, hRun.2.2.1, ?_, ?_, ?_⟩
  · rintro r m ⟨out, hBeh, hMap⟩
    have hOut := hRun.2.2.2 out hBeh
    subst hOut
    injection hMap with hR hM
    subst hR hM
    refine ⟨?_, result_value hd h₁ h₂⟩
    rcases hd with rfl | rfl | rfl <;>
    · injection hBody with hEq
      subst hEq
      exact ⟨result_valid _ _ _, rfl⟩
  · rintro m ⟨out, hBeh, hMap⟩
    have hOut := hRun.2.2.2 out hBeh
    subst hOut
    cases hMap
  · rintro m ⟨out, hBeh, hMap⟩
    have hOut := hRun.2.2.2 out hBeh
    subst hOut
    cases hMap

/-- Body `d` satisfies a total, safe-Rust contract `e` whose return
postcondition follows from exactness. -/
private theorem body_sat {d : Nat} (hd : IsKernel d) {body : Body}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies d = some body)
    (gaps : List DisclosedGap)
    (e : VerifiedEntry MirSignature Query Val CallerMemory)
    (hId : body.identity = e.identity)
    (hSig : bodyMatchesMirSignature body e.sig = true)
    (hUnsafe : body.isUnsafe = false)
    (hPre : ∀ q, e.contract.behaviorPre q)
    (hInh : e.requireInhabited = true)
    (hPost : ∀ q r m,
      specInt r = opAt d (specInt (specArg q 0)) (specInt (specArg q 1)) →
      e.contract.postReturn q r m) :
    BodySatisfiesEntry MirProfileV1 Captured.program d gaps body e := by
  refine ⟨rfl, hId, hSig, absurd_mem_nil, fun q hDom _ => (kernel_entry hd hBody q hDom).1,
    fun q hDom _ => ?_, Or.inl ⟨hInh, Or.inl ⟨call zeroI8 zeroI8, ?_, ?_⟩⟩⟩
  · have h := kernel_entry hd hBody q hDom
    refine ⟨fun _ => h.2.1, fun r m hP => ?_, fun m hP => absurd hP (h.2.2.2.1 m),
      fun m hP => absurd hP (h.2.2.2.2 m)⟩
    have hR := h.2.2.1 r m hP
    exact ⟨hR.1, hPost q r m hR.2⟩
  · refine ⟨?_, rfl⟩
    show ValidEntryArgs body [.scalar ⟨.i8, true, zeroI8⟩, .scalar ⟨.i8, true, zeroI8⟩]
    rcases hd with rfl | rfl | rfl <;>
    · injection hBody with hEq
      subst hEq
      exact valid_args zero_isI8 zero_isI8
  · exact ⟨fun h => absurd (hUnsafe.symm.trans h) Bool.noConfusion, hPre _⟩

/-- Byte `i` of a byte list, `0` past its end. -/
private def byteAt : List UInt8 → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x.toNat
  | _ :: xs, n + 1 => byteAt xs n

/-- Two strings that differ in their byte 18 (the identities
`rust-path-v1::exp_{add,mul,sub}` differ only there). -/
private theorem ne_at_18 {a b : String}
    (h : Nat.beq (byteAt a.toByteArray.data.toList 18)
      (byteAt b.toByteArray.data.toList 18) = false) : a ≠ b := by
  intro hEq
  exact nat_ne_of_beq_false h
    (congrArg (fun s => byteAt s.toByteArray.data.toList 18) hEq)

set_option maxHeartbeats 1000000 in
theorem verify : Expected.claim := by
  dsimp only [Expected.claim, UnitMirEnvelopeTheorem, MirEnvelopeHolds]
  rw [show mirEnvelopeModel Captured.program = MirProfileV1 from rfl]
  dsimp only [EnvelopeTheorem, mkEnvelope, AllSpecLaws]
  refine ⟨rfl, fun _ => List.Mem.head _,
      ⟨⟨nonEmpty_profile_id, rfl, ?admitted, rfl, fun _ => List.Mem.head _,
          nonEmpty_oracle_id, ?shapes, fun _ hg => List.Mem.tail _ hg⟩,
        fun _ _ => ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩,
        ?nodup, ?entries, (fun _ h => by cases h), (fun _ h => by cases h),
        ?accounting⟩,
      True.intro, True.intro⟩
  case admitted =>
    intro defId b hGet
    match defId, hGet with
    | 0, hGet => injection hGet with hEq; subst hEq; rfl
    | 1, hGet => injection hGet with hEq; subst hEq; rfl
    | 2, hGet => injection hGet with hEq; subst hEq; rfl
    | _ + 3, hGet => cases hGet
  case shapes =>
    intro cs hMem
    cases hMem with
    | head => exact ⟨rfl, absurd_mem_nil⟩
    | tail _ h2 =>
      cases h2 with
      | head => exact ⟨rfl, absurd_mem_nil⟩
      | tail _ hNil => cases hNil
  case nodup =>
    refine ⟨ne_string_of_len_beq_false rfl, ?_, ne_string_of_len_beq_false rfl, ?_,
      ne_string_of_len_beq_false rfl, absurd_mem_nil, True.intro⟩
    · intro t hMem
      cases hMem with
      | head => exact ne_at_18 rfl
      | tail _ h2 =>
        cases h2 with
        | head => exact ne_at_18 rfl
        | tail _ hNil => cases hNil
    · intro t hMem
      cases hMem with
      | head => exact ne_at_18 rfl
      | tail _ hNil => cases hNil
  case entries =>
    intro e hMem
    cases hMem with
    | head =>
      exact ⟨0, Captured.body_0, rfl, body_sat (Or.inl rfl) rfl _ _ rfl rfl rfl
        (fun _ => True.intro) rfl (fun _ _ _ h => h)⟩
    | tail _ h2 =>
      cases h2 with
      | head =>
        exact ⟨2, Captured.body_2, rfl, body_sat (Or.inr (Or.inr rfl)) rfl _ _ rfl
          rfl rfl (fun _ => True.intro) rfl (fun _ _ _ h => h)⟩
      | tail _ h3 =>
        cases h3 with
        | head =>
          exact ⟨1, Captured.body_1, rfl, body_sat (Or.inr (Or.inl rfl)) rfl _ _
            rfl rfl rfl (fun _ => True.intro) rfl (fun _ _ _ h => h)⟩
        | tail _ hNil => cases hNil
  case accounting =>
    intro defId b hGet
    match defId, hGet with
    | 0, hGet => injection hGet with hEq; subst hEq; exact List.Mem.head _
    | 1, hGet =>
      injection hGet with hEq; subst hEq
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | 2, hGet =>
      injection hGet with hEq; subst hEq
      exact List.Mem.tail _ (List.Mem.head _)
    | _ + 3, hGet => cases hGet

/-! ## Laws

The contracts pin each kernel's result to the exact integer, so the exponent
laws behind `SiExponents` hold for the compiled kernels. These corollaries are
checked in the same `cargo anneal verify` run; they are not part of the
receipt's claim, whose `laws` list `anneal-spec-lower` leaves empty. -/

/-- Every run of body `d` on `b₁, b₂` returns normally, with value `v`. -/
def Returns (d : Nat) (b₁ b₂ : BitVec 128) (v : Int) : Prop :=
  (∃ r, Behavior (P d) (call b₁ b₂) (.returned ⟨r, ⟨[]⟩⟩)) ∧
  ¬ Diverges (P d) (call b₁ b₂) ∧
  ∀ out, Behavior (P d) (call b₁ b₂) out →
    ∃ r, out = .returned ⟨r, ⟨[]⟩⟩ ∧ specInt r = v

private theorem returns_kernel {d : Nat} (hd : IsKernel d) {b₁ b₂ : BitVec 128}
    (h₁ : IsI8 b₁) (h₂ : IsI8 b₂) :
    Returns d b₁ b₂ (opAt d (i8Value b₁) (i8Value b₂)) := by
  have h := kernel_run hd h₁ h₂
  exact ⟨⟨_, h.2.1⟩, h.2.2.1, fun out hB =>
    ⟨_, h.2.2.2 out hB, result_value hd h₁ h₂⟩⟩

private theorem add_ok {b₁ b₂ : BitVec 128} (h₁ : IsI8 b₁) (h₂ : IsI8 b₂) :
    Returns 0 b₁ b₂ (i8Value b₁ + i8Value b₂) :=
  returns_kernel (Or.inl rfl) h₁ h₂

private theorem sub_ok {b₁ b₂ : BitVec 128} (h₁ : IsI8 b₁) (h₂ : IsI8 b₂) :
    Returns 1 b₁ b₂ (i8Value b₁ - i8Value b₂) :=
  returns_kernel (Or.inr (Or.inl rfl)) h₁ h₂

private theorem mul_ok {b₁ b₂ : BitVec 128} (h₁ : IsI8 b₁) (h₂ : IsI8 b₂) :
    Returns 2 b₁ b₂ (i8Value b₁ * i8Value b₂) :=
  returns_kernel (Or.inr (Or.inr rfl)) h₁ h₂

private theorem returns_congr {d : Nat} {b₁ b₂ : BitVec 128} {v w : Int}
    (h : Returns d b₁ b₂ v) (e : v = w) : Returns d b₁ b₂ w :=
  e ▸ h

/-- Identity, commutativity, inverse, reciprocal and division-as-inverse laws
on the compiled `exp_add` (0), `exp_sub` (1) and `exp_mul` (2). -/
theorem laws {b₁ b₂ : BitVec 128} (h₁ : IsI8 b₁) (h₂ : IsI8 b₂) :
    -- Identity: x · 1 = x, x / 1 = x, x¹ = x, x⁰ = 1.
    Returns 0 b₁ zeroI8 (i8Value b₁) ∧ Returns 1 b₁ zeroI8 (i8Value b₁) ∧
    Returns 2 b₁ oneI8 (i8Value b₁) ∧ Returns 2 b₁ zeroI8 0 ∧
    -- Commutativity of `exp_add` and `exp_mul`.
    (∃ v, Returns 0 b₁ b₂ v ∧ Returns 0 b₂ b₁ v) ∧
    (∃ v, Returns 2 b₁ b₂ v ∧ Returns 2 b₂ b₁ v) ∧
    -- Inverse: x / x = 1.
    Returns 1 b₁ b₁ 0 ∧
    -- Reciprocal: x^(-1) = 1 / x.
    (∃ v, Returns 2 b₁ minusOneI8 v ∧ Returns 1 zeroI8 b₁ v) ∧
    -- Division multiplies by the inverse: x / y = x · y⁻¹.
    (∀ b₃, IsI8 b₃ → i8Value b₃ = -i8Value b₂ →
      ∃ v, Returns 1 b₁ b₂ v ∧ Returns 0 b₁ b₃ v) := by
  have hz := zero_isI8
  have ho := one_isI8
  have hm := minusOne_isI8
  refine ⟨?_, ?_, ?_, ?_, ⟨_, add_ok h₁ h₂, ?_⟩, ⟨_, mul_ok h₁ h₂, ?_⟩, ?_,
    ⟨_, mul_ok h₁ hm, ?_⟩, fun b₃ h₃ hNeg => ⟨_, sub_ok h₁ h₂, ?_⟩⟩
  · exact returns_congr (add_ok h₁ hz) (by rw [zero_val]; omega)
  · exact returns_congr (sub_ok h₁ hz) (by rw [zero_val]; omega)
  · exact returns_congr (mul_ok h₁ ho) (by rw [one_val]; omega)
  · exact returns_congr (mul_ok h₁ hz) (by rw [zero_val]; omega)
  · exact returns_congr (add_ok h₂ h₁) (by omega)
  · exact returns_congr (mul_ok h₂ h₁) (Int.mul_comm _ _)
  · exact returns_congr (sub_ok h₁ h₁) (by omega)
  · exact returns_congr (sub_ok hz h₁) (by rw [zero_val, minusOne_val]; omega)
  · exact returns_congr (add_ok h₁ h₃) (by omega)

end Proof
