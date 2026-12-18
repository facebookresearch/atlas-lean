/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.OracleClasses
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tests: BQP and average-case polynomial time relative to an oracle

* The oracle flip on two qubits, with query qubit `0` and answer qubit `1`, for the oracle that
  is true exactly at the one-bit string `1`: it exchanges the basis indices `1` and `3` and fixes
  `0` and `2`.
* One oracle gate with no query qubit and answer qubit `0` computes `x ↦ x₀ ⊕ O(ε)` with
  certainty, so this decision problem is in `BQPWithOracle O` for every oracle `O`.
* The decision problem true exactly at the bitstrings with no true bit is in
  `AvgPWithOracle O` for every oracle `O`: the constant-false algorithm errs at exactly one
  bitstring of each length.
-/

namespace Cslib.Complexity.Classes.OracleClassesTests

set_option autoImplicit false

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory

/-! ### The oracle flip on two qubits -/

/-- The oracle that is true exactly at the one-bit string `1`. -/
def oneBitOracle (y : List Bool) : Bool := y == [true]

/-- Qubit `0` of the index `1` is `1`, so the oracle answers true and qubit `1` flips. -/
example : oracleFlip oneBitOracle 2 0 1 1 = 3 := by decide

/-- The flip is undone on the index `3`, whose qubit `0` is also `1`. -/
example : oracleFlip oneBitOracle 2 0 1 3 = 1 := by decide

/-- Qubit `0` of the indices `0` and `2` is `0`, so the oracle answers false. -/
example : oracleFlip oneBitOracle 2 0 1 0 = 0 ∧ oracleFlip oneBitOracle 2 0 1 2 = 2 := by
  decide

/-- The oracle gate maps the basis state `|1⟩` to the basis state `|3⟩`. -/
example : applyOracleGate oneBitOracle 2 0 1 (Pi.single 1 1) = Pi.single 3 1 := by
  rw [applyOracleGate_single]
  congr 1

/-! ### A decision problem in `BQPWithOracle O` -/

/-- The decision problem $x \mapsto x_0 \oplus O(\varepsilon)$ for an oracle $O$: the exclusive
or of the first bit of $x$, taken false for the empty bitstring, and the value of $O$ at the empty
bitstring $\varepsilon$. -/
def firstBitXorOracle (O : List Bool → Bool) : DecisionProblem :=
  fun x => xor (x.headD false) (O [])

private theorem qNumOf_lt (x : List Bool) : qNumOf x < 2 ^ x.length := by
  induction x with
  | nil => simp [qNumOf]
  | cons b x ih => cases b <;> simp only [qNumOf, List.length_cons, pow_succ] <;> simp <;> omega

private theorem qNumOf_lt_add (x : List Bool) (a : ℕ) : qNumOf x < 2 ^ (x.length + a) :=
  (qNumOf_lt x).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))

/-- The BQP initial state is the basis state of the index `qNumOf x`. -/
private theorem bqpInitState_eq_single (x : List Bool) (a : ℕ) :
    bqpInitState x a = Pi.single (⟨qNumOf x, qNumOf_lt_add x a⟩ : Fin (2 ^ (x.length + a))) 1 := by
  funext s
  have key : (s.val % 2 ^ x.length = qNumOf x ∧ s.val / 2 ^ x.length = 0) ↔
      s.val = qNumOf x := by
    constructor
    · rintro ⟨h1, h2⟩
      have hlt : s.val < 2 ^ x.length := by
        by_contra hge
        exact (Nat.div_pos (Nat.le_of_not_lt hge) (by positivity)).ne' h2
      rwa [Nat.mod_eq_of_lt hlt] at h1
    · intro h
      have hlt : s.val < 2 ^ x.length := h ▸ qNumOf_lt x
      exact ⟨by rw [Nat.mod_eq_of_lt hlt, h], Nat.div_eq_of_lt hlt⟩
  have hval : bqpInitState x a s = (if s.val % 2 ^ x.length = qNumOf x then 1 else 0) *
      (if s.val / 2 ^ x.length = 0 then 1 else 0) := rfl
  rw [hval, Pi.single_apply]
  by_cases hs : s = ⟨qNumOf x, qNumOf_lt_add x a⟩
  · subst hs
    have hlt := qNumOf_lt x
    simp [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
  · have hs' : s.val ≠ qNumOf x := fun h => hs (Fin.ext h)
    by_cases h1 : s.val % 2 ^ x.length = qNumOf x
    · have h2 : ¬ s.val / 2 ^ x.length = 0 := fun h2 => hs' (key.mp ⟨h1, h2⟩)
      simp [h1, h2, hs]
    · simp [h1, hs]

/-- The acceptance probability of a basis state is `1` when its qubit `0` is `1`, else `0`. -/
private theorem acceptProb_single {N : ℕ} (t : Fin (2 ^ N)) :
    acceptProb (Pi.single t (1 : ℂ)) = if qBit 0 t.val = 1 then 1 else 0 := by
  unfold acceptProb
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hs
    simp [Pi.single_eq_of_ne hs]
  · intro h
    exact absurd (Finset.mem_univ t) h

private theorem qBit_zero_qNumOf (x : List Bool) :
    qBit 0 (qNumOf x) = if x.headD false then 1 else 0 := by
  cases x with
  | nil => rfl
  | cons b x =>
    cases b <;> apply Fin.ext <;> simp [qBit, qNumOf]

/-- On `|x| + a ≥ 1` qubits, the one-gate circuit accepts with probability `1` when
`x₀ ⊕ O(ε)` is true and with probability `0` otherwise. -/
private theorem acceptProb_firstBitXorOracle (O : List Bool → Bool) (x : List Bool) (a : ℕ)
    (ha : 0 < x.length + a) :
    acceptProb (applyOracleCircuit O (x.length + a) [(true, 0, 0, [])] (bqpInitState x a)) =
      if firstBitXorOracle O x = true then 1 else 0 := by
  have hcirc : ∀ ψ : Fin (2 ^ (x.length + a)) → ℂ,
      applyOracleCircuit O (x.length + a) [(true, 0, 0, [])] ψ =
        applyOracleGate O (x.length + a) 0 0 ψ := fun ψ => rfl
  rw [hcirc, bqpInitState_eq_single, applyOracleGate_single, acceptProb_single]
  have hflip : oracleFlip O (x.length + a) 0 0 ⟨qNumOf x, qNumOf_lt_add x a⟩ =
      if O [] then QuantumGates.flipBit (x.length + a) 0 ⟨qNumOf x, qNumOf_lt_add x a⟩
      else ⟨qNumOf x, qNumOf_lt_add x a⟩ := by
    simp [oracleFlip]
  have hfx : firstBitXorOracle O x = xor (x.headD false) (O []) := rfl
  have hq0 := qBit_zero_qNumOf x
  have hq1 : qBit 0 (QuantumGates.flipBit (x.length + a) 0 ⟨qNumOf x, qNumOf_lt_add x a⟩).val =
      (if x.headD false then 1 else 0) + 1 := by
    rw [QuantumGates.qBit_flipBit_self ha, ← hq0]
  rw [hflip, hfx]
  cases hO : O [] <;> cases hx : x.headD false <;> rw [hx] at hq0 hq1 <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at hq0 hq1 ⊢
  · rw [hq0]
    simp
  · rw [hq0]
    simp
  · rw [hq1]
    simp
  · rw [hq1]
    simp

/-- **An oracle-dependent decision problem in `BQPWithOracle O`.** For every oracle $O$, the
decision problem $x \mapsto x_0 \oplus O(\varepsilon)$ is in $\mathrm{BQP}^O$: on $|x| + 1$
qubits, the single oracle gate with no query qubit and answer qubit $0$ flips qubit $0$, which
holds $x_0$, exactly when $O(\varepsilon)$ is true. -/
theorem firstBitXorOracle_mem_BQPWithOracle (O : List Bool → Bool) :
    firstBitXorOracle O ∈ BQPWithOracle O := by
  refine ⟨1, 1, fun _ => [(true, 0, 0, [])], Cslib.Complexity.isPolyTime_const _, ?_, ?_, ?_⟩
  · intro x
    simp
  · intro x g hg
    rw [List.mem_singleton] at hg
    subst hg
    simp [OracleCircuitGateWellFormed]
  · intro x
    rw [acceptProb_firstBitXorOracle O x _ (by simp)]
    constructor
    · intro h
      simp only [h, ↓reduceIte]
      norm_num
    · intro h
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      norm_num

/-! ### A decision problem in `AvgPWithOracle O` -/

/-- The decision problem true exactly at the bitstrings with no true bit, the empty bitstring
included. -/
def noTrueBit : DecisionProblem := fun x => !x.any id

/-- The constant-false algorithm, which makes no query, decides the constant-false decision
problem relative to every oracle. -/
theorem const_false_mem_PWithOracle (O : List Bool → Bool) :
    (fun _ : List Bool => false) ∈ PWithOracle O := by
  refine ⟨0, 0, fun _ => [], fun _ => false, Cslib.Complexity.isPolyTime_const _,
    Cslib.Complexity.isPolyTime_const _, ?_⟩
  intro x
  simp [evalOracle]

/-- At each length the constant-false algorithm errs on `noTrueBit` only at the all-false
bitstring. -/
private theorem setOf_noTrueBit_ne_false (n : ℕ) :
    {x : Fin n → Bool | noTrueBit (List.ofFn x) ≠ (fun _ : List Bool => false) (List.ofFn x)} =
      {fun _ => false} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, noTrueBit, ne_eq, Bool.not_eq_false,
    Bool.not_eq_true', List.any_eq_false, List.mem_ofFn, id_eq, funext_iff]
  constructor
  · intro h i
    have := h (x i) ⟨i, rfl⟩
    simpa using this
  · rintro h b ⟨i, rfl⟩
    simp [h i]

/-- **A decision problem in `AvgPWithOracle O` decided with errors.** For every oracle $O$, the
decision problem true exactly at the bitstrings with no true bit is in $\mathrm{AvgP}^O$: the
constant-false algorithm errs exactly at the all-false bitstring of each length $n$, a fraction
$2^{-n} \to 0$ of the bitstrings of length $n$. -/
theorem noTrueBit_mem_AvgPWithOracle (O : List Bool → Bool) : noTrueBit ∈ AvgPWithOracle O := by
  refine ⟨fun _ => false, const_false_mem_PWithOracle O, ?_⟩
  simp only [setOf_noTrueBit_ne_false, Set.ncard_singleton, Nat.cast_one]
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  simpa [div_pow] using h

end Cslib.Complexity.Classes.OracleClassesTests
