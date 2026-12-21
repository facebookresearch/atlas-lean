/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Quantum.Wiesner

/-! # Regression tests for Wiesner's private-key quantum money -/

open scoped ComplexConjugate InnerProductSpace Matrix MState

namespace Cslib.Crypto.Wiesner

private abbrev BitString := Fin 1 → Qubit

private def bit (b : Qubit) : BitString := fun _ ↦ b

private noncomputable def basisState (b : Qubit) : MState BitString :=
  MState.pure (Ket.basis (bit b))

private def bank : Bool → Option (BitString × BitString)
  | false => none
  | true => some (bit 1, bit 0)

private theorem bank_false : bank false = none := rfl

private theorem bank_true : bank true = some (bit 1, bit 0) := rfl

private theorem bit_ne : bit 1 ≠ bit 0 := by
  intro h
  have he : (1 : Qubit) = 0 := congrFun h 0
  exact (by decide : (1 : Qubit) ≠ 0) he

-- The computational setting gives the basis projector, not a uniform mixture.
private theorem noteState_z_one : noteState (bit 1) (bit 0) = basisState 1 := by
  apply MState.ext_m
  ext a b
  rw [noteState_apply, Fin.prod_univ_one]
  have ha : a = bit 1 ↔ a 0 = 1 := by simp [funext_iff, bit, Fin.forall_fin_one]
  have hb : b = bit 1 ↔ b 0 = 1 := by simp [funext_iff, bit, Fin.forall_fin_one]
  by_cases ha' : a 0 = 1 <;> by_cases hb' : b 0 = 1 <;>
    simp [basisState, Ket.basis, Ket.apply, bit, Matrix.one_apply, ha, hb, eq_comm, ha', hb']

-- The first qubit is |1⟩ in the computational basis; the second is |−⟩.
example : (noteState (![1, 1] : Fin 2 → Qubit) ![0, 1]).m ![1, 0] ![1, 1] = -(1 / 2 : ℂ) := by
  rw [noteState_apply, Fin.prod_univ_two]
  have hs : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  change (1 : ℂ) * conj 1 * (Real.sqrt (1 / 2) • (1 : ℂ) *
    conj (Real.sqrt (1 / 2) • (-1 : ℂ))) = _
  simp only [Complex.real_smul, map_one, mul_one, one_mul, mul_neg, map_neg, Complex.conj_ofReal,
    ← Complex.ofReal_mul, hs, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

-- Empty strings still give a one-dimensional register with projector [1].
example (a b x θ : Fin 0 → Qubit) : (noteState x θ).m a b = 1 := by
  rw [noteState_apply, Fin.prod_univ_zero]

-- The new serial receives the sampled key; the occupied one keeps its own key.
example : ((issue bank false bank_false).var (bit 0, bit 1)).1 false = some (bit 0, bit 1) ∧
    ((issue bank false bank_false).var (bit 0, bit 1)).1 true = some (bit 1, bit 0) := by
  simp [issue_ledger_apply, bank_true]

example (key : BitString × BitString) :
    ((issue bank false bank_false).distr key : ℝ) = 1 / 4 := by
  norm_num [issue_key_probability]

example (key : (Fin 0 → Qubit) × (Fin 0 → Qubit)) :
    ((issue (fun _ : Unit ↦ none) () rfl).distr key : ℝ) = 1 := by
  norm_num [issue_key_probability]

private theorem inner_pure_basis {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (v : d) : (⟪ρ, MState.pure (Ket.basis v)⟫_Prob : ℝ) = (ρ.m v v).re := by
  have hv : (MState.pure (Ket.basis v)).m = Matrix.single v v (1 : ℂ) := by
    ext i j
    by_cases hi : v = i <;> by_cases hj : v = j <;>
      simp [MState.pure_apply, Ket.basis, Ket.apply, Matrix.single_apply, hi, hj]
  rw [MState.val_inner, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex,
    MState.mat_M, MState.mat_M, hv, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]

private theorem basis_overlaps : (⟪basisState 1, basisState 0⟫_Prob : ℝ) = 0 ∧
    (⟪basisState 1, basisState 1⟫_Prob : ℝ) = 1 := by
  simp only [basisState, inner_pure_basis, MState.pure_apply]
  simp [Ket.basis, Ket.apply, bit_ne]

-- An orthogonal candidate and a matching candidate have probabilities 0 and 1.
example : (verifyProb bank true (basisState 0) : ℝ) = 0 ∧
    (verifyProb bank true (basisState 1) : ℝ) = 1 := by
  simpa only [verifyProb_of_record bank true (bit 1) (bit 0) bank_true, noteState_z_one]
    using basis_overlaps

-- A cross-basis candidate receives probability 1/2 rather than 0 or 1.
example : (verifyProb (fun _ : Unit ↦ some (bit 1, bit 1)) () (basisState 0) : ℝ) = 1 / 2 := by
  rw [verifyProb_of_record (fun _ : Unit ↦ some (bit 1, bit 1)) () (bit 1) (bit 1) rfl]
  simp only [basisState, inner_pure_basis, noteState_apply, Fin.prod_univ_one]
  have hs : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  change (Real.sqrt (1 / 2) • (1 : ℂ) * conj (Real.sqrt (1 / 2) • (1 : ℂ))).re = _
  simp only [Complex.real_smul, mul_one, Complex.conj_ofReal, ← Complex.ofReal_mul, hs,
    Complex.ofReal_re]

example : verifyProb bank false (basisState 1) = 0 := verifyProb_of_unknown bank false bank_false _

-- Both matching outputs are accepted. Either register alone can cause rejection.
example :
    (doubleAcceptProb bank true (CPTPMap.replacement (basisState 1 ⊗ᴹ basisState 1)) : ℝ) = 1 ∧
    (doubleAcceptProb bank true (CPTPMap.replacement (basisState 0 ⊗ᴹ basisState 1)) : ℝ) = 0 ∧
    (doubleAcceptProb bank true (CPTPMap.replacement (basisState 1 ⊗ᴹ basisState 0)) : ℝ) = 0 := by
  simp [doubleAcceptProb_of_record bank true (bit 1) (bit 0) bank_true,
    noteState_z_one, MState.prod_inner_prod, basis_overlaps.1, basis_overlaps.2]

-- It is the genuine note, not an independent input, that is passed to the channel.
example (A : CPTPMap BitString (BitString × BitString))
    (hA : A (basisState 1) = basisState 1 ⊗ᴹ basisState 1) :
    (doubleAcceptProb bank true A : ℝ) = 1 := by
  simp [doubleAcceptProb_of_record bank true (bit 1) (bit 0) bank_true,
    noteState_z_one, hA, MState.prod_inner_prod, basis_overlaps.2]

-- Bell outputs pass both checks with probability 1/2, not the product 1/4 of the marginals.
example : (doubleAcceptProb bank true
      (CPTPMap.replacement (MState.pure (Ket.MES BitString))) : ℝ) = 1 / 2 := by
  have hp : basisState 1 ⊗ᴹ basisState 1 = MState.pure (Ket.basis (bit 1, bit 1)) := by
    rw [basisState, ← MState.pure_prod_pure]
    congr 1
    apply Ket.ext
    rintro ⟨a, b⟩
    by_cases ha : bit 1 = a <;> by_cases hb : bit 1 = b <;>
      simp [Ket.apply, Ket.prod, Ket.basis, ha, hb]
  rw [doubleAcceptProb_of_record bank true (bit 1) (bit 0) bank_true, CPTPMap.replacement_apply,
    noteState_z_one, hp, MState.val_inner, HermitianMat.inner_eq_re_trace, Matrix.trace_mul_comm,
    ← HermitianMat.inner_eq_re_trace, ← MState.val_inner, inner_pure_basis]
  have hc : Fintype.card BitString = 2 := by simp [BitString, Qubit]
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  norm_num [MState.pure_apply, Ket.apply, Ket.MES, hc, one_div_mul_one_div]
  rw [div_mul_div_comm, hs]
  norm_num

example : doubleAcceptProb bank false (CPTPMap.replacement (basisState 1 ⊗ᴹ basisState 1)) = 0 :=
  doubleAcceptProb_of_unknown bank false bank_false _

-- Client: carry the issued state and its updated ledger into verification at the new serial.
example :
    let note := (issue bank false bank_false).var (bit 1, bit 0)
    (verifyProb note.1 false note.2 : ℝ) = 1 := by
  dsimp only
  have hr : ((issue bank false bank_false).var (bit 1, bit 0)).1 false = some (bit 1, bit 0) := by
    simp [issue_ledger_apply]
  rw [verifyProb_of_record _ _ _ _ hr, issue_state, noteState_z_one]
  exact basis_overlaps.2

end Cslib.Crypto.Wiesner
