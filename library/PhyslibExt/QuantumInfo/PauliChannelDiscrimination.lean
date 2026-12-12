/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels
public import Physlib.Relativity.PauliMatrices.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# One-shot discrimination of two qubit Pauli channels

## i. Overview

Two known distributions on $I,X,Y,Z$ specify two channels. The unknown channel is used once,
with equal priors. A Bell pair lets the test distinguish the four possible Pauli errors. With
no reference, a Pauli-axis eigenstate is optimal, but distinguishability can be strictly lower.

## ii. Key results

* `PauliDiscrimination.assisted_maximum` gives the maximum over all joint density inputs on
  the qubit and a finite reference and exhibits attainment on the two-qubit Bell state.
* `PauliDiscrimination.unassisted_maximum` gives the maximum over all qubit density inputs
  and all binary POVMs, and exhibits an attaining pure Pauli eigenstate.

## iii. Table of contents

* A. Random Pauli conjugations and the binary test
* B. Reference-assisted discrimination
* C. Ancilla-free upper bound and optimizing axes
* D. The three pairings without a reference

## iv. References

M. F. Sacchi, *Optimal discrimination of quantum operations*, Physical Review A 71 (2005),
no. 6, 062340, [DOI](https://doi.org/10.1103/PhysRevA.71.062340), read in arXiv:quant-ph/0505183v1,
(17)–(21) and (25)–(27), p. 3, and (28)–(29), p. 4. Sacchi gives minimum errors for general
priors. Here the quantities optimized are success probabilities for two equal priors.
-/

@[expose] public section

noncomputable section

open Matrix Complex HermitianMat PauliMatrix Real
open scoped Matrix ComplexOrder Kronecker RealInnerProductSpace

namespace PauliDiscrimination

/-! ## A. Random Pauli conjugations and the binary test -/

private abbrev Q := Fin 2
private abbrev W := ProbDistribution (Fin 4)
private abbrev H (d : Type*) := HermitianMat d ℂ
private abbrev M (d : Type*) := Matrix d d ℂ
private def pauli (i : Fin 4) : M Q := ![1, σ1, σ2, σ3] i

private lemma pauli_sa (i : Fin 4) : (pauli i)ᴴ = pauli i := by
  fin_cases i <;> simp [pauli, pauliMatrix_selfAdjoint]

private lemma pauli_invol (i : Fin 4) : pauli i * pauli i = 1 := by
  fin_cases i <;> simp [pauli, pauliMatrix_mul_self]

private def unitary (i : Fin 4) : Matrix.unitaryGroup Q ℂ :=
  ⟨pauli i, by constructor <;> simp [Matrix.star_eq_conjTranspose, pauli_sa, pauli_invol]⟩

private def branch (i : Fin 4) : CPTPMap Q Q := CPTPMap.ofUnitary (unitary i)
private def mixture (w : W) : MatrixMap Q Q ℂ := ∑ i, ((w i : ℝ) : ℂ) • (branch i).map

/-- **Qubit Pauli channel.** For a probability distribution on four labels in the order
$I,X,Y,Z$, apply the corresponding Pauli conjugation with the specified probability. Zero
weights are allowed.

Source: M. F. Sacchi, *Optimal discrimination of quantum operations*, Physical Review A 71
(2005), no. 6, 062340, [DOI](https://doi.org/10.1103/PhysRevA.71.062340), read in
[arXiv:quant-ph/0505183v1, (21), p. 3](https://arxiv.org/pdf/quant-ph/0505183v1#page=3). -/
def channel (w : ProbDistribution (Fin 4)) : CPTPMap (Fin 2) (Fin 2) where
  toLinearMap := ∑ i : Fin 4, ((w i : ℝ) : ℂ) • MatrixMap.conj (![1, σ1, σ2, σ3] i)
  cp := by
    change (mixture w).IsCompletelyPositive
    apply MatrixMap.IsCompletelyPositive.finset_sum
    intro i; exact (branch i).cp.smul (by exact_mod_cast Prob.zero_le_coe)
  TP := by
    intro A; change (mixture w A).trace = A.trace
    simp only [mixture, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, fun i ↦ (branch i).TP A]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, w.normalized]; simp

private def diff (p q : W) (i : Fin 4) : ℝ := (p i : ℝ) - q i

private lemma zero_sum (p q : W) : ∑ i, diff p q i = 0 := by
  simp [diff, Finset.sum_sub_distrib, ProbDistribution.normalized]

private def payoff {d : Type*} [Fintype d] [DecidableEq d] (ρ τ : MState d) (E : POVM Bool d) : ℝ :=
  ((E.measure ρ true : ℝ) + (E.measure τ false : ℝ)) / 2

private lemma score {d : Type*} [Fintype d] [DecidableEq d] (ρ τ : MState d) (E : POVM Bool d) :
    payoff ρ τ E = (1 + inner ℝ (E.mats true) (ρ.M - τ.M)) / 2 := by
  have hs := E.normalized; rw [Fintype.sum_bool] at hs
  have hh := congrArg (fun A : H d ↦ inner ℝ A τ.M) hs
  simp only [HermitianMat.inner_add_left, HermitianMat.one_inner, τ.tr] at hh
  change (inner ℝ (E.mats true) ρ.M + inner ℝ (E.mats false) τ.M)/2 = _
  rw [inner_sub_right]; linarith

private lemma cast_smul (c : ℝ) {d : Type*} (A : M d) : (c : ℂ) • A = c • A := by
  ext; simp [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

private lemma mix (w : W) (ρ : MState Q) : (channel w ρ).M = ∑ i, (w i : ℝ) • (branch i ρ).M := by
  apply Subtype.ext; change mixture w ρ.m = (∑ i, (w i : ℝ) • (branch i ρ).M).mat
  simp only [mixture, LinearMap.sum_apply, LinearMap.smul_apply, HermitianMat.mat_finset_sum,
    HermitianMat.mat_smul, cast_smul]; rfl

/-! ## B. Reference-assisted discrimination -/

variable {k : Type*} [Fintype k] [DecidableEq k]

private def extended (F : CPTPMap Q Q) (ρ : MState (Q × k)) := (F.prod (CPTPMap.id (dIn := k))) ρ

private lemma ext_mix (w : W) (ρ : MState (Q × k)) :
    (extended (channel w) ρ).M = ∑ i, (w i : ℝ) • (extended (branch i) ρ).M := by
  apply Subtype.ext
  change ((mixture w).kron (LinearMap.id : MatrixMap k k ℂ)) ρ.m =
    (∑ i, (w i : ℝ) • (extended (branch i) ρ).M).mat
  simp only [mixture, Fin.sum_univ_four, MatrixMap.add_kron, MatrixMap.smul_kron,
    LinearMap.add_apply, LinearMap.smul_apply, mat_add, mat_smul, cast_smul]; rfl

/-- **One-use success probability with a reference for Pauli channel discrimination.** Apply
the unknown Pauli channel to the qubit, leave the reference untouched, and measure both outputs
jointly. Outcome one guesses the first channel and outcome zero the second. Average the two
probabilities of guessing correctly with equal priors.

Source: M. F. Sacchi, *Optimal discrimination of quantum operations*, Physical Review A 71
(2005), no. 6, 062340, [DOI](https://doi.org/10.1103/PhysRevA.71.062340), read in
[arXiv:quant-ph/0505183v1, (1)–(6), pp. 1–2](https://arxiv.org/pdf/quant-ph/0505183v1#page=1),
for the minimum-error formulation with and without entanglement, specialized to equal priors. -/
def assistedSuccess (p q : ProbDistribution (Fin 4)) (ρ : MState (Fin 2 × k))
    (E : POVM Bool (Fin 2 × k)) : ℝ :=
  ((E.measure (((channel p).prod (CPTPMap.id (dIn := k))) ρ) true : ℝ) +
    (E.measure (((channel q).prod (CPTPMap.id (dIn := k))) ρ) false : ℝ)) / 2

set_option maxRecDepth 4096 in
private lemma ext_score (p q : W) (ρ : MState (Q × k)) (E : POVM Bool (Q × k)) :
    assistedSuccess p q ρ E =
      (1 + ∑ i, diff p q i * (E.measure (extended (branch i) ρ) true : ℝ)) / 2 := by
  change payoff (extended (channel p) ρ) (extended (channel q) ρ) E = _
  rw [score, ext_mix, ext_mix, inner_sub_right]
  simp only [inner_sum, real_inner_smul_right, ← Finset.sum_sub_distrib]
  congr 2; apply Finset.sum_congr rfl; intro i _; rw [diff, sub_mul]; rfl

private lemma pos_sum (p q : W) : ∑ i, max (diff p q i) 0 = (∑ i, |diff p q i|)/2 := by
  have he (i : Fin 4) : max (diff p q i) 0 = (|diff p q i| + diff p q i)/2 := by
    cases le_total 0 (diff p q i) <;> simp_all [abs_of_nonneg, abs_of_nonpos]
  simp_rw [he]; rw [← Finset.sum_div, Finset.sum_add_distrib, zero_sum, add_zero]

private lemma ext_upper (p q : W) (ρ : MState (Q × k)) (E : POVM Bool (Q × k)) :
    assistedSuccess p q ρ E ≤ 1/2 + (∑ i, |diff p q i|)/4 := by
  rw [ext_score]
  have h (i : Fin 4) : diff p q i * (E.measure (extended (branch i) ρ) true : ℝ) ≤
      max (diff p q i) 0 := by
    by_cases h : 0 ≤ diff p q i
    · rw [max_eq_left h]
      simpa using mul_le_mul_of_nonneg_left
        (Prob.coe_le_one (p := E.measure (extended (branch i) ρ) true)) h
    · rw [max_eq_right (le_of_not_ge h)]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) Prob.zero_le_coe
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ h i); rw [pos_sum] at hh; linarith

private def bell := MState.pure (Ket.MES Q)
private def labelState (i : Fin 4) := extended (branch i) bell
private def labelVector (i : Fin 4) (a : Q × Q) : ℂ := pauli i a.1 a.2

private lemma bell_entry (a b c d : Q) : bell.m (a,b) (c,d) =
    (if a = b then 1 else 0) * (if c = d then 1 else 0) / (2 : ℂ) := by
  unfold bell; rw [MState.pure_apply]; simp [Ket.MES, Ket.apply, apply_ite]
  split_ifs <;> simp_all [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]

private lemma label_mat (i : Fin 4) :
    (labelState i).m = (1/2 : ℂ) • vecMulVec (labelVector i) (star (labelVector i)) := by
  change ((MatrixMap.conj (pauli i)).kron (LinearMap.id : MatrixMap Q Q ℂ)) bell.m = _
  have h : (LinearMap.id : MatrixMap Q Q ℂ) = MatrixMap.conj 1 := by
    ext X a b; simp [MatrixMap.conj]
  rw [h, MatrixMap.conj_kron, MatrixMap.conj_apply]
  ext ⟨a,b⟩ ⟨c,d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, bell_entry, labelVector, vecMulVec,
      Matrix.conjTranspose_apply]
      <;> ring

private lemma label_complete : ∑ i, (labelState i).M = 1 := by
  apply Subtype.ext; change (∑ i, (labelState i).M).mat = 1
  rw [mat_finset_sum]; change ∑ i, (labelState i).m = 1; simp_rw [label_mat]
  ext ⟨a,b⟩ ⟨c,d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Fin.sum_univ_four, labelVector, pauli, pauliMatrix, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, vecMulVec, Complex.ext_iff]

private lemma label_gram (i j : Fin 4) :
    inner ℝ (labelState i).M (labelState j).M = if i = j then 1 else 0 := by
  rw [HermitianMat.inner_eq_re_trace]; change ((labelState i).m * (labelState j).m).trace.re = _
  rw [label_mat, label_mat, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_vecMulVec]
  fin_cases i <;> fin_cases j <;>
    norm_num [labelVector, pauli, pauliMatrix, Fintype.sum_prod_type, Fin.sum_univ_two, dotProduct,
      Matrix.one_apply, smul_eq_mul, Complex.ext_iff]

private def guess (p q : W) (i : Fin 4) : Bool := decide (0 ≤ diff p q i)

private def bellTest (p q : W) : POVM Bool (Q × Q) where
  mats b := ∑ i, if guess p q i = b then (labelState i).M else 0
  nonneg b := Finset.sum_nonneg fun i _ ↦ by split <;> simp [MState.nonneg]
  normalized := by
    rw [Finset.sum_comm, ← label_complete]; apply Finset.sum_congr rfl; intro i _; simp

private lemma identified (p q : W) (i : Fin 4) :
    ((bellTest p q).measure (labelState i) true : ℝ) = if 0 ≤ diff p q i then 1 else 0 := by
  change inner ℝ (∑ j, if guess p q j = true then (labelState j).M else 0) (labelState i).M = _
  rw [sum_inner, Finset.sum_eq_single i]
  · by_cases h : 0 ≤ diff p q i
    · have hx : guess p q i = true := decide_eq_true h
      simp only [hx, ite_true, label_gram, h]
    · have hx : guess p q i = false := decide_eq_false h
      simp [hx, h]
  · intro j _ hji; by_cases h : guess p q j = true <;> simp [h, label_gram, hji]
  · simp

private lemma bell_best (p q : W) :
    assistedSuccess p q bell (bellTest p q) = 1/2 + (∑ i, |diff p q i|)/4 := by
  rw [ext_score]
  change (1 + ∑ i, diff p q i * ((bellTest p q).measure (labelState i) true : ℝ))/2 = _
  simp_rw [identified]
  have he (i : Fin 4) : diff p q i * (if 0 ≤ diff p q i then 1 else 0) = max (diff p q i) 0 := by
    split <;> simp_all; linarith
  simp_rw [he]; rw [pos_sum]; ring

/-- **Bell-assisted optimum for discriminating two qubit Pauli channels.** If $d_i=p_i-q_i$ in
identity, $X,Y,Z$ order, the largest one-use correct-guess probability at equal priors is
$1/2+\sum_i|d_i|/4$. The upper bound ranges over all finite reference dimensions, joint mixed
inputs and joint binary POVMs. A binary measurement on the output of a two-qubit Bell input
attains it.

Source: M. F. Sacchi, *Optimal discrimination of quantum operations*, Physical Review A 71
(2005), no. 6, 062340, [DOI](https://doi.org/10.1103/PhysRevA.71.062340), read in
[arXiv:quant-ph/0505183v1, (17)–(19), (25), p. 3](https://arxiv.org/pdf/quant-ph/0505183v1#page=3).
Sacchi gives the minimum error with prior-weighted differences and a maximally entangled input.
The displayed success formula is the equal-prior specialization. -/
theorem assisted_maximum (p q : ProbDistribution (Fin 4)) :
    let S := 1/2 + (∑ i, |(p i : ℝ) - q i|)/4
    IsGreatest {s : ℝ | ∃ n : ℕ, ∃ ρ : MState (Fin 2 × Fin n), ∃ E : POVM Bool (Fin 2 × Fin n),
      assistedSuccess p q ρ E = s} S ∧
    ∃ E : POVM Bool (Fin 2 × Fin 2), assistedSuccess p q (MState.pure (Ket.MES (Fin 2))) E = S :=
  ⟨⟨⟨2, bell, bellTest p q, bell_best p q⟩, by rintro _ ⟨n, ρ, E, rfl⟩; exact ext_upper ..⟩,
    bellTest p q, bell_best p q⟩

/-! ## C. Ancilla-free upper bound and optimizing axes -/

private def axis (j : Fin 3) : H Q := ⟨pauliMatrix (.inr j), pauliMatrix_selfAdjoint _⟩
private def component (A : H Q) (j : Fin 3) := inner ℝ (axis j) A

private lemma parseval (A : H Q) : A.trace^2 + ∑ j, (component A j)^2 = 2 * inner ℝ A A := by
  have hconj : A 1 0 = star (A 0 1) := (A.H.apply 1 0).symm
  rw [HermitianMat.trace_eq_re_trace, HermitianMat.inner_eq_re_trace, Fin.sum_univ_three]
  simp only [component, HermitianMat.inner_eq_re_trace]
  change A.mat.trace.re^2 + (((σ1 * A.mat).trace.re)^2 + ((σ2 * A.mat).trace.re)^2 +
    ((σ3 * A.mat).trace.re)^2) = _
  simp [pauliMatrix, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    Complex.mul_re, hconj]; ring

private def sign (i : Fin 4) (j : Fin 3) : ℝ := if i = 0 ∨ i = j.succ then 1 else -1

private lemma signs (i : Fin 4) (j : Fin 3) :
    pauli i * (axis j).mat * pauli i = (sign i j : ℂ) • (axis j).mat := by
  change pauli i * pauliMatrix (.inr j) * pauli i = _ • pauliMatrix (.inr j)
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [pauli, sign, pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Complex.ext_iff]

private lemma rotated (i : Fin 4) (j : Fin 3) (ρ : MState Q) :
    component (branch i ρ).M j = sign i j * component ρ.M j := by
  simp only [component, HermitianMat.inner_eq_re_trace]
  change ((axis j).mat * (pauli i * ρ.m * (pauli i)ᴴ)).trace.re = _
  rw [pauli_sa, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ (pauli i)]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, signs, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul]; rfl

private def scale (p q : W) (j : Fin 3) := ∑ i, diff p q i * sign i j
private def gap (p q : W) (ρ : MState Q) := (channel p ρ).M - (channel q ρ).M

private lemma gap_trace (p q : W) (ρ : MState Q) : (gap p q ρ).trace = 0 := by
  simp [gap, HermitianMat.trace_sub]

private lemma gap_component (p q : W) (ρ : MState Q) (j : Fin 3) :
    component (gap p q ρ) j = scale p q j * component ρ.M j := by
  unfold component gap; rw [inner_sub_right, mix, mix]
  simp only [inner_sum, real_inner_smul_right, ← Finset.sum_sub_distrib]
  unfold scale; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
  change _ * component (branch i ρ).M j - _ * component (branch i ρ).M j = _
  rw [rotated, diff]; unfold component; ring

private def largest (p q : W) := max |scale p q 0| (max |scale p q 1| |scale p q 2|)

private lemma le_largest (p q : W) (j : Fin 3) : |scale p q j| ≤ largest p q := by
  fin_cases j
  · exact le_max_left ..
  · exact (le_max_left ..).trans (le_max_right ..)
  · exact (le_max_right ..).trans (le_max_right ..)

private lemma max_index (p q : W) : ∃ j, largest p q = |scale p q j| := by
  unfold largest; rcases max_choice |scale p q 0| _ with h|h
  · exact ⟨0, h⟩
  · rw [h]; rcases max_choice |scale p q 1| |scale p q 2| with h|h
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

private lemma gap_norm (p q : W) (ρ : MState Q) :
    2 * inner ℝ (gap p q ρ) (gap p q ρ) ≤ (largest p q)^2 := by
  rw [← parseval, gap_trace]
  norm_num only [_root_.zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_add]
  have hpur := HermitianMat.inner_le_mul_trace ρ.nonneg ρ.nonneg
  have he := parseval ρ.M; rw [ρ.tr] at he hpur
  have hball : ∑ j, (component ρ.M j)^2 ≤ 1 := by linarith
  calc
    _ ≤ ∑ j, (largest p q)^2 * (component ρ.M j)^2 := Finset.sum_le_sum fun i _ ↦ by
      rw [gap_component, mul_pow]; apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (le_largest p q i) 2
    _ ≤ _ := by
      rw [← Finset.mul_sum]; simpa only [mul_one] using mul_le_mul_of_nonneg_left hball
        (sq_nonneg (largest p q))

private def observable (E : POVM Bool Q) := E.mats true - E.mats false

private lemma observable_bound (E : POVM Bool Q) : inner ℝ (observable E) (observable E) ≤ 2 := by
  have h := congrArg (fun X : H Q ↦ inner ℝ X X) E.normalized
  rw [Fintype.sum_bool] at h
  simp only [inner_add_left, inner_add_right] at h
  have hu : inner ℝ (1 : H Q) (1 : H Q) = 2 := by rw [HermitianMat.inner_one]; norm_num
  rw [hu] at h; simp only [observable, inner_sub_left, inner_sub_right]
  linarith [HermitianMat.inner_ge_zero (E.nonneg true) (E.nonneg false),
    HermitianMat.inner_ge_zero (E.nonneg false) (E.nonneg true)]

private lemma bare_score (p q : W) (ρ : MState Q) (E : POVM Bool Q) :
    payoff (channel p ρ) (channel q ρ) E = 1/2 + inner ℝ (observable E) (gap p q ρ)/4 := by
  rw [score]; have h := congrArg (fun X : H Q ↦ inner ℝ X (gap p q ρ)) E.normalized
  rw [Fintype.sum_bool] at h; simp only [inner_add_left, HermitianMat.one_inner, gap_trace] at h
  change (1 + inner ℝ (E.mats true) (gap p q ρ))/2 = _; rw [observable, inner_sub_left]; linarith

private lemma bare_upper (p q : W) (ρ : MState Q) (E : POVM Bool Q) :
    payoff (channel p ρ) (channel q ρ) E ≤ 1/2 + largest p q/4 := by
  rw [bare_score]; have hd := observable_bound E; have hz := gap_norm p q ρ
  rw [real_inner_self_eq_norm_sq] at hd hz
  have hs : 0 ≤ largest p q := (abs_nonneg _).trans (le_largest p q 0)
  have hsq : (‖observable E‖ * ‖gap p q ρ‖)^2 ≤ (largest p q)^2 := by
    rw [mul_pow]; exact (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans hz
  have hprod : ‖observable E‖ * ‖gap p q ρ‖ ≤ largest p q := by
    nlinarith only [hsq, hs, sq_nonneg (‖observable E‖ * ‖gap p q ρ‖ - largest p q),
      mul_nonneg (norm_nonneg (observable E)) (norm_nonneg (gap p q ρ))]
  linarith [real_inner_le_norm (observable E) (gap p q ρ)]

private def axisKet (j : Fin 3) : Ket Q :=
  let u : ℂ := (1+I)/2
  ⟨(![![u,u], ![u,I*u], ![1,0]] j : Q → ℂ), by
    fin_cases j <;> norm_num [u, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]⟩

private def plus (j : Fin 3) := MState.pure (axisKet j)

private lemma eigen (j : Fin 3) : (axis j).mat *ᵥ (axisKet j : Q → ℂ) = axisKet j := by
  change pauliMatrix (.inr j) *ᵥ _ = _
  funext a; fin_cases j <;> fin_cases a <;>
    norm_num [axisKet, Ket.apply, pauliMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.ext_iff]

private lemma two_proj (j : Fin 3) : (2 : ℝ) • (plus j).M - 1 = axis j := by
  apply Subtype.ext; change (2 : ℝ) • (plus j).m - (1 : M Q) = pauliMatrix (.inr j)
  ext a b; fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [plus, axisKet, Ket.apply, MState.pure_apply, pauliMatrix, Matrix.smul_apply,
      Complex.real_smul, Matrix.one_apply, map_ofNat, Complex.ext_iff]

private lemma plus_component (j : Fin 3) : component (plus j).M j = 1 := by
  rw [component, ← two_proj, inner_sub_left, real_inner_smul_left, HermitianMat.one_inner,
    (plus j).tr]
  have h : inner ℝ (plus j).M (plus j).M = 1 := by
    rw [HermitianMat.inner_eq_re_trace]; change ((plus j).m * (plus j).m).trace.re = 1
    rw [show (plus j).m * (plus j).m = (plus j).m from MState.pure_mul_self _, (plus j).tr']; rfl
  rw [h]; norm_num

private def axisTest (j : Fin 3) (s : Bool) : POVM Bool Q where
  mats b := if b = s then (plus j).M else 1 - (plus j).M
  nonneg b := by
    split
    · exact (plus j).nonneg
    · exact sub_nonneg.mpr (plus j).le_one
  normalized := by cases s <;> simp

private lemma axis_best (p q : W) (j : Fin 3) :
    payoff (channel p (plus j)) (channel q (plus j)) (axisTest j (decide (0 ≤ scale p q j))) =
      1/2 + |scale p q j|/4 := by
  rw [bare_score]; have h := gap_component p q (plus j) j; rw [plus_component, mul_one] at h
  change inner ℝ (axis j) _ = _ at h
  by_cases hs : 0 ≤ scale p q j
  · rw [abs_of_nonneg hs, decide_eq_true hs]; have he : observable (axisTest j true) = axis j := by
      rw [← two_proj]; change (plus j).M - (1-(plus j).M) = _; module
    rw [he, h]
  · rw [abs_of_neg (lt_of_not_ge hs), decide_eq_false hs]
    have he : observable (axisTest j false) = -axis j := by
      rw [← two_proj]; change (1-(plus j).M) - (plus j).M = _; module
    rw [he, inner_neg_left, h]

/-! ## D. The three pairings without a reference -/

/-- **Largest paired difference of two Pauli weight distributions.** Write $d_i=p_i-q_i$ in
identity, $X,Y,Z$ order. For each partition into two pairs, take the sum of the absolute values
of its two pair sums. This quantity is the largest of those three numbers.

Source: M. F. Sacchi, *Optimal discrimination of quantum operations*, Physical Review A 71
(2005), no. 6, 062340, [DOI](https://doi.org/10.1103/PhysRevA.71.062340), read in
[arXiv:quant-ph/0505183v1, (28), p. 4](https://arxiv.org/pdf/quant-ph/0505183v1#page=4).
Sacchi's $r_i$ is the prior-weighted difference; at equal priors it is $d_i/2$. -/
def pairingValue (p q : ProbDistribution (Fin 4)) : ℝ :=
  let d (i : Fin 4) := (p i : ℝ) - q i
  max (|d 0 + d 1| + |d 2 + d 3|)
    (max (|d 0 + d 2| + |d 1 + d 3|) (|d 0 + d 3| + |d 1 + d 2|))

private lemma pair_abs {a b c d : ℝ} (h : a + b + c + d = 0) :
    |a + b - c - d| = |a + b| + |c + d| := by
  have hh : c+d = -(a+b) := by linarith
  rw [show a+b-c-d = 2*(a+b) by linarith, hh, abs_neg, abs_mul]; norm_num; ring

private lemma pairing_eq (p q : W) : largest p q = pairingValue p q := by
  let d := diff p q
  have hh : d 0 + d 1 + d 2 + d 3 = 0 := by simpa [Fin.sum_univ_four, d] using zero_sum p q
  change largest p q = max (|d 0+d 1|+|d 2+d 3|)
    (max (|d 0+d 2|+|d 1+d 3|) (|d 0+d 3|+|d 1+d 2|))
  have he : largest p q = max |d 0+d 1-d 2-d 3|
      (max |d 0-d 1+d 2-d 3| |d 0-d 1-d 2+d 3|) := by
    simp [largest, scale, Fin.sum_univ_four, sign, d, sub_eq_add_neg]
  rw [he]
  rw [pair_abs hh]
  congr 1; congr 1
  · rw [show d 0-d 1+d 2-d 3 = d 0+d 2-d 1-d 3 by ring, pair_abs (by linarith only [hh])]
  · rw [show d 0-d 1-d 2+d 3 = d 0+d 3-d 1-d 2 by ring, pair_abs (by linarith only [hh])]

/-- **Ancilla-free optimum for discriminating two qubit Pauli channels.** With equal priors,
the largest success probability on one use is $1/2+M/4$. Let $d_i=p_i-q_i$ be the differences of
the channel weights in $I,X,Y,Z$ order. For each pairing $ij\mid k\ell$, form
$|d_i+d_j|+|d_k+d_\ell|$, and let $M$ be the largest of these three values. The maximum is over
all mixed qubit inputs and unrestricted binary POVMs. A pure eigenstate of one of $X,Y,Z$, with a
system-only binary measurement, attains it. This includes tied pairings and identical channels.

Source: M. F. Sacchi, *Optimal discrimination of quantum operations*, Physical Review A 71
(2005), no. 6, 062340, [DOI](https://doi.org/10.1103/PhysRevA.71.062340), read in
[arXiv:quant-ph/0505183v1, (26)–(28), pp. 3–4](https://arxiv.org/pdf/quant-ph/0505183v1#page=3).
Sacchi gives the minimum error and identifies the three optimizing choices with Pauli
eigenstates. The stated success maximum specializes that result to equal priors. -/
theorem unassisted_maximum (p q : ProbDistribution (Fin 4)) :
    let S := 1/2 + pairingValue p q/4
    let score (ρ : MState (Fin 2)) (E : POVM Bool (Fin 2)) :=
      ((E.measure (channel p ρ) true : ℝ) + (E.measure (channel q ρ) false : ℝ))/2
    IsGreatest {s : ℝ | ∃ ρ : MState (Fin 2), ∃ E : POVM Bool (Fin 2), score ρ E = s} S ∧
    ∃ j : Fin 3, ∃ ψ : Ket (Fin 2), ∃ E : POVM Bool (Fin 2),
      pauliMatrix (.inr j) *ᵥ (ψ : Fin 2 → ℂ) = ψ ∧ score (MState.pure ψ) E = S := by
  obtain ⟨j, hj⟩ := max_index p q
  have hm := pairing_eq p q
  have h := axis_best p q j; rw [← hj, hm] at h
  refine ⟨⟨⟨plus j, _, h⟩, ?_⟩, j, axisKet j, _, eigen j, h⟩
  rintro _ ⟨ρ, E, rfl⟩; rw [← hm]; exact bare_upper p q ρ E

end PauliDiscrimination
