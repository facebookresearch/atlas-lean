/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Instances.Matrix
import MathlibExt.Analysis.Matrix.InverseLogDetDerivative
import MathlibExt.LinearAlgebra.Matrix.LogDetTrace
import MathlibExt.LinearAlgebra.Matrix.PosDef.DiagonalComparison
import MathlibExt.LinearAlgebra.Matrix.SylvesterCriterion

/-!
# Dempster's covariance selection by log-determinant maximization

Maximizing the determinant on the compact set of positive semidefinite completions gives a
positive definite maximizer whenever a positive definite completion exists. Symmetric variations
at missing entries force the corresponding entries of the inverse to vanish. Conversely, those
zeros give a trace identity, and equality in the log-determinant trace inequality forces any
other maximizer to coincide with the first.
-/

open Matrix Finset Set Filter

namespace CovSelection

private abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev Mask (n : ℕ) := Set (Fin n × Fin n)

private def Agrees {n : ℕ} (P : Mask n) (A C : Sq n) : Prop := ∀ i j, (i, j) ∈ P → A i j = C i j

private def Feas {n : ℕ} (P : Mask n) (C A : Sq n) : Prop := A.PosDef ∧ Agrees P A C

private def MaxLog {n : ℕ} (P : Mask n) (C A : Sq n) : Prop :=
  ∀ B, Feas P C B → Real.log B.det ≤ Real.log A.det

private def Zeros {n : ℕ} (P : Mask n) (A : Sq n) : Prop := ∀ i j, (i, j) ∉ P → A⁻¹ i j = 0

/- If all diagonal entries are prescribed and a positive definite completion exists,
then the log determinant attains its maximum among positive definite completions. -/
private theorem exists_peak {n : ℕ} (P : Mask n) (C : Sq n) (hd : ∀ i, (i, i) ∈ P)
    (hne : ∃ A, Feas P C A) : ∃ A, Feas P C A ∧ MaxLog P C A := by
  classical
  let S := {A : Sq n | A.PosSemidef ∧ Agrees P A C}
  have hclosed : IsClosed S := by
    change IsClosed ({A : Sq n | A.PosSemidef} ∩ {A : Sq n | Agrees P A C})
    refine IsClosed.inter isClosed_setOfPred_posSemidef ?_
    simp only [Agrees, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_id.matrix_elem i j) continuous_const
  -- Cauchy–Schwarz bounds each coordinate using only the prescribed diagonal.
  let r (i j : Fin n) := Real.sqrt (C i i * C j j)
  let box := {A : Sq n | ∀ i j, A i j ∈ Icc (-(r i j)) (r i j)}
  have hbox : IsCompact box :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  have hcompact : IsCompact S := by
    refine hbox.of_isClosed_subset hclosed ?_
    intro A hA i j
    obtain ⟨hpsd, hagree⟩ := hA
    apply abs_le.mp
    apply Real.abs_le_sqrt
    rw [← hagree i i (hd i), ← hagree j j (hd j)]
    simpa only [single_dotProduct, one_mul, mulVec_single_one, col, transpose_apply] using
      hpsd.dotProduct_mulVec_sq_le (Pi.single i 1) (Pi.single j 1)
  -- A feasible witness puts the maximum determinant strictly above the singular boundary.
  obtain ⟨W, hW, hWC⟩ := hne
  have hWS : W ∈ S := ⟨hW.posSemidef, hWC⟩
  obtain ⟨A, hA, hmax⟩ := hcompact.exists_isMaxOn ⟨W, hWS⟩ continuous_id.matrix_det.continuousOn
  have hpos : 0 < A.det := hW.det_pos.trans_le (isMaxOn_iff.mp hmax W hWS)
  refine ⟨A, ⟨hA.1.posDef_iff_det_ne_zero.mpr hpos.ne', hA.2⟩, ?_⟩
  intro B hB
  exact Real.log_le_log hB.1.det_pos (isMaxOn_iff.mp hmax B ⟨hB.1.posSemidef, hB.2⟩)

/- Positive definiteness persists under sufficiently small real perturbations in a Hermitian
direction. -/
private theorem eventually_PD {n : ℕ} (A H : Sq n) (hA : A.PosDef) (hH : H.IsHermitian) :
    ∀ᶠ t : ℝ in nhds 0, (A + t • H).PosDef := by
  have hpath : Continuous (fun t : ℝ => A + t • H) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hminors : ∀ᶠ t : ℝ in nhds 0, ∀ k : Fin (n + 1),
      0 < ((A + t • H).leadingPrincipalSubmatrix k (Nat.le_of_lt_succ k.isLt)).det := by
    apply Filter.eventually_all.mpr
    intro k
    have hk : (k : ℕ) ≤ n := Nat.le_of_lt_succ k.isLt
    have hc : Continuous (fun t : ℝ => ((A + t • H).leadingPrincipalSubmatrix k hk).det) :=
      (hpath.matrix_submatrix (Fin.castLE hk) (Fin.castLE hk)).matrix_det
    apply hc.continuousAt.eventually (lt_mem_nhds ?_)
    simpa only [zero_smul, add_zero] using
      (Matrix.posDef_iff_leadingPrincipalMinors_pos n A hA.isHermitian).mp hA k hk
  filter_upwards [hminors] with t ht
  have hherm := hA.isHermitian.add (hH.smul (show IsSelfAdjoint t from rfl))
  apply (Matrix.posDef_iff_leadingPrincipalMinors_pos n _ hherm).mpr
  exact fun k hk => ht ⟨k, Nat.lt_succ_of_le hk⟩

open scoped Matrix.Norms.Operator in
/- At a feasible log-determinant maximum, the inverse vanishes at every unspecified entry. -/
private theorem zeros_of_max {n : ℕ} (P : Mask n) (C A : Sq n)
    (hsym : ∀ i j, (i, j) ∈ P → (j, i) ∈ P) (hA : Feas P C A) (hm : MaxLog P C A)
    (pert : ∀ H : Sq n, H.IsHermitian → ∀ᶠ t : ℝ in nhds 0, (A + t • H).PosDef) :
    Zeros P A := by
  intro i j hij
  let H : Sq n := single i j 1 + single j i 1
  have hH : H.IsHermitian := by
    simp [H, IsHermitian, add_comm]
  have hagrees (t : ℝ) : Agrees P (A + t • H) C := by
    intro k l hkl
    have h₁ : ¬(i = k ∧ j = l) := by
      rintro ⟨rfl, rfl⟩
      exact hij hkl
    have h₂ : ¬(j = k ∧ i = l) := by
      rintro ⟨rfl, rfl⟩
      exact hij (hsym _ _ hkl)
    simpa [H, single_apply, h₁, h₂] using hA.2 k l hkl
  have hmax : IsLocalMax (fun t : ℝ => Real.log (A + t • H).det) 0 := by
    filter_upwards [pert H hH] with t ht
    simpa only [zero_smul, add_zero] using hm (A + t • H) ⟨ht, hagrees t⟩
  have hcurve : HasDerivAt (fun t : ℝ => A + t • H) H 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0 : ℝ)).smul_const H).const_add A)
  have htrace : (A⁻¹ * H).trace = 0 := by
    simpa only [zero_smul, add_zero] using hmax.hasDerivAt_eq_zero
      (Matrix.hasDerivAt_logDet_curve hcurve (by simpa using hA.1.isUnit))
  have hji : A⁻¹ j i = A⁻¹ i j := hA.1.isHermitian.inv.apply i j
  simp [H, mul_add, trace_add, trace_mul_single, hji] at htrace
  linarith

private lemma trace_match {n : ℕ} (P : Mask n) (C A B : Sq n)
    (hsym : ∀ i j, (i, j) ∈ P → (j, i) ∈ P) (hA : Feas P C A) (hB : Feas P C B)
    (hz : Zeros P A) : (A⁻¹ * B).trace = (n : ℝ) := by
  have h : (A⁻¹ * B).trace = (A⁻¹ * A).trace := by
    apply Finset.sum_congr rfl
    intro i _
    change ∑ j, A⁻¹ i j * B j i = ∑ j, A⁻¹ i j * A j i
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : (i, j) ∈ P
    · rw [hB.2 j i (hsym _ _ hij), hA.2 j i (hsym _ _ hij)]
    · rw [hz i j hij]
      simp
  rw [h, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.1.isUnit),
    Matrix.trace_one, Fintype.card_fin]

private lemma strict_of_zeros {n : ℕ} (P : Mask n) (C A B : Sq n)
    (hsym : ∀ i j, (i, j) ∈ P → (j, i) ∈ P) (hA : Feas P C A) (hB : Feas P C B)
    (hz : Zeros P A) (hne : B ≠ A) : Real.log B.det < Real.log A.det := by
  have htr := trace_match P C A B hsym hA hB hz
  have hinv := hA.1.inv
  have hnA := hA.1.det_pos.ne'
  have hnB := hB.1.det_pos.ne'
  have he : Real.log (A⁻¹.det * B.det) = Real.log B.det - Real.log A.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.log_mul (inv_ne_zero hnA) hnB,
      Real.log_inv, sub_eq_neg_add]
  have hle := hinv.log_det_mul_le_trace hB.1
  rw [htr, Fintype.card_fin, sub_self, he] at hle
  apply lt_of_le_of_ne (sub_nonpos.mp hle)
  intro heq
  apply hne
  have hprod := hinv.mul_eq_one_of_log_det_eq_trace hB.1 (by
    rw [htr, Fintype.card_fin, he, heq, sub_self, sub_self])
  have h := congrArg (fun M : Sq n ↦ M * A) hprod
  simpa only [Matrix.mul_assoc, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp
    hA.1.isUnit), Matrix.mul_one, Matrix.one_mul] using h

private theorem finish {n : ℕ} (P : Mask n) (C : Sq n)
    (hsym : ∀ i j, (i, j) ∈ P → (j, i) ∈ P)
    (ex : ∃ A, Feas P C A ∧ MaxLog P C A)
    (stationary : ∀ A, Feas P C A → MaxLog P C A → Zeros P A) :
    (∃! A, Feas P C A ∧ MaxLog P C A) ∧
      ∀ A, Feas P C A → (MaxLog P C A ↔ Zeros P A) := by
  obtain ⟨A, hA, hm⟩ := ex
  refine ⟨⟨A, ⟨hA, hm⟩, ?_⟩, fun B hB ↦ ⟨stationary B hB, ?_⟩⟩
  · intro B hB
    by_contra hn
    exact (strict_of_zeros P C A B hsym hA hB.1 (stationary A hA hm) hn).not_ge (hB.2 A hA)
  · intro hz E hE
    obtain rfl | hn := eq_or_ne E B
    · exact le_rfl
    · exact (strict_of_zeros P C B E hsym hB hE hz hn).le

end CovSelection

open CovSelection in
/-- **Dempster's covariance selection.** Suppose the specified positions of a real covariance
matrix form a symmetric pattern $P$ containing the diagonal. Its positive definite completions
are the positive definite matrices agreeing with the prescribed entries on $P$. If one exists,
exactly one maximizes the log determinant. A feasible matrix is a maximizer if and only if its
inverse vanishes at every position outside $P$.

Source: A. Ferrante and M. Pavon, *Matrix Completion à la Dempster by the Principle of
Parsimony*, IEEE Trans. Inform. Theory 57 (2011), no. 6, 3925–3931
([DOI](https://doi.org/10.1109/TIT.2011.2143970)), read in
[arXiv:1006.5385v1, §I, Theorem 1.1 and Eq. (1), p. 2](https://arxiv.org/pdf/1006.5385v1#page=2).
They attribute the unique inverse-zero completion and its Gaussian entropy maximum to Dempster.
The characterization of maximizers by the zeros of the inverse and their uniqueness follow
Theorem 2.3 (with Lemma 3.2 and the Remark after Problem 2.2, p. 4) together with Theorem 1.1.
This statement assumes every diagonal entry is prescribed. -/
public theorem Matrix.dempster_covariance_selection {n : ℕ} (P : Set (Fin n × Fin n))
    (C : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ i, (i, i) ∈ P)
    (hsym : ∀ i j, (i, j) ∈ P → (j, i) ∈ P)
    (hne : ∃ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef ∧ ∀ i j, (i, j) ∈ P → A i j = C i j) :
    let S := {A : Matrix (Fin n) (Fin n) ℝ | A.PosDef ∧ ∀ i j, (i, j) ∈ P → A i j = C i j}
    let objective := fun A : Matrix (Fin n) (Fin n) ℝ ↦ Real.log A.det
    (∃! A, A ∈ S ∧ IsMaxOn objective S A) ∧
      ∀ A ∈ S, (IsMaxOn objective S A ↔ ∀ i j, (i, j) ∉ P → A⁻¹ i j = 0) := by
  dsimp only
  simp only [isMaxOn_iff]
  exact finish P C hsym (exists_peak P C hdiag hne) fun A hA hm ↦
    zeros_of_max P C A hsym hA hm (fun H hH ↦ eventually_PD A H hA.1 hH)
