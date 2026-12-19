/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import MathlibExt.Analysis.Matrix.HermitianPseudoInverse

/-!
# Cauchy–Schwarz for the spectral pseudoinverse

The inequality on the orthogonal complement of the kernel is adapted from the Lean formalization
of the workload factorization lower bound in Ryan McKenna, Raj Kumar Maity, Arya Mazumdar and
Gerome Miklau, *A workload-adaptive mechanism for linear queries under local differential
privacy*, Theorem 5.6, arXiv:2002.01582v2.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Matrix

private theorem quadratic_unitary_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (f v : ι → ℝ) :
    star v ⬝ᵥ ((U * diagonal f * star U) *ᵥ v) =
      ∑ i, f i * (star U *ᵥ v) i ^ 2 := by
  have hvec : star v ᵥ* U = star U *ᵥ v := by
    simpa only [star_trivial, star_eq_conjTranspose] using star_vecMul U v
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hvec, dotProduct]
  simp_rw [mulVec_diagonal, pow_two, mul_left_comm]

/-- Cauchy–Schwarz for a real positive semidefinite matrix and its spectral pseudoinverse,
on vectors orthogonal to its kernel: for real positive-semidefinite `X` and `v ⟂ ker X`,
`(vᵀv)² ≤ (vᵀXv)(vᵀX†v)`. -/
theorem PosSemidef.sq_dotProduct_self_le_mul_spectralPseudoInverse
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℝ} (hX : X.PosSemidef)
    (v : ι → ℝ) (hv : ∀ u : ι → ℝ, X *ᵥ u = 0 → star u ⬝ᵥ v = 0) :
    (star v ⬝ᵥ v) ^ 2 ≤ (star v ⬝ᵥ (X *ᵥ v)) * (star v ⬝ᵥ (spectralPseudoInverse X *ᵥ v)) := by
  classical
  let hH := hX.isHermitian
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  let d : ι → ℝ := hH.eigenvalues
  let z : ι → ℝ := star U *ᵥ v
  let T : Finset ι := Finset.univ.filter fun i => d i ≠ 0 ∧ z i ≠ 0
  have hspec : X = U * diagonal d * star U := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]
      using hH.spectral_theorem
  have hU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hz (i : ι) (hi : d i = 0) : z i = 0 := by
    have heig := hH.mulVec_eigenvectorBasis i
    change X *ᵥ (fun j => U j i) = d i • (fun j => U j i) at heig
    have hker : X *ᵥ (fun j => U j i) = 0 := by rw [heig, hi, zero_smul]
    have ho := hv (fun j => U j i) hker
    simpa only [z, star_eq_conjTranspose, conjTranspose_apply, star_trivial, mulVec, dotProduct]
      using ho
  have hzOutside (i : ι) (hi : i ∉ T) : z i = 0 := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_ne_iff] at hi
    exact hi.elim (hz i) id
  have hquad (f : ι → ℝ) :
      star v ⬝ᵥ ((U * diagonal f * star U) *ᵥ v) = ∑ i ∈ T, f i * z i ^ 2 := by
    rw [quadratic_unitary_diagonal]
    change ∑ i, f i * z i ^ 2 = _
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by simp [hzOutside i hi]).symm
  have hnorm : star v ⬝ᵥ v = ∑ i ∈ T, z i ^ 2 := by
    simpa only [diagonal_one, Matrix.mul_one, hU, one_mulVec, one_mul] using hquad (fun _ => 1)
  have hxquad : star v ⬝ᵥ (X *ᵥ v) = ∑ i ∈ T, d i * z i ^ 2 := by
    rw [hspec, hquad]
  have hpquad : star v ⬝ᵥ (spectralPseudoInverse X *ᵥ v) =
      ∑ i ∈ T, (d i)⁻¹ * z i ^ 2 := by
    simpa only [spectralPseudoInverse, hH.cfc_eq, IsHermitian.cfc, Function.comp_def,
      RCLike.ofReal_real_eq_id, id_eq, Unitary.conjStarAlgAut_apply] using hquad (fun i => (d i)⁻¹)
  have hdpos (i : ι) (hi : i ∈ T) : 0 < d i :=
    lt_of_le_of_ne (hX.eigenvalues_nonneg i) (Finset.mem_filter.mp hi).2.1.symm
  have hzpos (i : ι) (hi : i ∈ T) : 0 < z i ^ 2 :=
    sq_pos_of_ne_zero (Finset.mem_filter.mp hi).2.2
  have hden (i : ι) (hi : i ∈ T) : 0 < d i * z i ^ 2 :=
    mul_pos (hdpos i hi) (hzpos i hi)
  rw [hnorm, hxquad, hpquad]
  by_cases hT : T.Nonempty
  · have h := Finset.sq_sum_div_le_sum_sq_div T (fun i => z i ^ 2) hden
    have heq : ∑ i ∈ T, (z i ^ 2) ^ 2 / (d i * z i ^ 2) = ∑ i ∈ T, (d i)⁻¹ * z i ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      field_simp [ne_of_gt (hdpos i hi), ne_of_gt (hzpos i hi)]
    rw [heq, div_le_iff₀ (Finset.sum_pos hden hT)] at h
    simpa only [mul_comm] using h
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT]

end Matrix
