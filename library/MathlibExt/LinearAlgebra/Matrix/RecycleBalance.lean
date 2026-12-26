/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# A spectral obstruction to a nonnegative recycle balance

A strictly positive input makes each component of the feedback $Kx$ strictly smaller than the
corresponding component of any nonnegative equilibrium $x$. Comparing a complex eigenvector
with $x$ at a coordinate of maximal relative magnitude rules out eigenvalues of modulus at least
one.
-/

public section

open scoped ENNReal NNReal Matrix.Norms.Operator

namespace Matrix

/-- **No nonnegative recycle balance at spectral radius at least one.** Let $K$ be an entrywise
nonnegative real square matrix of positive order and let $f$ be strictly positive in every
coordinate. If the spectral radius of the complexification of $K$ is at least $1$, then there is
no entrywise nonnegative solution of $x=f+Kx$.

Source: S. Friedland, *The Collatz–Wielandt quotient for pairs of nonnegative operators*,
§1, equation (2), p. 558
(https://dml.cz/manakin/bitstream/handle/10338.dmlcz/148366/AplMat_65-2020-5_3.pdf),
which identifies the spectral radius with the infimum over strictly positive vectors of the largest
coordinate ratio. The recycle-balance obstruction is derived here. -/
theorem no_nonnegative_recycle_balance_of_spectralRadius_ge_one {ι : Type*} [Fintype ι]
    [Nonempty ι] {K : Matrix ι ι ℝ} (hK : ∀ i j, 0 ≤ K i j) {f : ι → ℝ} (hf : ∀ i, 0 < f i)
    (hr : 1 ≤ spectralRadius ℂ (K.map (algebraMap ℝ ℂ))) :
    ¬ ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ x = f + K *ᵥ x := by
  classical
  rintro ⟨x, hx, he⟩
  have hfeedback (i : ι) : 0 ≤ (K *ᵥ x) i := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hK i j) (hx j)
  have hstrict (i : ι) : (K *ᵥ x) i < x i := by
    simpa only [congrFun he i, Pi.add_apply] using lt_add_of_pos_left ((K *ᵥ x) i) (hf i)
  have hpos (i : ι) : 0 < x i := (hfeedback i).trans_lt (hstrict i)
  obtain ⟨z, hz, hrad⟩ := spectrum.exists_nnNorm_eq_spectralRadius (K.map (algebraMap ℝ ℂ))
  have hz1 : 1 ≤ ‖z‖ := by
    rw [← hrad, eNorm_eq_nnNorm] at hr
    exact_mod_cast hr
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨v, hev, hv⟩ := hz.exists_hasEigenvector
  have heig : K.map (algebraMap ℝ ℂ) *ᵥ v = z • v := Module.End.mem_eigenspace_iff.mp hev
  obtain ⟨i, _, hmax⟩ := Finset.univ.exists_max_image (fun j ↦ ‖v j‖ / x j) Finset.univ_nonempty
  let c := ‖v i‖ / x i
  have hbound (j : ι) : ‖v j‖ ≤ c * x j := (div_le_iff₀ (hpos j)).mp (hmax j (Finset.mem_univ _))
  have hc : 0 < c := by
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    exact (div_pos (norm_pos_iff.mpr hj) (hpos j)).trans_le (hmax j (Finset.mem_univ _))
  have hi : c * x i = ‖v i‖ := div_mul_cancel₀ _ (hpos i).ne'
  have hle : ‖z‖ * ‖v i‖ ≤ c * (K *ᵥ x) i := calc
    _ = ‖∑ j, (K i j : ℂ) * v j‖ := by
      rw [← norm_mul]; exact congrArg norm (congrFun heig i).symm
    _ ≤ ∑ j, ‖(K i j : ℂ) * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j, K i j * (c * x j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hK i j)]
      exact mul_le_mul_of_nonneg_left (hbound j) (hK i j)
    _ = c * (K *ᵥ x) i := by simp [mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  have hlt := hle.trans_lt (mul_lt_mul_of_pos_left (hstrict i) hc)
  rw [hi] at hlt
  exact hlt.not_ge (le_mul_of_one_le_left (norm_nonneg _) hz1)

end Matrix
