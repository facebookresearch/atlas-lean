/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.RayleighQuotientSpectralGap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the Rayleigh quotient error bound with the spectral gap

Two diagonal examples meet every hypothesis of
`Matrix.IsHermitian.abs_rayleighForm_sub_le_sq_norm_residual_div_gap`.

* For `diag(0, 1)` and the unit vector `e₀`, the Rayleigh quotient is the eigenvalue `0`, the gap
  is `1`, and the bound reads `0 ≤ 0`.
* For `diag(0, 2)` and the unit vector `((1 + i) / 2, (1 + i) / 2)`, the Rayleigh quotient `1` lies
  halfway between the eigenvalues `0` and `2`, so both are nearest and the nearest one sits on the
  boundary of the interval of half-width `δ = 1`. The bound then reads `1 ≤ 1`, with equality.

The Rayleigh quotients and residuals are computed independently of the bound.
-/

open scoped InnerProductSpace
open Matrix Module.End WithLp
open MathlibExt.Analysis.InnerProductSpace.CourantFischer

namespace RayleighQuotientSpectralGapTests

/-! ### An eigenvector: `diag(0, 1)` and `e₀` -/

private noncomputable def A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 1]

private noncomputable def u : EuclideanSpace ℂ (Fin 2) := toLp 2 ![1, 0]

private lemma hA : A.IsHermitian := by
  rw [A, isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp [IsSelfAdjoint]

private lemma hu : ‖u‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  norm_num [u, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma Au : A.toEuclideanLin u = 0 := by
  ext i
  change (A *ᵥ ofLp u) i = _
  rw [A, mulVec_diagonal]
  fin_cases i <;> simp [u]

private lemma quotient : rayleighForm A.toEuclideanLin u = 0 := by
  simp [rayleighForm, Au]

private lemma eigenvalue_iff (t : ℝ) :
    HasEigenvalue A.toEuclideanLin (t : ℂ) ↔ t = 0 ∨ t = 1 := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum]
  change (t : ℂ) ∈ spectrum ℂ (A.toLpLin 2 2) ↔ _
  rw [spectrum_toLpLin, A, spectrum_diagonal, Set.mem_range]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · left
      exact Complex.ofReal_injective (by simpa using hi.symm)
    · right
      exact Complex.ofReal_injective (by simpa using hi.symm)
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- For `diag(0, 1)` and `e₀`, the hypotheses hold with `λ = 0` and `δ = 1`. -/
example : |rayleighForm A.toEuclideanLin u - 0| ≤
    ‖A.toEuclideanLin u - (rayleighForm A.toEuclideanLin u : ℂ) • u‖ ^ 2 / 1 := by
  refine hA.abs_rayleighForm_sub_le_sq_norm_residual_div_gap u hu 0 1
    ((eigenvalue_iff 0).2 (Or.inl rfl)) ?_
    ⟨⟨1, (eigenvalue_iff 1).2 (Or.inr rfl), one_ne_zero, ?_⟩, ?_⟩
  · intro μ _
    rw [quotient]
    simp
  · rw [quotient]
    simp
  · rintro d ⟨μ, hμ, hne, rfl⟩
    rcases (eigenvalue_iff μ).1 hμ with h | h
    · exact absurd h hne
    · rw [h, quotient]
      simp

/-! ### A tie: `diag(0, 2)` and a vector with equal weights -/

private noncomputable def B : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 2]

private noncomputable def v : EuclideanSpace ℂ (Fin 2) :=
  toLp 2 ![(1 + Complex.I) / 2, (1 + Complex.I) / 2]

private lemma hB : B.IsHermitian := by
  rw [B, isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp [IsSelfAdjoint]

private lemma hv : ‖v‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  norm_num [v, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.div_re, Complex.div_im]

private lemma Bv : B.toEuclideanLin v = toLp 2 ![0, 1 + Complex.I] := by
  ext i
  change (B *ᵥ ofLp v) i = _
  rw [B, mulVec_diagonal]
  fin_cases i <;> simp [v]
  ring

private lemma quotient_v : rayleighForm B.toEuclideanLin v = 1 := by
  rw [rayleighForm, Bv, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  norm_num [v, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

private lemma norm_one_add_I_sq : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  norm_num

private lemma residual_v : ‖B.toEuclideanLin v - ((1 : ℝ) : ℂ) • v‖ ^ 2 = 1 := by
  rw [Bv, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  norm_num [v, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
  rw [div_pow, norm_one_add_I_sq]
  norm_num

private lemma eigenvalue_iff_B (t : ℝ) :
    HasEigenvalue B.toEuclideanLin (t : ℂ) ↔ t = 0 ∨ t = 2 := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum]
  change (t : ℂ) ∈ spectrum ℂ (B.toLpLin 2 2) ↔ _
  rw [spectrum_toLpLin, B, spectrum_diagonal, Set.mem_range]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · left
      exact Complex.ofReal_injective (by simpa using hi.symm)
    · right
      exact Complex.ofReal_injective (by simpa using hi.symm)
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- In the tie, both eigenvalues are nearest; the hypotheses hold with `λ = 0` and `δ = 1`. -/
example : |rayleighForm B.toEuclideanLin v - 0| ≤
    ‖B.toEuclideanLin v - (rayleighForm B.toEuclideanLin v : ℂ) • v‖ ^ 2 / 1 := by
  refine hB.abs_rayleighForm_sub_le_sq_norm_residual_div_gap v hv 0 1
    ((eigenvalue_iff_B 0).2 (Or.inl rfl)) ?_
    ⟨⟨2, (eigenvalue_iff_B 2).2 (Or.inr rfl), two_ne_zero, ?_⟩, ?_⟩
  · intro μ hμ
    rw [quotient_v]
    rcases (eigenvalue_iff_B μ).1 hμ with h | h
    · rw [h]
    · rw [h]
      norm_num
  · rw [quotient_v]
    norm_num
  · rintro d ⟨μ, hμ, hne, rfl⟩
    rcases (eigenvalue_iff_B μ).1 hμ with h | h
    · exact absurd h hne
    · rw [h, quotient_v]
      norm_num

/-- In the tie the bound is attained: both sides equal `1`. -/
example : |rayleighForm B.toEuclideanLin v - 0| = 1 ∧
    ‖B.toEuclideanLin v - (rayleighForm B.toEuclideanLin v : ℂ) • v‖ ^ 2 / 1 = 1 := by
  rw [quotient_v, residual_v]
  norm_num

end RayleighQuotientSpectralGapTests
