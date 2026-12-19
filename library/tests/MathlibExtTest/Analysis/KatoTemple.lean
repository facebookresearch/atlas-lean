/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The diagonal-matrix, unit-norm and eigenvalue calculations below are adapted from
facebookresearch/atlas-lean, revision 9abaa1fe46a6d30ed6f1bde2af4c4ee5aaec9571,
MathlibExtTest/Analysis/Matrix/RayleighResidualGapTests.lean.
Copyright (c) Meta Platforms, Inc. and affiliates; licensed under the repository's
LICENSE (Apache License, Version 2.0). The source names no individual authors.
-/

module

import MathlibExt.Analysis.KatoTemple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Tests for the Kato–Temple inequality

`WantedExt.Analysis.KatoTempleWanted.kato_temple` is applied to diagonal matrices
with eigenvalues `-1`, `c`, and `24`. A unit vector supported on the first and
third coordinates has Rayleigh quotient `15` and squared residual norm `144`.
The examples cover both strict orders and equality of the quotient and isolated
eigenvalue, and isolation of a repeated eigenvalue value.

## Main results

* `MathlibExtTest.Analysis.KatoTemple.quotient_lt_eigenvalue`: the lower bound is attained.
* `MathlibExtTest.Analysis.KatoTemple.eigenvalue_lt_quotient`: the upper bound is attained.
* `MathlibExtTest.Analysis.KatoTemple.quotient_eq_eigenvalue`: equality with nonzero residual.
* `MathlibExtTest.Analysis.KatoTemple.repeated_eigenvalue`: an isolated repeated value.

## Test data

* `MathlibExtTest.Analysis.KatoTemple.testMatrix` and
  `MathlibExtTest.Analysis.KatoTemple.testVector` define the matrix and vector.
* `MathlibExtTest.Analysis.KatoTemple.hermitian` and
  `MathlibExtTest.Analysis.KatoTemple.unit_norm` verify their hypotheses.
* `MathlibExtTest.Analysis.KatoTemple.quotient`,
  `MathlibExtTest.Analysis.KatoTemple.residual`, and
  `MathlibExtTest.Analysis.KatoTemple.eigenvalue_iff` compute their spectral data.

## References

* Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition,
  SIAM, 2011, Section 3.2.2, Theorem 3.8 (Kato and Temple) and its proof.
  <https://www-users.cse.umn.edu/~saad/eig_book_2ndEd.pdf>
-/

open Matrix Module.End WithLp
open MathlibExt.Analysis.InnerProductSpace.CourantFischer (rayleighForm)
open WantedExt.Analysis.KatoTempleWanted (kato_temple)

namespace MathlibExtTest.Analysis.KatoTemple

private noncomputable def testMatrix (c : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal ![-1, (c : ℂ), 24]

private noncomputable def testVector : EuclideanSpace ℂ (Fin 3) :=
  toLp 2 ![3 / 5, 0, (4 / 5) * Complex.I]

private lemma hermitian (c : ℝ) : (testMatrix c).IsHermitian := by
  rw [testMatrix, isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp [IsSelfAdjoint, star_neg]

private lemma unit_norm : ‖testVector‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  norm_num [testVector, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.div_re,
    Complex.div_im, Complex.mul_re, Complex.mul_im]

private lemma quotient (c : ℝ) : rayleighForm (testMatrix c).toEuclideanLin testVector = 15 := by
  norm_num [rayleighForm, toLpLin_apply, testMatrix, testVector, mulVec_diagonal,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

private lemma residual (c : ℝ) :
    ‖(testMatrix c).toEuclideanLin testVector - (15 : ℂ) • testVector‖ ^ 2 = 144 := by
  norm_num [toLpLin_apply, testMatrix, testVector, mulVec_diagonal, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im]

private lemma eigenvalue_iff (c t : ℝ) :
    HasEigenvalue (testMatrix c).toEuclideanLin (t : ℂ) ↔ t = -1 ∨ t = c ∨ t = 24 := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum]
  change (t : ℂ) ∈ spectrum ℂ ((testMatrix c).toLpLin 2 2) ↔ _
  rw [spectrum_toLpLin, testMatrix, spectrum_diagonal, Set.mem_range]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Complex.ofReal_injective (by simpa using hi.symm))
    · exact Or.inr (Or.inl (Complex.ofReal_injective (by simpa using hi.symm)))
    · exact Or.inr (Or.inr (Complex.ofReal_injective (by simpa using hi.symm)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩

private lemma quotient_lt_eigenvalue :
    -(144 / (15 - (-1)) : ℝ) ≤ 15 - 24 ∧ (15 - 24 : ℝ) ≤ 144 / (25 - 15) := by
  have hρ : rayleighForm (testMatrix 30).toEuclideanLin testVector ∈ Set.Ioo (-1 : ℝ) 25 := by
    rw [quotient]
    norm_num [Set.mem_Ioo]
  have hlam : (24 : ℝ) ∈ Set.Ioo (-1 : ℝ) 25 := by norm_num [Set.mem_Ioo]
  have he := (eigenvalue_iff 30 24).mpr (Or.inr (Or.inr rfl))
  have huniq : ∀ μ ∈ Set.Ioo (-1 : ℝ) 25,
      HasEigenvalue (testMatrix 30).toEuclideanLin (μ : ℂ) → μ = 24 := by
    intro μ hμ heμ
    rcases (eigenvalue_iff 30 μ).mp heμ with rfl | rfl | rfl
    · norm_num at hμ
    · norm_num at hμ
    · rfl
  have h := kato_temple (hermitian 30) testVector unit_norm (-1) 25 24 hρ hlam he huniq
  simpa only [quotient, Complex.ofReal_ofNat, residual] using h

private lemma eigenvalue_lt_quotient :
    -(144 / (15 - (-2)) : ℝ) ≤ 15 - (-1) ∧ (15 - (-1) : ℝ) ≤ 144 / (24 - 15) := by
  have hρ : rayleighForm (testMatrix 30).toEuclideanLin testVector ∈ Set.Ioo (-2 : ℝ) 24 := by
    rw [quotient]
    norm_num [Set.mem_Ioo]
  have hlam : (-1 : ℝ) ∈ Set.Ioo (-2 : ℝ) 24 := by norm_num [Set.mem_Ioo]
  have he := (eigenvalue_iff 30 (-1)).mpr (Or.inl rfl)
  have huniq : ∀ μ ∈ Set.Ioo (-2 : ℝ) 24,
      HasEigenvalue (testMatrix 30).toEuclideanLin (μ : ℂ) → μ = -1 := by
    intro μ hμ heμ
    rcases (eigenvalue_iff 30 μ).mp heμ with rfl | rfl | rfl
    · rfl
    · norm_num at hμ
    · norm_num at hμ
  have h := kato_temple (hermitian 30) testVector unit_norm (-2) 24 (-1) hρ hlam he huniq
  simpa only [quotient, Complex.ofReal_ofNat, residual] using h

private lemma quotient_eq_eigenvalue :
    ‖(testMatrix 15).toEuclideanLin testVector - (15 : ℂ) • testVector‖ ^ 2 = 144 ∧
      -(144 / (15 - 14) : ℝ) ≤ 15 - 15 ∧ (15 - 15 : ℝ) ≤ 144 / (16 - 15) := by
  refine ⟨residual 15, ?_⟩
  have hρ : rayleighForm (testMatrix 15).toEuclideanLin testVector ∈ Set.Ioo (14 : ℝ) 16 := by
    rw [quotient]
    norm_num [Set.mem_Ioo]
  have hlam : (15 : ℝ) ∈ Set.Ioo (14 : ℝ) 16 := by norm_num [Set.mem_Ioo]
  have he := (eigenvalue_iff 15 15).mpr (Or.inr (Or.inl rfl))
  have huniq : ∀ μ ∈ Set.Ioo (14 : ℝ) 16,
      HasEigenvalue (testMatrix 15).toEuclideanLin (μ : ℂ) → μ = 15 := by
    intro μ hμ heμ
    rcases (eigenvalue_iff 15 μ).mp heμ with rfl | rfl | rfl
    · norm_num at hμ
    · rfl
    · norm_num at hμ
  have h := kato_temple (hermitian 15) testVector unit_norm 14 16 15 hρ hlam he huniq
  simpa only [quotient, Complex.ofReal_ofNat, residual] using h

private lemma repeated_eigenvalue :
    -(144 / (15 - (-1)) : ℝ) ≤ 15 - 24 ∧ (15 - 24 : ℝ) ≤ 144 / (25 - 15) := by
  have hρ : rayleighForm (testMatrix 24).toEuclideanLin testVector ∈ Set.Ioo (-1 : ℝ) 25 := by
    rw [quotient]
    norm_num [Set.mem_Ioo]
  have hlam : (24 : ℝ) ∈ Set.Ioo (-1 : ℝ) 25 := by norm_num [Set.mem_Ioo]
  have he := (eigenvalue_iff 24 24).mpr (Or.inr (Or.inl rfl))
  have huniq : ∀ μ ∈ Set.Ioo (-1 : ℝ) 25,
      HasEigenvalue (testMatrix 24).toEuclideanLin (μ : ℂ) → μ = 24 := by
    intro μ hμ heμ
    rcases (eigenvalue_iff 24 μ).mp heμ with rfl | rfl | rfl
    · norm_num at hμ
    · rfl
    · rfl
  have h := kato_temple (hermitian 24) testVector unit_norm (-1) 25 24 hρ hlam he huniq
  simpa only [quotient, Complex.ofReal_ofNat, residual] using h

end MathlibExtTest.Analysis.KatoTemple
