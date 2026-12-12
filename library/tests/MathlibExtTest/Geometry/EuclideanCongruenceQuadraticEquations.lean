/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.EuclideanCongruenceQuadraticEquations
import Mathlib.Tactic.FinCases

/-!
# Tests for congruence of quadratic equations

Concrete centred nonzero, centred zero, and uncentred equations with translations and negative
multipliers. The matrices are nonzero, and the uncentred examples have a nonzero kernel component.
-/

open scoped RealInnerProductSpace
open MathlibExt.Geometry.EuclideanCongruenceQuadraticEquationsWanted
open MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence

namespace MathlibExtTest.Geometry.EuclideanCongruenceQuadraticEquations

private def vec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

private lemma diagonal_polynomial (p q b₁ b₂ c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    quadraticPolynomial !![p, 0; 0, q] (vec b₁ b₂) c x =
      p * x 0 ^ 2 + q * x 1 ^ 2 + 2 * (b₁ * x 0 + b₂ * x 1) + c := by
  have hx : WithLp.ofLp x = ![x 0, x 1] := by
    ext i
    fin_cases i <;> rfl
  rw [quadraticPolynomial, hx, quadForm_two_by_two]
  simp [vec, EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead, Matrix.vecTail]
  ring

private lemma translated_congruence (c : ℝ) :
    EquationsCongruent (quadraticPolynomial !![2, 0; 0, 3] (vec 0 0) c)
      (quadraticPolynomial !![-4, 0; 0, -6] (vec (-4) 0) (-2 * c - 4)) := by
  refine ⟨-2, by norm_num, LinearIsometryEquiv.refl ℝ _, vec 1 0, fun x => ?_⟩
  rw [diagonal_polynomial, diagonal_polynomial]
  simp [vec]
  ring

private theorem centred_nonzero_congruence :
    EquationsCongruent (quadraticPolynomial !![2, 0; 0, 3] (vec 0 0) 5)
      (quadraticPolynomial !![-4, 0; 0, -6] (vec (-4) 0) (-14)) := by
  convert translated_congruence 5 using 1; norm_num

private theorem centred_zero_congruence :
    EquationsCongruent (quadraticPolynomial !![2, 0; 0, 3] (vec 0 0) 0)
      (quadraticPolynomial !![-4, 0; 0, -6] (vec (-4) 0) (-4)) := by
  simpa using translated_congruence 0

private theorem uncentred_negative_congruence :
    EquationsCongruent (quadraticPolynomial !![2, 0; 0, 0] (vec 0 1) 7)
      (quadraticPolynomial !![-4, 0; 0, 0] (vec 0 (-2)) (-14)) := by
  refine ⟨-2, by norm_num, LinearIsometryEquiv.refl ℝ _, 0, fun x => ?_⟩
  change quadraticPolynomial !![-4, 0; 0, 0] (vec 0 (-2)) (-14) x =
    -2 * quadraticPolynomial !![2, 0; 0, 0] (vec 0 1) 7 (x + 0)
  rw [add_zero]
  rw [diagonal_polynomial, diagonal_polynomial]
  ring

private theorem centre_values : IsCentre !![2, 0; 0, 3] (vec 0 0) 0 ∧
    quadraticPolynomial !![2, 0; 0, 3] (vec 0 0) 5 0 = 5 ∧
    quadraticPolynomial !![2, 0; 0, 3] (vec 0 0) 0 0 = 0 := by
  simp [IsCentre, vec, quadraticPolynomial, quadForm]

private theorem uncentred_has_no_centre : ¬ ∃ a, IsCentre !![2, 0; 0, 0] (vec 0 1) a := by
  rintro ⟨a, ha⟩
  have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) ha
  norm_num [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    Fin.sum_univ_two, vec] at h

private theorem uncentred_kernelComponent (y : ℝ) :
    kernelComponent !![2, 0; 0, 0] (vec 0 y) = vec 0 y := by
  apply Submodule.starProjection_eq_self_iff.mpr
  apply WithLp.ofLp_injective
  ext i
  fin_cases i <;> norm_num [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, Fin.sum_univ_two, vec]

private theorem centred_families_distinct :
    ¬ EquationsCongruent (quadraticPolynomial !![2, 0; 0, 3] (vec 0 0) 0)
      (quadraticPolynomial !![2, 0; 0, 3] (vec 0 0) 5) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 3]
  have hA : A.IsSymm := by
    change Matrix.transpose A = A
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hA0 : A ≠ 0 := by
    intro h
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    norm_num [A] at hh
  have hc : IsCentre A (vec 0 0) 0 := by simp [IsCentre, vec]
  have ht := euclidean_congruence_quadratic_equations 2 (by norm_num) A A hA hA hA0 hA0
    (vec 0 0) (vec 0 0) 0 5
  intro h
  obtain hcases := ht.2.2.2.2.mp h
  rcases hcases with ⟨a, a', ha, ha', hf, hg, hσ⟩ |
    ⟨a, a', ha, ha', hf, hg, hr⟩ | ⟨hu, hv, hsign⟩
  · apply hf
    have hh := ht.2.2.1 a 0 ha hc
    simpa [A, quadraticPolynomial, quadForm] using hh
  · have hh := ht.2.2.2.1 a' 0 ha' hc
    have hh' : quadraticPolynomial A (vec 0 0) 5 a' = 5 := by
      simpa [A, quadraticPolynomial, quadForm] using hh
    exact (by norm_num : (5 : ℝ) ≠ 0) (hh'.symm.trans hg)
  · exact hu (ht.1.mp ⟨0, hc⟩)

private theorem uncentred_magnitude_fixed :
    ¬ EquationsCongruent (quadraticPolynomial !![2, 0; 0, 0] (vec 0 1) 0)
      (quadraticPolynomial !![2, 0; 0, 0] (vec 0 2) 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 0]
  have hA : A.IsSymm := by
    change Matrix.transpose A = A
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hA0 : A ≠ 0 := by
    intro h
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    norm_num [A] at hh
  have hu : kernelComponent A (vec 0 1) = vec 0 1 := uncentred_kernelComponent 1
  have hv : kernelComponent A (vec 0 2) = vec 0 2 := uncentred_kernelComponent 2
  have hunorm : ‖kernelComponent A (vec 0 1)‖ = 1 := by
    rw [hu]
    norm_num [EuclideanSpace.norm_eq, vec, Fin.sum_univ_two]
  have hvnorm : ‖kernelComponent A (vec 0 2)‖ = 2 := by
    rw [hv]
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp
    norm_num [EuclideanSpace.norm_sq_eq, vec, Fin.sum_univ_two]
  have hu0 : kernelComponent A (vec 0 1) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hunorm
    norm_num at hunorm
  have ht := euclidean_congruence_quadratic_equations 2 (by norm_num) A A hA hA hA0 hA0
    (vec 0 1) (vec 0 2) 0 0
  intro h
  rcases ht.2.2.2.2.mp h with ⟨a, a', ha, ha', hf, hg, hσ⟩ |
    ⟨a, a', ha, ha', hf, hg, hr⟩ | ⟨hu', hv', ε, hε, σ, hσ⟩
  · exact hu0 (ht.1.mp ⟨a, ha⟩)
  · exact hu0 (ht.1.mp ⟨a, ha⟩)
  · simp only [hunorm, hvnorm, div_one] at hσ
    have hsum := congrArg (fun f : Fin 2 → ℝ => ∑ i, f i) (funext hσ)
    simp only [← Finset.mul_sum, ← Finset.sum_div, Equiv.sum_comp] at hsum
    have htrace : ∑ i, (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i = 2 := by
      have hh := (Matrix.isHermitian_iff_isSymm.mpr hA).trace_eq_sum_eigenvalues
      simpa [A, Matrix.trace, Fin.sum_univ_two] using hh.symm
    rw [htrace] at hsum
    rcases hε with rfl | rfl <;> norm_num at hsum

end MathlibExtTest.Geometry.EuclideanCongruenceQuadraticEquations
