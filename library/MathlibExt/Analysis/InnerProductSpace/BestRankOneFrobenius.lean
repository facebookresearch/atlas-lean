/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
import MathlibExt.Quantum.RankOneMatrix

/-!
# Least-squares rank-one approximation of a complex matrix

The proof expands the squared Frobenius residual of an arbitrary outer product. A unit right
vector attaining the Euclidean operator norm gives a minimizer, without a spectral gap.
-/

@[expose] public section

namespace Matrix

open WithLp
open scoped Matrix.Norms.Frobenius

variable {m n : ℕ}

private lemma frobenius_norm_sq_entries (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      Real.rpow_nonneg (norm_nonneg (A i j)) _

private lemma outer_residual (A : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin m)) (y : EuclideanSpace ℂ (Fin n)) :
    ‖A - vecMulVec (⇑x) (star (⇑y))‖ ^ 2 = ‖A‖ ^ 2 -
      2 * RCLike.re (inner ℂ x (A.toEuclideanLin y)) + ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have hentry (i : Fin m) (j : Fin n) :
      ‖A i j - x i * star (y j)‖ ^ 2 = ‖A i j‖ ^ 2 -
        2 * RCLike.re (star (x i) * (A i j * y j)) + ‖x i‖ ^ 2 * ‖y j‖ ^ 2 := by
    rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), norm_mul, norm_star, mul_pow,
      RCLike.inner_apply', starRingEnd_apply, star_mul, star_star]
    rw [show y j * star (x i) * A i j = star (x i) * (A i j * y j) by ring]
    ring
  have hcross : inner ℂ x (A.toEuclideanLin y) =
      ∑ i, ∑ j, star (x i) * (A i j * y j) := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [RCLike.inner_apply', starRingEnd_apply]
    change star (x i) * ∑ j, A i j * y j = _
    rw [Finset.mul_sum]
  rw [frobenius_norm_sq_entries, frobenius_norm_sq_entries A]
  change ∑ i, ∑ j, ‖A i j - x i * star (y j)‖ ^ 2 = _
  simp_rw [hentry]
  rw [hcross, EuclideanSpace.norm_sq_eq x, EuclideanSpace.norm_sq_eq y]
  simp only [map_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum]

/-- For a finite rectangular complex matrix `A`, if `v` is a Euclidean unit vector and
`‖A v‖` attains the Euclidean operator norm, `(A v) vᴴ` has rank at most one and minimizes
the Frobenius distance to `A` among **all** matrices of rank at most one. This includes the
zero matrix and makes no uniqueness assertion.

Sources: B. N. Datta, *Numerical Linear Algebra and Applications*, 2nd ed. (2010),
Theorem 7.34 (Frobenius norm, rank-one case); complex norm-attainment formulation derived here. -/
theorem bestRankOne_frobenius_of_norm_eq_opNorm (A : Matrix (Fin m) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) (hv : ‖v‖ = 1)
    (hmax : ‖A.toEuclideanLin v‖ = ‖A.toEuclideanLin.toContinuousLinearMap‖) :
    let P := vecMulVec (⇑(A.toEuclideanLin v)) (star (⇑v))
    P.rank ≤ 1 ∧ ∀ B : Matrix (Fin m) (Fin n) ℂ, B.rank ≤ 1 → ‖A - P‖ ≤ ‖A - B‖ := by
  refine ⟨rank_vecMulVec_le _ _, ?_⟩
  intro B hB
  obtain ⟨a, b, hab⟩ := (MathlibExt.Quantum.RankOneMatrix.rank_le_one_iff_product B).mp hB
  let x : EuclideanSpace ℂ (Fin m) := toLp 2 a
  let y : EuclideanSpace ℂ (Fin n) := toLp 2 (star b)
  have heq : B = vecMulVec (⇑x) (star (⇑y)) := by
    ext i j
    simpa [x, y, vecMulVec_apply] using hab i j
  have hle : RCLike.re (inner ℂ x (A.toEuclideanLin y)) ≤
      ‖x‖ * (‖A.toEuclideanLin v‖ * ‖y‖) := by
    refine (re_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg x))
    rw [hmax]
    exact A.toEuclideanLin.toContinuousLinearMap.le_opNorm y
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [heq, outer_residual, outer_residual, ← norm_sq_eq_re_inner, hv]
  nlinarith [sq_nonneg (‖x‖ * ‖y‖ - ‖A.toEuclideanLin v‖)]

end Matrix
