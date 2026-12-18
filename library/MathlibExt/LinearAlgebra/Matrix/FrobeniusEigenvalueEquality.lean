/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Equality in the Frobenius bound for an eigenvalue

If the modulus of one eigenvalue exhausts the Frobenius norm, the entire matrix is determined
by that eigenvalue and any associated unit eigenvector.

## Main results

* `Matrix.frobenius_norm_eq_norm_eigenvalue_iff`: equality holds exactly for a scalar multiple
  of the orthogonal projection onto a line.
-/

public section

open Module WithLp
open scoped Matrix.Norms.Frobenius

namespace Matrix

variable {K n : Type*} [RCLike K] [Fintype n] [DecidableEq n]

private abbrev entries (A : Matrix n n K) : EuclideanSpace K (n × n) :=
  toLp 2 fun ij ↦ A ij.1 ij.2

private theorem norm_entries (A : Matrix n n K) : ‖entries A‖ = ‖A‖ := by
  rw [EuclideanSpace.norm_eq, frobenius_norm_def, ← Real.sqrt_eq_rpow, Fintype.sum_prod_type]
  simp

private theorem inner_entries_outer (A : Matrix n n K) (u : EuclideanSpace K n) :
    inner K (entries (vecMulVec u.ofLp (star u.ofLp))) (entries A) =
      inner K u (A.toEuclideanLin u) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, entries, toEuclideanLin,
    ofLp_toLpLin, toLin'_apply, mulVec, dotProduct, Fintype.sum_prod_type, Pi.star_apply,
    vecMulVec_apply, star_mul, star_star, Finset.sum_mul, mul_assoc]

private theorem norm_outer_of_unit {u : EuclideanSpace K n} (hu : ‖u‖ = 1) :
    ‖vecMulVec u.ofLp (star u.ofLp)‖ = 1 := by
  have hu' : ∑ i, ‖u i‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, vecMulVec_apply, Pi.star_apply, norm_mul, norm_star, mul_pow,
    ← Finset.mul_sum, hu', mul_one, Real.sqrt_one]

/-- **Equality in the Frobenius eigenvalue bound.** Let $A$ be a real or complex square matrix
and let $\lambda$ be one of its eigenvalues. Its Frobenius norm equals $|\lambda|$ if and only
if $A=\lambda uu^*$ for a unit vector $u$. Thus for $\lambda\ne 0$, the extremizers are
precisely $\lambda$ times rank-one orthogonal projections. -/
theorem frobenius_norm_eq_norm_eigenvalue_iff (A : Matrix n n K) {μ : K}
    (hμ : End.HasEigenvalue A.toEuclideanLin μ) :
    ‖A‖ = ‖μ‖ ↔ ∃ u : EuclideanSpace K n, ‖u‖ = 1 ∧ A = μ • vecMulVec u.ofLp (star u.ofLp) := by
  constructor
  · intro heq
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    let u := ((‖v‖ : K)⁻¹) • v
    have hu : ‖u‖ = 1 := norm_smul_inv_norm hv.2
    have hue : A.toEuclideanLin u = μ • u := by
      dsimp only [u]
      rw [map_smul, hv.apply_eq_smul, smul_comm]
    let P := vecMulVec u.ofLp (star u.ofLp)
    have hP : ‖entries P‖ = 1 := (norm_entries P).trans (norm_outer_of_unit hu)
    have hpair : inner K (entries P) (entries A) = μ := by
      rw [inner_entries_outer, hue, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
      simp
    have hd := norm_sub_sq (𝕜 := K) (μ • entries P) (entries A)
    rw [norm_smul, hP, mul_one, norm_entries, heq, inner_smul_left, hpair,
      mul_comm ((starRingEnd K) μ) μ, RCLike.mul_conj, ← RCLike.ofReal_pow,
      RCLike.ofReal_re] at hd
    have hz : ‖μ • entries P - entries A‖ = 0 := by nlinarith
    have hvect := sub_eq_zero.mp (norm_eq_zero.mp hz)
    refine ⟨u, hu, ?_⟩
    ext i j
    exact congrArg (fun w : EuclideanSpace K (n × n) ↦ w (i, j)) hvect.symm
  · rintro ⟨u, hu, rfl⟩
    rw [norm_smul, norm_outer_of_unit hu, mul_one]

end Matrix
