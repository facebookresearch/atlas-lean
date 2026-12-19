/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import MathlibExt.Analysis.ODE.LinearDifferenceStability
import MathlibExt.LinearAlgebra.Matrix.MMatrix

/-!
# Spectral radius below one and nonnegative inverses

For a real square matrix `B` with nonnegative entries, the spectral radius of `B` is below one
exactly when `1 - B` is invertible with an entrywise nonnegative inverse.

## Main results

* `Matrix.spectralRadius_lt_one_iff_inv_one_sub_nonneg`: for `B ≥ 0` entrywise,
  `ρ(B) < 1 ↔ IsUnit (1 - B) ∧ (1 - B)⁻¹ ≥ 0` entrywise.

## Proof

The forward direction is the Neumann series: `Matrix.isUnit_one_sub_of_spectralRadius_lt_one`
and `Matrix.inv_one_sub_nonneg`. For the converse, the partial sums `∑_{k < m} Bᵏ` equal
`(1 - B)⁻¹ (1 - Bᵐ) = (1 - B)⁻¹ - (1 - B)⁻¹ Bᵐ`, so each of their entries is at most the
corresponding entry of `(1 - B)⁻¹`. The entries of the powers of `B` are therefore the terms of
convergent series of nonnegative numbers, and tend to zero. So `Bᵏ v → 0` for every vector `v`,
and the stability criteria of `MathlibExt.Analysis.ODE.LinearDifferenceStability` turn this into
`ρ(B) < 1`. No Perron eigenvector is used.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §1.10,
  Theorem 1.29 (p. 29), read in the author's posting
  <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>.
-/

@[expose] public section

open Filter Topology

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- If `1 - B` is invertible with a nonnegative inverse and `B ≥ 0`, every entry of `Bᵏ` tends
-- to zero: the partial sums of the powers are bounded by the inverse.
private lemma tendsto_pow_apply_of_inv_one_sub_nonneg {B : Matrix ι ι ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hu : IsUnit (1 - B)) (hinv : ∀ i j, 0 ≤ (1 - B)⁻¹ i j)
    (i j : ι) : Tendsto (fun k : ℕ => (B ^ k) i j) atTop (𝓝 0) := by
  have hdet : IsUnit (1 - B).det := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have hS : ∀ m : ℕ, ∑ k ∈ Finset.range m, B ^ k = (1 - B)⁻¹ * (1 - B ^ m) := fun m => by
    rw [← mul_neg_geom_sum, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  refine (summable_of_sum_range_le (c := (1 - B)⁻¹ i j) (fun k => pow_apply_nonneg hB k i j)
    fun m => ?_).tendsto_atTop_zero
  have h := congrFun (congrFun (hS m) i) j
  rw [Matrix.sum_apply] at h
  rw [h, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, sub_le_self_iff, Matrix.mul_apply]
  exact Finset.sum_nonneg fun l _ => mul_nonneg (hinv i l) (pow_apply_nonneg hB m l j)

-- The converse direction: a nonnegative inverse of `1 - B` forces `ρ(B) < 1`.
private lemma spectralRadius_lt_one_of_inv_one_sub_nonneg {B : Matrix ι ι ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hu : IsUnit (1 - B)) (hinv : ∀ i j, 0 ≤ (1 - B)⁻¹ i j) :
    spectralRadius ℂ (B.map (algebraMap ℝ ℂ)) < 1 := by
  have hv : ∀ v : ι → ℝ, Tendsto (fun k : ℕ => (B ^ k).mulVec v) atTop (𝓝 0) := by
    intro v
    refine tendsto_pi_nhds.mpr fun i => ?_
    have h := tendsto_finsetSum (Finset.univ : Finset ι) fun j _ =>
      (tendsto_pow_apply_of_inv_one_sub_nonneg hB hu hinv i j).mul_const (v j)
    simpa [Matrix.mulVec, dotProduct] using h
  have hg :=
    (MathlibExt.Analysis.ODE.LinearDifferenceStability.hasGeometricPowerBound_iff_tendsto_pow_mulVec
      B).mpr hv
  have hr :=
    (MathlibExt.Analysis.ODE.LinearDifferenceStability.real_roots_iff_hasGeometricPowerBound
      B).mpr hg
  exact (MathlibExt.Analysis.ODE.LinearDifferenceStability.spectralRadius_lt_one_iff_roots
    (B.map Complex.ofReal)).mpr hr

/-- **Spectral radius below one and nonnegative inverses.** Let $\iota$ be a finite type and let
$B$ be a real square matrix indexed by $\iota$ with nonnegative entries, $B_{ij} \ge 0$ for all
$i, j$. Write $\rho(B)$ for the spectral radius of $B$, the supremum of $|\lambda|$ over the
complex eigenvalues $\lambda$ of $B$, which is $0$ when $\iota$ is empty. Then $\rho(B) < 1$ if
and only if $I - B$ is invertible and its inverse $(I - B)^{-1}$ has nonnegative entries.

Source: Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §1.10,
Theorem 1.29 (p. 29), read in the author's posting
<https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>, which is stated there for real
square matrices with nonnegative entries. -/
theorem spectralRadius_lt_one_iff_inv_one_sub_nonneg {B : Matrix ι ι ℝ}
    (hB : ∀ i j, 0 ≤ B i j) :
    spectralRadius ℂ (B.map (algebraMap ℝ ℂ)) < 1 ↔
      IsUnit (1 - B) ∧ ∀ i j, 0 ≤ (1 - B)⁻¹ i j := by
  refine ⟨fun hρ => ⟨isUnit_one_sub_of_spectralRadius_lt_one hρ, inv_one_sub_nonneg hB hρ⟩,
    fun h => spectralRadius_lt_one_of_inv_one_sub_nonneg hB h.1 h.2⟩

end Matrix
