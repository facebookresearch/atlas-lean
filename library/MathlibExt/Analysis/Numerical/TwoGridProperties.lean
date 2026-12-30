/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Hackbusch smoothing and approximation properties

A single rate controls all the smoothers, and a single constant controls the error in
approximating each fine inverse by a coarse solve. The two estimates use reciprocal
scalings by the Euclidean operator norm of the fine matrix.

Unlike the finite Galerkin recursion in `Matrix.MultigridHierarchy`, these estimates
compare adjacent grids in an infinite family. The coarse operator need not be the
Galerkin product. The smoother is given by its error matrix, not by a residual update.

## References

* [W. Hackbusch, *Multi-Grid Methods and Applications* (§6.1, §§6.1.2–6.1.3,
  pp. 113–114) (not read; unverified)][hackbusch1985multigrid]
* [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*
  (3rd ed., §§6.4–6.5, pp. 161–165) (not read; unverified)][brenner2008finite]
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Matrix

/-- A family of two-grid problems on nested real Euclidean spaces. In coordinates
adapted to the nesting, each space occupies the first `dim k` coordinates. The transfer
matrices are specified separately. Index `k` on a transfer or smoother designates the
pair with coarse level `k` and fine level `k + 1`. -/
structure TwoGridFamily where
  /-- Number of coordinates at each level. -/
  dim : ℕ → ℕ
  /-- Coarse coordinate spaces are nested in the finer ones by zero extension. -/
  nested : Monotone dim
  /-- Mesh sizes, with no prescribed refinement ratio. -/
  meshSize : ℕ → {h : ℝ // 0 < h}
  /-- System matrix at each level, including the coarsest level. -/
  A : (k : ℕ) → Matrix (Fin (dim k)) (Fin (dim k)) ℝ
  /-- All system matrices are symmetric positive definite. -/
  posDef : ∀ k, (A k).PosDef
  /-- Error propagation for one smoothing step on the fine grid. -/
  S : (k : ℕ) → Matrix (Fin (dim (k + 1))) (Fin (dim (k + 1))) ℝ
  /-- Prolongation from level `k` to level `k + 1`. -/
  Q : (k : ℕ) → Matrix (Fin (dim (k + 1))) (Fin (dim k)) ℝ
  /-- Restriction from level `k + 1` to level `k`. -/
  P : (k : ℕ) → Matrix (Fin (dim k)) (Fin (dim (k + 1))) ℝ

namespace TwoGridFamily

/-- The smoothing property: for every fine level and every positive step count `ν`,
the Euclidean operator norm of the system matrix times the `ν`th power of the smoother
error matrix is at most `η ν` times the system norm. The same positive nonincreasing
sequence `η` tending to zero works on every level.

Source: [W. Hackbusch, *Multi-Grid Methods and Applications* (§6.1, §§6.1.2–6.1.3,
pp. 113–114) (not read; unverified)][hackbusch1985multigrid] and [S. C. Brenner and
L. R. Scott, *The Mathematical Theory of Finite Element Methods* (3rd ed., §§6.4–6.5,
pp. 161–165) (not read; unverified)][brenner2008finite]. -/
def HasSmoothingProperty (g : TwoGridFamily) : Prop :=
  ∃ η : ℕ+ → ℝ, (∀ ν, 0 < η ν) ∧ Antitone η ∧ Tendsto η atTop (𝓝 0) ∧
    ∀ (k : ℕ) (ν : ℕ+), ‖g.A (k + 1) * g.S k ^ (ν : ℕ)‖ ≤ η ν * ‖g.A (k + 1)‖

/-- The approximation property: restricting, solving on the coarse grid and prolongating
approximates the fine inverse in Euclidean operator norm to within a positive constant
divided by the fine system norm. One constant works for all adjacent levels.
Division by zero is totalized to zero if the fine space has dimension zero.

Source: [W. Hackbusch, *Multi-Grid Methods and Applications* (§6.1, §§6.1.2–6.1.3,
pp. 113–114) (not read; unverified)][hackbusch1985multigrid] and [S. C. Brenner and
L. R. Scott, *The Mathematical Theory of Finite Element Methods* (3rd ed., §§6.4–6.5,
pp. 161–165) (not read; unverified)][brenner2008finite]. -/
def HasApproximationProperty (g : TwoGridFamily) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k, ‖(g.A (k + 1))⁻¹ - g.Q k * (g.A k)⁻¹ * g.P k‖ ≤ C / ‖g.A (k + 1)‖

/-- Under both properties, a single positive nonincreasing sequence tending to zero
bounds the Euclidean operator norms of all two-grid error matrices, with any positive
number of presmoothing steps followed by coarse correction and no postsmoothing. -/
theorem exists_twoGrid_error_bound {g : TwoGridFamily} (hs : g.HasSmoothingProperty)
    (ha : g.HasApproximationProperty) :
    ∃ δ : ℕ+ → ℝ, (∀ ν, 0 < δ ν) ∧ Antitone δ ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ (k : ℕ) (ν : ℕ+),
        ‖(1 - g.Q k * (g.A k)⁻¹ * g.P k * g.A (k + 1)) * g.S k ^ (ν : ℕ)‖ ≤ δ ν := by
  obtain ⟨η, hη, hmono, hlim, hsmooth⟩ := hs
  obtain ⟨C, hC, happrox⟩ := ha
  refine ⟨fun ν ↦ C * η ν, fun ν ↦ mul_pos hC (hη ν),
    fun _ _ h ↦ mul_le_mul_of_nonneg_left (hmono h) hC.le, ?_, ?_⟩
  · simpa only [mul_zero] using hlim.const_mul C
  intro k ν
  let A := g.A (k + 1)
  let T := g.Q k * (g.A k)⁻¹ * g.P k
  have hdet := (isUnit_iff_isUnit_det A).mp (g.posDef (k + 1)).isUnit
  have hcancel : C / ‖A‖ * ‖A‖ ≤ C := by
    by_cases h : ‖A‖ = 0
    · rw [h, mul_zero]
      exact hC.le
    · exact (div_mul_cancel₀ _ h).le
  calc
    _ = ‖(A⁻¹ - T) * (A * g.S k ^ (ν : ℕ))‖ := by
      rw [← Matrix.mul_assoc, Matrix.sub_mul A⁻¹, nonsing_inv_mul A hdet]
    _ ≤ ‖A⁻¹ - T‖ * ‖A * g.S k ^ (ν : ℕ)‖ := l2_opNorm_mul _ _
    _ ≤ C / ‖A‖ * (η ν * ‖A‖) :=
      mul_le_mul (happrox k) (hsmooth k ν) (norm_nonneg _) (div_nonneg hC.le (norm_nonneg _))
    _ = C / ‖A‖ * ‖A‖ * η ν := by rw [mul_comm (η ν), mul_assoc]
    _ ≤ C * η ν := mul_le_mul_of_nonneg_right hcancel (hη ν).le

end TwoGridFamily

end Matrix
