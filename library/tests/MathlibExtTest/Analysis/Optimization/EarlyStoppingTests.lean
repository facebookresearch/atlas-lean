/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Optimization.EarlyStopping
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Tests for early stopping as a penalty on the distance to the start

* One direction with `h = 1` and `η = 1/2`: after `t = 1, 2, 4` steps the factors are `1/2`,
  `3/4`, `15/16`, against `1/3`, `1/2`, `2/3` for the penalty `1/(η t)`.
* The diagonal `2 × 2` matrix with the eigenvalues `1` and `1/100`, step `1`: the steep direction
  is fitted after one step, the flat one only by the factor `1 - (99/100)^t`.
* A direction with `h = 0`: the coordinate of the point after `t` steps from `0` is `η t ⟨b, e⟩`.
* No step: the iterate is the start and the factor is `0`.
* The constant `2` of the shrinkage factors is reached at `t = 1`, `u = 1`.

The hypotheses of the theorems applied are proved, except in `flat_direction`, which takes a
symmetric map `H` and a vector `e` with `H e = 0` as hypotheses.
-/

open Finset MathlibExt.Analysis.Optimization.EarlyStopping
open scoped RealInnerProductSpace

namespace MathlibExtTest.Analysis.Optimization.EarlyStopping

/-- **One direction with $h = 1$ and $\eta = 1/2$.** After $t = 1, 2, 4$ steps the factor
$1 - (1 - \eta h)^t$ is $1/2$, $3/4$ and $15/16$, the factor $\eta t h/(1 + \eta t h)$ of the
penalty $1/(\eta t)$ is $1/3$, $1/2$ and $2/3$, and in each case the first lies between the second
and twice the second. -/
theorem one_direction :
    (1 - (1 - (1 : ℝ) / 2) ^ 1 = 1 / 2 ∧ 1 - (1 - (1 : ℝ) / 2) ^ 2 = 3 / 4 ∧
      1 - (1 - (1 : ℝ) / 2) ^ 4 = 15 / 16) ∧
    ((1 : ℝ) / 2 * 1 / (1 + 1 / 2 * 1) = 1 / 3 ∧ (1 : ℝ) / 2 * 2 / (1 + 1 / 2 * 2) = 1 / 2 ∧
      (1 : ℝ) / 2 * 4 / (1 + 1 / 2 * 4) = 2 / 3) ∧
    ((1 : ℝ) / 3 ≤ 1 / 2 ∧ (1 : ℝ) / 2 ≤ 2 * (1 / 3)) ∧
    ((1 : ℝ) / 2 ≤ 3 / 4 ∧ (3 : ℝ) / 4 ≤ 2 * (1 / 2)) ∧
    ((2 : ℝ) / 3 ≤ 15 / 16 ∧ (15 : ℝ) / 16 ≤ 2 * (2 / 3)) := by
  norm_num

/-- **The bounds at the numbers of the first test.** For $u = 1/2$ and every number of steps $t$,
the factor $1 - (1 - u)^t$ lies between $x/(1 + x)$ and $2x/(1 + x)$, where $x = tu$. -/
theorem half_step (t : ℕ) :
    t * (1 / 2 : ℝ) / (1 + t * (1 / 2)) ≤ 1 - (1 - 1 / 2 : ℝ) ^ t ∧
      1 - (1 - 1 / 2 : ℝ) ^ t ≤ 2 * (t * (1 / 2)) / (1 + t * (1 / 2)) := by
  obtain ⟨h1, h2, h3, -⟩ := shrinkage_factors (u := 1 / 2) (by norm_num) (by norm_num) t
  exact ⟨h1, h2.trans h3⟩

/-- **The constant $2$ is reached.** For one step of size $u = 1$, the factor
$1 - (1 - u)^t$ is $1$, equal to $2x/(1 + x)$ with $x = tu = 1$, while $x/(1 + x) = 1/2$. -/
theorem constant_two :
    1 - (1 - (1 : ℝ)) ^ 1 = 1 ∧ 2 * ((1 : ℕ) * (1 : ℝ)) / (1 + (1 : ℕ) * 1) = 1 ∧
      (1 : ℕ) * (1 : ℝ) / (1 + (1 : ℕ) * 1) = 1 / 2 := by
  norm_num

/-- **A flat direction.** For a symmetric map $H$ on a finite-dimensional real inner product
space, a vector $e$ with $H e = 0$, a step $\eta$ and a number of steps $t$, the coordinate along
$e$ of the point reached from $0$ is $\eta t \langle b, e \rangle$. -/
theorem flat_direction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H : E →ₗ[ℝ] E} (hH : H.IsSymmetric) (b : E) (η : ℝ) {e : E}
    (he : H e = 0) (t : ℕ) :
    ⟪gradientDescentTrajectory (quadratic H b) (fun _ => η) 0 t, e⟫ = η * t * ⟪b, e⟫ := by
  have he' : H e = (0 : ℝ) • e := by rw [he, zero_smul]
  rw [((gradient_steps hH b 0 η).2.2.2 e 0 he' t).1]
  simp [mul_comm]

/-- **No step.** With no step the point is the start, and the factor $1 - (1 - u)^0$ is $0$. -/
theorem no_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (H : E →ₗ[ℝ] E) (b w₀ : E) (η u : ℝ) :
    gradientDescentTrajectory (quadratic H b) (fun _ => η) w₀ 0 = w₀ ∧
      1 - (1 - u) ^ 0 = 0 := by
  simp

/-- **The diagonal matrix with the eigenvalues $1$ and $1/100$.** On $\mathbb{R}^2$ with the
Euclidean inner product, the map of the diagonal matrix with the entries $1$ and $1/100$. -/
noncomputable def diagonalMap : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.diagonal ![(1 : ℝ), 1 / 100]).toEuclideanLin

-- The diagonal map is symmetric.
private theorem diagonalMap_isSymmetric : diagonalMap.IsSymmetric := by
  rw [diagonalMap, Matrix.isSymmetric_toEuclideanLin_iff, Matrix.isHermitian_diagonal_iff]
  intro k
  fin_cases k <;> simp

-- The unit vectors are eigenvectors of the diagonal map.
private theorem diagonalMap_single (k : Fin 2) :
    diagonalMap (EuclideanSpace.single k 1) =
      ![(1 : ℝ), 1 / 100] k • EuclideanSpace.single k (1 : ℝ) := by
  ext l
  fin_cases k <;> fin_cases l <;> simp [diagonalMap, Matrix.ofLp_toLpLin, Matrix.mulVec_single]

/-- **Steep directions first.** For the diagonal map with the eigenvalues $1$ and $1/100$ on
$\mathbb{R}^2$, every vector $b$, the step $\eta = 1$ and every number of steps $t \ge 1$, the
point reached from $0$ has the first coordinate $\langle b, e_1 \rangle$, fitted after one step,
and the second coordinate $100(1 - (99/100)^t)\langle b, e_2 \rangle$, where $e_1, e_2$ are the
unit vectors. -/
theorem steep_directions_first (b : EuclideanSpace ℝ (Fin 2)) {t : ℕ} (ht : 1 ≤ t) :
    ⟪gradientDescentTrajectory (quadratic diagonalMap b) (fun _ => 1) 0 t,
        EuclideanSpace.single 0 1⟫ = ⟪b, EuclideanSpace.single 0 1⟫ ∧
      ⟪gradientDescentTrajectory (quadratic diagonalMap b) (fun _ => 1) 0 t,
        EuclideanSpace.single 1 1⟫ =
        100 * (1 - (99 / 100) ^ t) * ⟪b, EuclideanSpace.single 1 1⟫ := by
  have h0 := ((gradient_steps diagonalMap_isSymmetric b 0 1).2.2.2 _ _ (diagonalMap_single 0)
    t).2
  have h1 := ((gradient_steps diagonalMap_isSymmetric b 0 1).2.2.2 _ _ (diagonalMap_single 1)
    t).2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h0 h1
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  constructor
  · rw [h0]
    simp
  · have : (1 : ℝ) - 1 / 100 = 99 / 100 := by norm_num
    rw [this] at h1
    linarith

end MathlibExtTest.Analysis.Optimization.EarlyStopping
