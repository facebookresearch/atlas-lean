/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.LipschitzGridHedge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# How fine a grid online learning with Lipschitz losses needs: tests

* The loss `x ↦ x₀` on `ℝ¹` lies in `[0, 1]` on the cube and is `1`-Lipschitz for the sup norm.
* Full information on `[0, 1]` with `L = 1`, `T = 8` and the centres `1/8, 3/8, 5/8, 7/8`:
  the regret is at most `2 √(log 4) + 1` for all such losses.
* With the single centre `1/2`, `L = 1`, `T = 8` and the losses `x ↦ x₀`: the regret against the
  point `0` is `T / 2 = 4`, equal to the term `L ε T` and to the bound `0 + L T / (2 m)`.
* One grid point: Hedge plays it, for every rate. `L = 0`: one point per axis gives regret at most
  `0`. One round (`T = 1`), `L = 1`, one point: regret at most `1/2`.
* Only the loss of the point played, on `[0, 1]` with `L = 1` and `T = 8`: the explicit choice
  gives `m = 2` centres `1/4, 3/4` and the bound `8 √(log 4) + 2`.

Every hypothesis of the theorems used is proved here, except the hypotheses on the losses in the
examples that hold for all such losses.
-/

@[expose] public section

open Finset Cslib.MachineLearning.LipschitzGrid

namespace CSLibExtTest.MachineLearning.LipschitzGrid

/-- The loss `x ↦ x₀` on `ℝ¹` lies in `[0, 1]` on the cube. -/
example (x : Fin 1 → ℝ) (hx : x ∈ Set.Icc (0 : Fin 1 → ℝ) 1) :
    x 0 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hx.1 0, hx.2 0⟩

/-- The loss `x ↦ x₀` on `ℝ¹` is `1`-Lipschitz for the sup norm. -/
example (x y : Fin 1 → ℝ) : |x 0 - y 0| ≤ 1 * dist x y := by
  rw [one_mul, ← Real.dist_eq]
  exact dist_le_pi_dist x y 0

/-! ### Full information on `[0, 1]`: `L = 1`, `T = 8` -/

/-- With `d = 1`, `L = 1`, `T = 8` and `m = 4` centres `1/8`, `3/8`, `5/8`, `7/8` (so `L T = 2 m`),
the mean loss of Hedge with rate `√(log 4)` exceeds the loss of every point of `[0, 1]` by at most
`2 √(log 4) + 1`, for all losses in `[0, 1]` that are `1`-Lipschitz on `[0, 1]`. -/
example (ℓ : Fin 8 → (Fin 1 → ℝ) → ℝ)
    (hℓ : ∀ t x, x ∈ Set.Icc (0 : Fin 1 → ℝ) 1 → ℓ t x ∈ Set.Icc (0 : ℝ) 1)
    (hlip : ∀ t x y, x ∈ Set.Icc (0 : Fin 1 → ℝ) 1 → y ∈ Set.Icc (0 : Fin 1 → ℝ) 1 →
      |ℓ t x - ℓ t y| ≤ 1 * dist x y)
    (x : Fin 1 → ℝ) (hx : x ∈ Set.Icc (0 : Fin 1 → ℝ) 1) :
    gridLoss (√(Real.log 4)) (cubePoint 1 4) ℓ - ∑ t, ℓ t x ≤ 2 * √(Real.log 4) + 1 := by
  have h := (cube_regret_le (T := 8) (m := 4) (by norm_num) zero_le_one ℓ hℓ hlip x hx).2
    (by norm_num)
  have e1 : (8 : ℝ) * ((1 : ℕ) : ℝ) * Real.log ((4 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = Real.log 4 := by
    push_cast; ring
  have e2 : √(((1 : ℕ) : ℝ) * ((8 : ℕ) : ℝ) * Real.log ((4 : ℕ) : ℝ) / 2) =
      2 * √(Real.log 4) := by
    have : ((1 : ℕ) : ℝ) * ((8 : ℕ) : ℝ) * Real.log ((4 : ℕ) : ℝ) / 2 = 2 ^ 2 * Real.log 4 := by
      push_cast; ring
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [e1, e2] at h
  exact h

/-- With one point `1/2` (`m = 1`, `ε = 1/2`), `L = 1`, `T = 8` and the losses `x ↦ x₀`, the mean
loss of Hedge is `4` while the point `0` loses `0`: the regret is `T / 2 = 4`, equal to the term
`L ε T`, and the bound `√(d T log m / 2) + L T / (2 m)` of `cube_regret_le` is also `4`. -/
example (η : ℝ) :
    gridLoss η (cubePoint 1 1) (fun (_ : Fin 8) (x : Fin 1 → ℝ) => x 0) -
        ∑ _t : Fin 8, (0 : Fin 1 → ℝ) 0 = 4 ∧
      √(((1 : ℕ) : ℝ) * ((8 : ℕ) : ℝ) * Real.log ((1 : ℕ) : ℝ) / 2) +
        1 * ((8 : ℕ) : ℝ) / (2 * ((1 : ℕ) : ℝ)) = 4 := by
  constructor
  · rw [gridLoss_fin_one]
    simp [cubePoint]
    norm_num
  · simp
    norm_num

/-! ### Degenerate cases -/

/-- With one grid point, Hedge plays it, for every rate. -/
example (η : ℝ) (ℓ : Fin 3 → ℝ → ℝ) :
    gridLoss η (fun _ : Fin 1 => (1 / 2 : ℝ)) ℓ = ℓ 0 (1 / 2) + ℓ 1 (1 / 2) + ℓ 2 (1 / 2) := by
  rw [gridLoss_fin_one, Fin.sum_univ_three]

/-- With `L = 0` the losses are constant on the cube, and one point per axis is enough: the regret
is at most `0`. -/
example {d T : ℕ} (ℓ : Fin T → (Fin d → ℝ) → ℝ)
    (hℓ : ∀ t x, x ∈ Set.Icc (0 : Fin d → ℝ) 1 → ℓ t x ∈ Set.Icc (0 : ℝ) 1)
    (hlip : ∀ t x y, x ∈ Set.Icc (0 : Fin d → ℝ) 1 → y ∈ Set.Icc (0 : Fin d → ℝ) 1 →
      |ℓ t x - ℓ t y| ≤ 0 * dist x y)
    (x : Fin d → ℝ) (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    gridLoss (√(8 * d * Real.log (1 : ℕ) / T)) (cubePoint d 1) ℓ - ∑ t, ℓ t x ≤ 0 := by
  have h := (cube_regret_le (m := 1) le_rfl le_rfl ℓ hℓ hlip x hx).1
  simpa using h

/-- With one round (`T = 1`), `L = 1` and one point per axis on `[0, 1]`, the regret is at most
`1 / 2`. -/
example (ℓ : Fin 1 → (Fin 1 → ℝ) → ℝ)
    (hℓ : ∀ t x, x ∈ Set.Icc (0 : Fin 1 → ℝ) 1 → ℓ t x ∈ Set.Icc (0 : ℝ) 1)
    (hlip : ∀ t x y, x ∈ Set.Icc (0 : Fin 1 → ℝ) 1 → y ∈ Set.Icc (0 : Fin 1 → ℝ) 1 →
      |ℓ t x - ℓ t y| ≤ 1 * dist x y)
    (x : Fin 1 → ℝ) (hx : x ∈ Set.Icc (0 : Fin 1 → ℝ) 1) :
    gridLoss (√(8 * (1 : ℕ) * Real.log (1 : ℕ) / (1 : ℕ))) (cubePoint 1 1) ℓ - ∑ t, ℓ t x ≤
      1 / 2 := by
  have h := (cube_regret_le (m := 1) le_rfl zero_le_one ℓ hℓ hlip x hx).1
  norm_num at h ⊢
  linarith

/-! ### Only the loss of the point played -/

/-- On `[0, 1]` with `L = 1` and `T = 8`, the explicit choice is `m = max 1 ⌈8^{1/3}⌉ = 2` centres
`1/4, 3/4`, and Exp3 on them has mean loss at most `8 √(log 4) + 2` above the loss of every point
of `[0, 1]`, for all losses in `[0, 1]` that are `1`-Lipschitz on `[0, 1]`. -/
example (ℓ : Fin 8 → ℝ → ℝ) (hℓ : ∀ t x, x ∈ Set.Icc (0 : ℝ) 1 → ℓ t x ∈ Set.Icc (0 : ℝ) 1)
    (hlip : ∀ t x y, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      |ℓ t x - ℓ t y| ≤ 1 * |x - y|)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    gridBanditLoss (√(2 * Real.log (2 : ℕ) / ((8 : ℕ) * (2 : ℕ))))
        (fun j : Fin 2 => (2 * (j : ℝ) + 1) / (2 * (2 : ℕ))) ℓ - ∑ t, ℓ t x ≤
      8 * √(Real.log 4) + 2 := by
  have hc : ((1 : ℝ) ^ 2 * ((8 : ℕ) : ℝ)) ^ (1 / 3 : ℝ) = 2 := by
    norm_num
  have hB : ((1 : ℝ) * ((8 : ℕ) : ℝ) ^ 2) ^ (1 / 3 : ℝ) = 4 := by
    norm_num
  have hm : (2 : ℕ) = max 1 ⌈((1 : ℝ) ^ 2 * ((8 : ℕ) : ℝ)) ^ (1 / 3 : ℝ)⌉₊ := by
    rw [hc]
    norm_num
  have h := (interval_bandit_regret_le (T := 8) (m := 2) zero_le_one ℓ hℓ hlip x hx).2 hm
  rw [hc, hB] at h
  have e : (4 : ℝ) * (2 * √(Real.log (2 * 2)) + 1 / 2) = 8 * √(Real.log 4) + 2 := by
    norm_num
    ring
  linarith

end CSLibExtTest.MachineLearning.LipschitzGrid
