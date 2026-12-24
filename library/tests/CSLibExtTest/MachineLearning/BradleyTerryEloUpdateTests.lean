/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.BradleyTerryEloUpdate

/-!
# Tests for the Bradley–Terry loss and the Elo update

* Two players with equal ratings and scale `1`: each wins with probability `1/2`, and after player
  `0` beats player `1` with `K = 32` the Elo update moves `16` points from `1` to `0`.
* The Elo update keeps the total rating, for any players, nonzero scale and step.
* The chess scale `σ = 400 / log 10` gives the win probability `1 / (1 + 10 ^ ((s j - s i) / 400))`.
* The game loss and the population loss are convex, and the average Elo update under games drawn
  from the Bradley–Terry model vanishes at the true ratings.
-/

namespace CSLibExtTest.MachineLearning.BradleyTerryEloUpdate

open Real Finset Cslib.MachineLearning.EloRating
open scoped Gradient

/-! ### Two players -/

private noncomputable def s₀ : EuclideanSpace ℝ (Fin 2) := 0

example : winProb 1 s₀ 0 1 = 1 / 2 := by
  simp [winProb, s₀, sigmoid_zero]

example : eloUpdate 32 1 0 1 s₀ 0 = 16 ∧ eloUpdate 32 1 0 1 s₀ 1 = -16 := by
  simp only [eloUpdate, gameDir, winProb, s₀]
  norm_num [sigmoid_zero, PiLp.single_apply]

-- The Elo update after a game between equal players is the gradient step of size `32`.
example : eloUpdate 32 1 0 1 s₀ = s₀ - ((32 : ℝ) * 1) • ∇ (pairLoss 1 0 1) s₀ :=
  (eloUpdate_eq_sub_gradient one_ne_zero 32 0 1 s₀).1

/-! ### The total rating -/

example {ι : Type*} [Fintype ι] [DecidableEq ι] (K σ : ℝ) (hσ : σ ≠ 0) (i j : ι)
    (s : EuclideanSpace ℝ ι) : ∑ k, eloUpdate K σ i j s k = ∑ k, s k :=
  (eloUpdate_eq_sub_gradient hσ K i j s).2

/-! ### The chess scale -/

example {ι : Type*} (s : EuclideanSpace ℝ ι) (i j : ι) :
    winProb (400 / log 10) s i j = 1 / (1 + (10 : ℝ) ^ ((s j - s i) / 400)) := by
  have hlog : log 10 ≠ 0 := (log_pos (by norm_num)).ne'
  rw [winProb, sigmoid_def, rpow_def_of_pos (by norm_num), one_div]
  congr 3
  field_simp
  ring

/-! ### Convexity and the true ratings -/

example {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ℝ) (i j : ι) :
    ConvexOn ℝ Set.univ (pairLoss σ i j) :=
  (pairLoss_spec σ i j).1

example {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ℝ) (q : ι → ι → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (sstar : EuclideanSpace ℝ ι) :
    ConvexOn ℝ Set.univ fun s =>
      ∑ i, ∑ j, (q i j + q j i) * winProb σ sstar i j * pairLoss σ i j s :=
  (populationLoss_spec σ _).2 fun i j =>
    mul_nonneg (add_nonneg (hq i j) (hq j i)) (sigmoid_pos _).le

example {ι : Type*} [Fintype ι] [DecidableEq ι] (K σ : ℝ) (q : ι → ι → ℝ)
    (sstar : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, ((q i j + q j i) * winProb σ sstar i j) • (eloUpdate K σ i j sstar - sstar) = 0 :=
  (gradient_populationLoss_bradleyTerry_eq_zero σ K q sstar).2

end CSLibExtTest.MachineLearning.BradleyTerryEloUpdate
