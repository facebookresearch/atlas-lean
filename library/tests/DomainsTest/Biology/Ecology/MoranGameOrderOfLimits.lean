/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.MoranGameOrderOfLimits
import Mathlib.Tactic

/-!
# Tests for the weak-selection and large-population limits in the Moran game

All tests apply `moranGame_weakSelection_largePopulation`.

* Payoffs `a = 2`, `b = 2`, `c = 3`, `d = 1`, with `a + b = c + d`: the wN expansion
  `ρ_A ∼ 1/N + (w/6)(a + 2b - c - 2d) + o(w)`; `ρ_A > ρ_B` fails in the wN limit, since `b < c`,
  and holds in the Nw limit, since `(c - a)(c - b) = 1 > 0`.
* Payoffs `a = 5`, `b = 1`, `c = 1`, `d = 2`: `ρ_A > 1/N` holds in the wN limit, since
  `a + 2b = 7 > 5 = c + 2d`, and fails in the Nw limit, since `b < d`.
* Payoffs `a = 2`, `b = 3`, `c = 4`, `d = 1`, with `a + b = c + d` and `b < c`: in the Nw limit
  `ρ_A ∼ (b - d) w + o(w)`.
* As `N → ∞`: `ρ_A → 0` for `a = b = 1`, `c = d = 2`, since `b ≤ d`; `ρ_A → (b - d)/b = 2/3` for
  `a = 2`, `b = 3`, `c = d = 1`, since `b > d` and `a ≥ c`; and `ρ_A → 1/4` in the symmetric game
  `a = d = 1`, `b = c = 2`, where `I = 0` because the integrand is odd about `x = 1/2`.
-/

namespace DomainsTest.Biology.Ecology.MoranGameOrderOfLimits

open Filter Topology Domains.Biology.Ecology.MoranGameGraphShapes
  Domains.Biology.Ecology.MoranGameOrderOfLimits

example : AsympWN (fun N w => fixation N (1 + w * 2) (1 + w * 2) (1 + w * 3) (1 + w * 1) 1 1)
    (fun N w => 1 / N + w / 6 * (2 + 2 * 2 - 3 - 2 * 1)) :=
  (moranGame_weakSelection_largePopulation 2 2 3 1).1

example : ¬ HoldsWN (fun N w =>
      1 - fixation N (1 + w * 2) (1 + w * 2) (1 + w * 3) (1 + w * 1) 1 (N - 1) <
        fixation N (1 + w * 2) (1 + w * 2) (1 + w * 3) (1 + w * 1) 1 1) ∧
    HoldsNW (fun N w =>
      1 - fixation N (1 + w * 2) (1 + w * 2) (1 + w * 3) (1 + w * 1) 1 (N - 1) <
        fixation N (1 + w * 2) (1 + w * 2) (1 + w * 3) (1 + w * 1) 1 1) := by
  obtain ⟨-, -, h3, -, -, -, -, -, h9⟩ := moranGame_weakSelection_largePopulation 2 2 3 1
  refine ⟨fun h => ?_, h9.2 (Or.inr ⟨by norm_num, Or.inl (by norm_num)⟩)⟩
  rcases h3.1 h with h | ⟨-, h⟩ <;> norm_num at h

example : HoldsWN (fun N w => 1 / (N : ℝ) <
      fixation N (1 + w * 5) (1 + w * 1) (1 + w * 1) (1 + w * 2) 1 1) ∧
    ¬ HoldsNW (fun N w => 1 / (N : ℝ) <
      fixation N (1 + w * 5) (1 + w * 1) (1 + w * 1) (1 + w * 2) 1 1) := by
  obtain ⟨-, h2, -, -, -, -, -, h8, -⟩ := moranGame_weakSelection_largePopulation 5 1 1 2
  refine ⟨h2.2 (Or.inl (by norm_num)), fun h => ?_⟩
  rcases h8.1 h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> norm_num at h

example : AsympNW (fun N w => fixation N (1 + w * 2) (1 + w * 3) (1 + w * 4) (1 + w * 1) 1 1)
    (fun _ w => (3 - 1) * w) :=
  (moranGame_weakSelection_largePopulation 2 3 4 1).2.2.2.2.1 (by norm_num)
    (Or.inr ⟨by norm_num, by norm_num⟩)

example : Tendsto (fun N => fixation N 1 1 2 2 1 1) atTop (𝓝 0) :=
  ((moranGame_weakSelection_largePopulation 1 1 2 2).2.2.2.1 one_pos one_pos two_pos
    two_pos).1 (Or.inl (by norm_num))

example : Tendsto (fun N => fixation N 2 3 1 1 1 1) atTop (𝓝 ((3 - 1) / 3)) :=
  ((moranGame_weakSelection_largePopulation 2 3 1 1).2.2.2.1 two_pos three_pos one_pos
    one_pos).2.2 (by norm_num) (Or.inl (by norm_num))

example : Tendsto (fun N => fixation N 1 2 2 1 1 1) atTop (𝓝 (1 / 4)) := by
  have hI : ∫ x in (0 : ℝ)..1, Real.log ((1 + x * (2 - 1)) / (2 + x * (1 - 2))) = 0 := by
    have hrefl := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ => Real.log ((1 + x * (2 - 1)) / (2 + x * (1 - 2)))) (a := 0) (b := 1) (1 : ℝ)
    simp only [sub_zero, sub_self] at hrefl
    have hneg : ∫ x in (0 : ℝ)..1, Real.log ((1 + (1 - x) * (2 - 1)) / (2 + (1 - x) * (1 - 2))) =
        -∫ x in (0 : ℝ)..1, Real.log ((1 + x * (2 - 1)) / (2 + x * (1 - 2))) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [← Real.log_inv, inv_div]
      congr 1
      ring
    linarith
  have h := ((moranGame_weakSelection_largePopulation 1 2 2 1).2.2.2.1 one_pos two_pos two_pos
    one_pos).2.1 (by norm_num) (by norm_num) hI
  convert h using 2
  norm_num

end DomainsTest.Biology.Ecology.MoranGameOrderOfLimits
