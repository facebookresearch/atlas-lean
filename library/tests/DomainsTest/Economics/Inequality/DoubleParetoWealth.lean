/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Inequality.DoubleParetoWealth

/-!
# Tests for stationary wealth being double Pareto

* With `δ = 1`, `a₀ = -1/2` and `b₀ = 1`, the roots of `Γ` are `1` and `-2`, so mean wealth is
  finite.
* With `δ = 1/2`, `a₀ = 0` and `b₀ = 1`, the roots of `Γ` are `1` and `-1`, so mean wealth is
  infinite.
* The hypothesis on the log-wealth density can be met.
-/

open Real MeasureTheory
open WantedExt.Economics.LogWealthWanted Domains.Economics.LogWealth
open scoped ENNReal

namespace DomainsTest.Economics.Inequality.DoubleParetoWealth

-- With `δ = 1`, `a₀ = -1/2` and `b₀ = 1`, `Γ(s) = (s - 1)(s + 2) / 2`: the roots are `1` and `-2`,
-- so mean wealth is finite.
example (x₀ : ℝ) {f : ℝ → ℝ}
    (hf : (stationary_density 1 (-1 / 2) 1 x₀ one_pos one_pos).1 f) :
    (∫⁻ w, ENNReal.ofReal w ∂(volume.withDensity fun x => ENNReal.ofReal (f x)).map exp) < ∞ :=
  (wealth_law_and_mean_lt_top_iff 1 (-1 / 2) 1 x₀ one_pos one_pos one_pos
    (by norm_num : (-2 : ℝ) < 0) (by norm_num [gamma]) (by norm_num [gamma]) hf).2.2
    (by norm_num)

-- With `δ = 1/2`, `a₀ = 0` and `b₀ = 1`, `Γ(s) = (s - 1)(s + 1) / 2`: the roots are `1` and `-1`,
-- so mean wealth is infinite.
example (x₀ : ℝ) {f : ℝ → ℝ}
    (hf : (stationary_density (1 / 2) 0 1 x₀ (by norm_num) one_pos).1 f) :
    ¬ (∫⁻ w, ENNReal.ofReal w ∂(volume.withDensity fun x => ENNReal.ofReal (f x)).map exp) < ∞ :=
  fun h => absurd ((wealth_law_and_mean_lt_top_iff (1 / 2) 0 1 x₀ (by norm_num) one_pos one_pos
    (by norm_num : (-1 : ℝ) < 0) (by norm_num [gamma]) (by norm_num [gamma]) hf).2.1 h)
    (by norm_num)

-- The hypothesis on `f` can be met: a stationary density exists.
example : ∃ f : ℝ → ℝ, (stationary_density 1 (-1 / 2) 1 0 one_pos one_pos).1 f := by
  obtain ⟨_, _, -, -, -, -, -, -, h⟩ :=
    exists_roots_and_stationary_density_iff 1 (-1 / 2) 1 0 one_pos one_pos
  exact ⟨_, (h _).2 rfl⟩

end DomainsTest.Economics.Inequality.DoubleParetoWealth
