/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Clique
import MathlibExt.GraphTheory.RamseyFourCubicLowerBound

/-!
# The cubic lower bound for `R(4, k)`

The bound yields graphs without `K₄` and without large independent sets, and it exceeds every
power `k ^ a` with `a < 3`.
-/

namespace MathlibExtTest.GraphTheory.RamseyFourCubicLowerBound

open Filter MathlibExt.GraphTheory.RamseyFourCubicErdosProblem166Wanted

-- Below the bound there are graphs with no `K₄` and no independent set of size `k`.
private theorem exists_graph : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
    (n : ℝ) < c * k ^ 3 / Real.log k ^ C →
      ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧ Gᶜ.CliqueFree k := by
  obtain ⟨c, C, hc, hC, h⟩ := ramseyFourCubicLowerBound_holds
  refine ⟨c, C, hc, hC, h.mono fun k hk n hn => ?_⟩
  have hn : n < SimpleGraph.graphRamsey 4 k := by exact_mod_cast hn.trans_le hk
  have h : ¬ SimpleGraph.classicalRamsey 4 k n := Nat.notMem_of_lt_sInf hn
  simpa only [SimpleGraph.classicalRamsey, not_forall, not_or,
    ← SimpleGraph.not_cliqueFree_iff_top_isContained, not_not] using h

-- The power of the logarithm is negligible against any power of `k`.
private theorem rpow_le {a : ℝ} (ha : a < 3) :
    ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ a ≤ SimpleGraph.graphRamsey 4 k := by
  obtain ⟨c, C, hc, -, h⟩ := ramseyFourCubicLowerBound_holds
  filter_upwards [h, eventually_gt_atTop 1, tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop C (sub_pos.2 ha)).bound hc)] with k hk hk₁ hlog
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk₁.le
  have hL : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk₁)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hlog
  refine le_trans ?_ hk
  rw [le_div_iff₀ (by positivity)]
  calc (k : ℝ) ^ a * Real.log k ^ C ≤ k ^ a * (c * k ^ (3 - a)) := by gcongr
    _ = c * k ^ 3 := by
      rw [mul_left_comm, ← Real.rpow_add hk₀, add_sub_cancel, Real.rpow_ofNat]

-- At `k = 1` the logarithm is zero, and so is the quotient.
example (c : ℝ) {C : ℝ} (hC : 0 < C) :
    c * (1 : ℕ) ^ 3 / Real.log (1 : ℕ) ^ C ≤ SimpleGraph.graphRamsey 4 1 := by
  simp [Real.zero_rpow hC.ne']

end MathlibExtTest.GraphTheory.RamseyFourCubicLowerBound
