/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.SpanningTreeThresholdOWR12861Problem009CombThresholdLogOverNHolds

/-!
# Spanning comb probability bounds

The two limits give simultaneous probability bounds for every sufficiently large comb.
-/

namespace MathlibExtTest.GraphTheory
namespace SpanningTreeThresholdOWR12861Problem009CombThresholdLogOverNHolds

open Filter
open MathlibExt.GraphTheory.SpanningTreeThresholdOWR12861Problem009Wanted

example : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ K : ℕ, ∀ k ≥ K,
    (SimpleGraph.binomialRandom (Fin (k * k)) (logEdgeProb c (k * k))).real
        {G | (comb k).IsContained G} < 1 / 4 ∧
    3 / 4 < (SimpleGraph.binomialRandom (Fin (k * k)) (logEdgeProb C (k * k))).real
        {G | (comb k).IsContained G} := by
  obtain ⟨c, C, hc, hcC, hlo, hhi⟩ := combThresholdLogOverN_holds
  have hlow := (tendsto_order.mp hlo).2 (1 / 4) (by norm_num)
  have hhigh := (tendsto_order.mp hhi).1 (3 / 4) (by norm_num)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hlow.and hhigh)
  exact ⟨c, C, hc, hcC, K, hK⟩

end SpanningTreeThresholdOWR12861Problem009CombThresholdLogOverNHolds
end MathlibExtTest.GraphTheory
