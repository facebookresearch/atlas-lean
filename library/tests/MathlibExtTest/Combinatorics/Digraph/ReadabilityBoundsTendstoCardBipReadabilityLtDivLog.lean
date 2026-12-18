/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Digraph.ReadabilityBoundsTendstoCardBipReadabilityLtDivLog

/-!
# Quantitative consequences of the bipartite readability bound

For every positive fraction, eventually fewer than that fraction of balanced bipartite
relations have readability below the logarithmic threshold.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 4.1 (proof in Section 4.1 and Appendix A.4).
-/

namespace MathlibExtTest.Combinatorics.Digraph.ReadabilityBoundsTendstoCardBipReadabilityLtDivLog

open Filter Topology MathlibExt.Combinatorics.Digraph.OverlapReadability

example : ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    (Nat.card {G : Fin n → Fin n → Prop //
      (bipReadability G : ℝ) < c * n / Real.log n} : ℝ) < ε * 2 ^ (n ^ 2) := by
  obtain ⟨c, hc, ht⟩ := tendsto_card_bipReadability_lt_div_log
  refine ⟨c, hc, fun ε hε => ?_⟩
  have h := ht.eventually_lt_const hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨N, fun n hn => ?_⟩
  exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ (n ^ 2))).mp (hN n hn)

end MathlibExtTest.Combinatorics.Digraph.ReadabilityBoundsTendstoCardBipReadabilityLtDivLog
