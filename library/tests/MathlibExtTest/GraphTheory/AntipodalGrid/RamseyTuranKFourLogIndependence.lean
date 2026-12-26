/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.AntipodalGrid.RamseyTuranKFourLogIndependence

open MathlibExt.GraphTheory.RamseyTuranKFourErdosProblem615Wanted

-- Extract arbitrarily large witnesses, retaining the weak edge and strict independence bounds.
example {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ n ≥ N, ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
      (1 / 8 - c) * (n : ℝ) ^ 2 ≤ G.edgeSet.ncard ∧ G.indepNum < (n : ℝ) / Real.log n := by
  by_contra h
  apply ramseyTuranKFourLogIndependence_refuted
  refine ⟨c, hc, Filter.eventually_atTop.2 ⟨N, fun n hn G he => ?_⟩⟩
  by_cases hf : G.CliqueFree 4
  · exact .inr (le_of_not_gt fun hi => h ⟨n, hn, G, hf, he, hi⟩)
  · exact .inl hf
