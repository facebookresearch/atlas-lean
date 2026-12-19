/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.AsymptoticallyOptimalMinimizers

/-!
# Tests for the universal-set and minimizer-density theorem

Instances of `universalSets_minimizerDensity` over the binary alphabet with window size `2`: the
trivial lower bound `1 / 2` for every local scheme with `k = 1`, the bound `β_2(D_{3,2}) ≥ 4`,
and universal sets of binary words whose relative size tends to `1 / 2`.
-/

namespace DomainsTest.Biology.ComputationalBiology.AsymptoticallyOptimalMinimizers

open Filter Topology
open MetaMathlibExt.Words Domains.Biology.ComputationalBiology.ModMinimizer
  Domains.Biology.ComputationalBiology.UniversalSetMinimizers
  Domains.Biology.ComputationalBiology.AsymptoticallyOptimalMinimizers

@[expose] public section

theorem card_bool_ge : 2 ≤ Fintype.card Bool := by simp

example (f : (Fin (2 + 1 - 1) → Bool) → Fin 2) (d : ℝ) (hd : HasDensity f d) : 1 / 2 ≤ d := by
  have h := ((universalSets_minimizerDensity card_bool_ge two_pos).1 1 f d hd).1
  simpa using h

example : (4 : ℝ) ≤ minUniversalSize Bool 2 3 := by
  have h := (universalSets_minimizerDensity card_bool_ge two_pos).2.2.1 3
  norm_num at h
  exact_mod_cast h

example : ∃ U : ∀ k, Finset (Fin k → Bool), (∀ k, IsUniversalSet 2 (U k)) ∧
    Tendsto (fun k => ((U k).card : ℝ) / 2 ^ k) atTop (𝓝 (1 / 2)) := by
  obtain ⟨U, -, -, hU, -, -, -, hlim, -⟩ :=
    (universalSets_minimizerDensity card_bool_ge two_pos).2.2.2
  refine ⟨U, hU, ?_⟩
  simpa using hlim

end

end DomainsTest.Biology.ComputationalBiology.AsymptoticallyOptimalMinimizers
