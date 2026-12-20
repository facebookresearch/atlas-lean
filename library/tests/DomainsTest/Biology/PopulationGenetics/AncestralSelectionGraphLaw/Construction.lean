/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.AncestralSelectionGraphLaw.Theorem

/-!
# Tests for the construction of the ancestral selection graph stream

The jump chain driven by explicit selectors, its event kinds and states, its holding times and
event times, and the drift level.
-/

namespace DomainsTest.Biology.PopulationGenetics.AncestralSelectionGraphLaw

open Domains.Biology.PopulationGenetics.AncestralSelectionGraph
open scoped NNReal

-- Selectors that always coalesce lines `0` and `1`, then branch line `2`.
private def F₀ : ℕ → ASGSelector := fun j _ => if j = 0 then .coalesce 0 1 else .branch 2

-- From two lines `{0, 1}`, the first event coalesces them into the fresh line `2`.
example : asgChainState 2 F₀ 1 = ⟨{2}, 3⟩ := by
  decide

-- The second event branches line `2` into the fresh lines `3` and `4`.
example : asgChainState 2 F₀ 2 = ⟨{3, 4}, 5⟩ := by
  simp [asgChainState, asgUpdate, F₀, asgInitial]
  decide

-- The kinds of the first two events.
example : asgChainKind 2 F₀ 0 = .coalesce 0 1 ∧ asgChainKind 2 F₀ 1 = .branch 2 := by
  decide

-- The third event addresses the absent line `2` and leaves the state unchanged.
example : asgChainState 2 F₀ 3 = asgChainState 2 F₀ 2 := by
  decide

-- With a single line and no selection or mutation the graph is frozen: the holding time is the
-- clock itself (rate `1`).
example (E : ℕ → ℝ) :
    asgChainHolding 0 0 1 (fun _ _ => .idle, E) 0 = (E 0).toNNReal := by
  simp [asgChainHolding, asgChainState, asgStepRate, asgFrozen, asgTotalRate, asgInitial]

-- With two lines and no selection or mutation, one pair coalesces at rate `1`.
example (E : ℕ → ℝ) :
    asgChainHolding 0 0 2 (fun _ _ => .idle, E) 0 = (E 0).toNNReal := by
  simp [asgChainHolding, asgChainState, asgStepRate, asgFrozen, asgTotalRate, asgInitial]

-- With three lines and no selection or mutation, three pairs coalesce at rate `1` each.
example (E : ℕ → ℝ) :
    asgChainHolding 0 0 3 (fun _ _ => .idle, E) 0 = (E 0 / 3).toNNReal := by
  simp [asgChainHolding, asgChainState, asgStepRate, asgFrozen, asgTotalRate, asgInitial]

-- The event times are the partial sums of the holding times.
example (σ ϑ : ℝ≥0) (n : ℕ) (ω : ASGInput) :
    asgChainTime σ ϑ n ω 1 = asgChainHolding σ ϑ n ω 0 + asgChainHolding σ ϑ n ω 1 := by
  simp [asgChainTime, Finset.sum_range_succ]

-- The drift level is at least `2`, and is `5` for `σ = 1`, `ϑ = 0`.
example (σ ϑ : ℝ≥0) : 2 ≤ asgDriftLevel σ ϑ := le_max_left _ _

example : asgDriftLevel 1 0 = 5 := by
  norm_num [asgDriftLevel]

end DomainsTest.Biology.PopulationGenetics.AncestralSelectionGraphLaw
