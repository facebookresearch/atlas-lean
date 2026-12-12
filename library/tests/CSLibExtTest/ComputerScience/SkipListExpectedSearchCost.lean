/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.SkipListExpectedSearchCost

/-!
# Expected skip-list search tests

Concrete three-key searches cover a successful query, an absent query with a nonempty window,
and an absent query with an empty window. A corollary applies
`Cslib.Algorithms.Lean.SkipList.expected_search_navigation_cost` to the three ordered keys
and bounds the cost including the final equality test under its geometric-height hypotheses.

## Fixtures

- `CSLibExtTest.ComputerScience.SkipListExpectedSearchCost.keys`.
- `CSLibExtTest.ComputerScience.SkipListExpectedSearchCost.heights`.
- `CSLibExtTest.ComputerScience.SkipListExpectedSearchCost.fixture`.

## Main results

- `CSLibExtTest.ComputerScience.SkipListExpectedSearchCost.present_query`.
- `CSLibExtTest.ComputerScience.SkipListExpectedSearchCost.absent_inside`.
- `CSLibExtTest.ComputerScience.SkipListExpectedSearchCost.absent_above`.
- `CSLibExtTest.ComputerScience.SkipListExpectedSearchCost.expected_equality_cost`.

Source: W. Pugh, *Skip Lists: A Probabilistic Alternative to Balanced Trees*, Communications
of the ACM 33(6):668–676, 1990, Figure 2, “Analysis of Expected Search Cost” and
“Number of Comparisons”, DOI: 10.1145/78973.78977.
-/

set_option autoImplicit false

open scoped ENNReal
open Cslib.Algorithms.Lean.SkipList

namespace CSLibExtTest.ComputerScience.SkipListExpectedSearchCost

private def keys : List (ℕ × ℕ) := [(2, 20), (5, 50), (9, 90)]

private def heights (i : Fin keys.length) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 3
  | _ => 2

private def fixture : Cslib.Algorithms.Lean.SkipList ℕ ℕ := withSearchHeights keys heights

private theorem present_query :
    fixture.Valid ∧ fixture.abstraction = keys ∧
      (searchWithEquality 5 fixture).ret = some 50 ∧
      (searchWithEquality 5 fixture).ret = lookup 5 fixture ∧
      (searchNavigation 5 fixture).time = 3 ∧
      (searchWithEquality 5 fixture).time = 4 := by
  unfold Cslib.Algorithms.Lean.SkipList.Valid
  decide

private theorem absent_inside :
    (searchNavigation 7 fixture).ret = [⟨9, 90, 2⟩] ∧
      (searchWithEquality 7 fixture).ret = none ∧
      (searchWithEquality 7 fixture).ret = lookup 7 fixture ∧
      (searchNavigation 7 fixture).time = 3 ∧
      (searchWithEquality 7 fixture).time = 4 := by decide

private theorem absent_above :
    (searchNavigation 10 fixture).ret = [] ∧
      (searchWithEquality 10 fixture).ret = none ∧
      (searchWithEquality 10 fixture).ret = lookup 10 fixture ∧
      (searchNavigation 10 fixture).time = 4 ∧
      (searchWithEquality 10 fixture).time = 4 := by decide

private theorem expected_equality_cost
    (dist : PMF (Fin keys.length → ℕ))
    (positive : ∀ hs ∈ dist.support, ∀ j, 0 < hs j)
    (independent : ProbabilityTheory.iIndepFun (fun j hs => hs j) dist.toMeasure)
    (geometric : ∀ (j : Fin keys.length) (i : ℕ), 1 ≤ i →
      dist.toMeasure {hs | i ≤ hs j} = ((2 : ℝ≥0∞)⁻¹) ^ (i - 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ query : ℕ,
      Cslib.Algorithms.Lean.TimeM.expectedTime (fun hs => searchWithEquality query
        (withSearchHeights keys hs)) dist ≤ ENNReal.ofReal (C * Real.log 4) + 1 ∧
      ∀ hs ∈ dist.support,
        (searchWithEquality query (withSearchHeights keys hs)).ret = keys.lookup query := by
  obtain ⟨C, hC, h⟩ := expected_search_navigation_cost (α := ℕ) (β := ℕ)
  refine ⟨C, hC, fun query => ?_⟩
  have hq := h keys (by decide) (by decide) dist positive independent geometric query
  constructor
  · have hlen : (keys.length : ℝ) + 1 = 4 := by norm_num [keys]
    simpa only [hlen] using hq.2.2.trans (add_le_add hq.2.1 le_rfl)
  · intro hs member
    rw [(hq.1 hs member).2.2, lookup_eq_abstraction, (hq.1 hs member).2.1]

end CSLibExtTest.ComputerScience.SkipListExpectedSearchCost
