/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.LPMatchings

/-! # Small examples of the L & P matching model -/

namespace DomainsTest.Biology.ComputationalBiology.LPMatchings

open Domains.Biology.ComputationalBiology.LPMatchings

private def seed : Finset Arc := {(0, 2), (1, 3)}

private def inflated : Finset Arc := {(0, 4), (1, 3), (2, 5)}

private def leftSide : Finset Arc := {(0, 4), (1, 3)}

private def rightSide : Finset Arc := {(2, 5)}

example : IsLP 2 seed := by
  refine ⟨?_, GeneratesLP.hairpin⟩
  unfold IsComplete seed
  decide

example : inflateEdge seed (0, 2) 1 = inflated := by decide

example : IsLP 3 inflated := by
  refine ⟨?_, ?_⟩
  · unfold IsComplete inflated
    decide
  · have h : GeneratesLP (2 + 1) (inflateEdge seed (0, 2) 1) :=
      GeneratesLP.hairpin.inflate (e := (0, 2)) (by simp) 1
    have hInflate : inflateEdge seed (0, 2) 1 = inflated := by decide
    rw [hInflate] at h
    exact h

example : IsInflatedHairpin inflated leftSide rightSide := by
  unfold IsInflatedHairpin IsLadder Crosses Nests inflated leftSide rightSide
  decide

private theorem sort_eq_of_explicit_list {α : Type*} [LinearOrder α] {s : Finset α}
    {l : List α} (hs : l.toFinset = s) (hn : l.Nodup) (ho : l.Pairwise (· ≤ ·)) :
    s.sort = l := by
  rw [← hs]
  exact (List.toFinset_sort (· ≤ ·) hn).2 ho

example : rightEndpointOwners (leftSide ∪ rightSide) = [1, 0, 2] := by
  have hs : (((leftSide ∪ rightSide).image fun p => toLex (p.2, p.1)).sort) =
      [toLex (3, 1), toLex (4, 0), toLex (5, 2)] := by
    apply sort_eq_of_explicit_list <;> decide
  rw [rightEndpointOwners, hs]
  rfl

example : rearrangeHairpin inflated leftSide rightSide = {(0, 5), (1, 4), (2, 3)} := by
  have hA : (leftEndpoints leftSide).sort = [0, 1] := by
    apply sort_eq_of_explicit_list <;> decide
  have hB : (leftEndpoints rightSide).sort = [2] := by
    apply sort_eq_of_explicit_list <;> decide
  have hr : ((leftSide ∪ rightSide).image Prod.snd).sort = [3, 4, 5] := by
    apply sort_eq_of_explicit_list <;> decide
  simp only [rearrangeHairpin, hA, hB, hr]
  decide

example : insertMatching seed ({(0, 1)} : Finset Arc) 1 1 = {(0, 4), (1, 2), (3, 5)} := by
  decide

example : noncrossingCount 0 = 1 := by
  rw [noncrossingCount_eq_catalan, catalan_zero]

example : noncrossingCount 3 = 5 := by
  rw [noncrossingCount_eq_catalan, catalan_three]

end DomainsTest.Biology.ComputationalBiology.LPMatchings
