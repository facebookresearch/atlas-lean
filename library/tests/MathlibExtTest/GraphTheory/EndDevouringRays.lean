/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.EndDevouringRays
import Mathlib.Data.Set.Finite.Lattice

/-! # End-devouring rays on the complete graph on pairs of natural numbers -/

open Set MathlibExt.GraphTheory.EndDevouringRaysOpenGardenProblem735Wanted

namespace MathlibExtTest.GraphTheory.EndDevouringRays

private abbrev G : SimpleGraph (ℕ × ℕ) := ⊤

private def column (n : ℕ) := (n, 0)

private theorem inEnd {s : ℕ → ℕ × ℕ} (hs : Function.Injective s) : IsEndRay G column s := by
  refine ⟨⟨hs, fun i => (SimpleGraph.top_adj _ _).mpr (hs.ne (Nat.ne_of_lt (by omega)))⟩, ?_⟩
  intro S
  have hc : Function.Injective column := fun _ _ h => congrArg Prod.fst h
  obtain ⟨m, hm⟩ := (S.finite_toSet.preimage hc.injOn).bddAbove
  obtain ⟨n, hn⟩ := (S.finite_toSet.preimage hs.injOn).bddAbove
  have hm' (i) (hi : m + 1 ≤ i) : column i ∉ S := fun h => hi.not_gt (Nat.lt_succ_of_le (hm h))
  have hn' (i) (hi : n + 1 ≤ i) : s i ∉ S := fun h => hi.not_gt (Nat.lt_succ_of_le (hn h))
  refine ⟨_, _, hm', hn', ?_⟩
  by_cases h : column (m + 1) = s (n + 1)
  · rw [h]
  · exact .single ⟨hm' _ le_rfl, hn' _ le_rfl, (SimpleGraph.top_adj _ _).mpr h⟩

-- The rows starting in column one miss all of column zero. The theorem must
-- produce a different family, while still using precisely the prescribed starts.
private def row (i n : ℕ) := (i, n + 1)

example : ¬Devours G column (range row) ∧
    ∃ R', (∀ s ∈ R', IsEndRay G column s) ∧ PairwiseDisjointRays R' ∧ Devours G column R' ∧
      (fun s => s 0) '' R' = (fun s => s 0) '' range row := by
  have hc := inEnd (s := column) (fun _ _ h => congrArg Prod.fst h)
  constructor
  · intro hd
    obtain ⟨_, ⟨i, rfl⟩, k, j, h⟩ := hd column hc
    exact Nat.succ_ne_zero j (congrArg Prod.snd h.symm)
  refine endDevouringRays_holds _ G column hc.1 ?_ (range row) ?_ ?_ ?_
  · let full (i n : ℕ) := (i, n)
    refine ⟨range full, countable_range _, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact inEnd fun _ _ h => congrArg Prod.snd h
    · intro s _
      exact ⟨full (s 0).1, mem_range_self _, 0, (s 0).2, rfl⟩
  · exact infinite_range_of_injective (fun _ _ h => congrArg Prod.fst (congrFun h 0))
  · rintro _ ⟨i, rfl⟩
    exact inEnd fun _ _ h => Nat.succ.inj (congrArg Prod.snd h)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    rw [disjoint_left]
    rintro _ ⟨k, rfl⟩ ⟨l, h⟩
    exact hij (congrArg row (congrArg Prod.fst h.symm))

end MathlibExtTest.GraphTheory.EndDevouringRays
