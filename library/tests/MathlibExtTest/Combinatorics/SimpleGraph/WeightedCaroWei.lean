/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.WeightedCaroWei

/-!
# Tests for the weighted Caro–Wei bound

* With equal weights the bound is `∑ v, 1 / (G.degree v + 1) ≤ G.indepNum`.
* A single vertex of positive weight gives `1 ≤ G.indepNum`.
* The weights of an independent set `S`, `1` on `S` and `0` elsewhere, make the sum equal to
  `S.card`, so the bound is attained.
-/

namespace MathlibExtTest.Combinatorics.SimpleGraph.WeightedCaroWei

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

-- Test section: equal weights give the Caro–Wei bound.
example : ∑ v, (1 : ℝ) / (G.degree v + 1) ≤ G.indepNum := by
  have h := (G.weightedCaroWei_le_indepNum (p := fun _ ↦ (1 : ℝ)) fun _ ↦ zero_le_one).2
  simpa [Finset.sum_const, G.card_neighborFinset_eq_degree, add_comm] using h

-- Test section: one vertex of positive weight.
example [DecidableEq V] (v : V) : (1 : ℝ) ≤ G.indepNum := by
  have h := (G.weightedCaroWei_le_indepNum (p := fun u ↦ if u = v then (1 : ℝ) else 0)
    fun u ↦ by split_ifs <;> norm_num).2
  have hsum : ∑ u, (if u = v then (1 : ℝ) else 0) /
      ((if u = v then (1 : ℝ) else 0) +
        ∑ w ∈ G.neighborFinset u, (if w = v then (1 : ℝ) else 0)) = 1 := by
    rw [Finset.sum_eq_single v (fun u _ hu ↦ by simp [hu]) (by simp)]
    have : ∑ w ∈ G.neighborFinset v, (if w = v then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun w hw ↦ by
        have hwv : w ≠ v := by
          rintro rfl
          exact G.irrefl ((G.mem_neighborFinset _ _).mp hw)
        simp [hwv]
    simp [this]
  rw [hsum] at h
  exact h

-- Test section: the weights of an independent set attain the bound.
example [DecidableEq V] (S : Finset V) (hS : G.IsIndepSet (S : Set V)) :
    ∑ v, (if v ∈ S then (1 : ℝ) else 0) /
      ((if v ∈ S then (1 : ℝ) else 0) +
        ∑ u ∈ G.neighborFinset v, (if u ∈ S then (1 : ℝ) else 0)) = S.card := by
  have hterm : ∀ v, (if v ∈ S then (1 : ℝ) else 0) /
      ((if v ∈ S then (1 : ℝ) else 0) +
        ∑ u ∈ G.neighborFinset v, (if u ∈ S then (1 : ℝ) else 0)) =
      if v ∈ S then 1 else 0 := by
    intro v
    by_cases hv : v ∈ S
    · have hz : ∑ u ∈ G.neighborFinset v, (if u ∈ S then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by
          have huS : u ∉ S := by
            intro huS
            have hadj := (G.mem_neighborFinset _ _).mp hu
            exact hS (Finset.mem_coe.mpr hv) (Finset.mem_coe.mpr huS) (G.ne_of_adj hadj) hadj
          simp [huS]
      simp [hv, hz]
    · simp [hv]
  rw [Finset.sum_congr rfl fun v _ ↦ hterm v]
  simp

end MathlibExtTest.Combinatorics.SimpleGraph.WeightedCaroWei
