/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.AddStar
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# Linear forests: criteria and the component sum
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset SimpleGraph

/-- A graph is acyclic if adjacent vertices have different ranks and each vertex has at most one
neighbour of larger rank. -/
theorem isAcyclic_of_rank {V : Type*} {L : SimpleGraph V} (ρ : V → ℕ)
    (hne : ∀ x y, L.Adj x y → ρ x ≠ ρ y)
    (h : ∀ x y z, L.Adj x y → L.Adj x z → ρ x < ρ y → ρ x < ρ z → y = z) : L.IsAcyclic := by
  classical
  intro v c hc
  obtain ⟨u, hu, hmin⟩ := c.support.toFinset.exists_min_image ρ ⟨v, by simp⟩
  rw [List.mem_toFinset] at hu
  let c' := c.rotate u hu
  have hc' : c'.IsCycle := hc.rotate hu
  have hsup : ∀ w ∈ c'.support, ρ u ≤ ρ w := by
    intro w hw
    exact hmin w (List.mem_toFinset.mpr ((c.mem_support_rotate_iff u hu).mp hw))
  have h1 : L.Adj u c'.snd := c'.adj_snd hc'.not_nil
  have h2 : L.Adj u c'.penultimate := (c'.adj_penultimate hc'.not_nil).symm
  have h3 : ρ u < ρ c'.snd := lt_of_le_of_ne (hsup _ (c'.snd_mem_support_of_mem_edges
    (by simpa using c'.mk_start_snd_mem_edges hc'.not_nil))) (hne _ _ h1)
  have h4 : ρ u < ρ c'.penultimate := lt_of_le_of_ne (hsup _ (c'.fst_mem_support_of_mem_edges
    (c'.mk_penultimate_end_mem_edges hc'.not_nil)))
    (hne _ _ h2)
  exact hc'.snd_ne_penultimate (h u _ _ h1 h2 h3 h4)

open Classical in
/-- In a finite forest, the sum of `2 - dg L y` over the component of any vertex equals two. -/
theorem sum_component_of_isAcyclic {V : Type*} [Fintype V] {L : SimpleGraph V}
    (hL : L.IsAcyclic) (x : V) : ∑ y with L.Reachable x y, (2 - dg L y) = 2 := by
  let K := L.connectedComponentMk x
  have hT := hL.isTree_connectedComponent K
  have hmem (y : V) : y ∈ K.supp ↔ L.Reachable x y := by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have hcard := hT.card_edgeFinset
  have hsum := K.toSimpleGraph.sum_degrees_eq_twice_card_edges
  have hdeg (y : K) : (K.toSimpleGraph.degree y : ℤ) = dg L y := by
    unfold dg
    rw [← card_neighborFinset_eq_degree]
    norm_cast
    refine card_bij (fun z _ => (z : V)) ?_ (fun a _ b _ h => Subtype.ext h) ?_
    · intro z hz
      rw [mem_neighborFinset] at hz
      have hz' : L.Adj (y : V) (z : V) := hz
      simpa using hz'
    · intro z hz
      have hz' : L.Adj y z := by simpa using hz
      refine ⟨⟨z, ?_⟩, ?_, rfl⟩
      · exact (hmem z).mpr (((hmem y).mp y.2).trans hz'.reachable)
      · rw [mem_neighborFinset]; exact hz'
  have h1 : ∑ y with L.Reachable x y, (2 - dg L y) = ∑ y : K, (2 - dg L (y : V)) := by
    symm
    refine sum_bij (fun y _ => (y : V)) ?_ (fun a _ b _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
    · intro y _
      simpa using (hmem y).mp y.2
    · intro y hy
      exact ⟨⟨y, (hmem y).mpr (by simpa using hy)⟩, mem_univ _, rfl⟩
  rw [h1, sum_sub_distrib, ← sum_congr rfl fun y _ => hdeg y, ← Nat.cast_sum, hsum]
  simp only [sum_const, card_univ]
  push_cast
  have h2 : (#K.toSimpleGraph.edgeFinset : ℤ) + 1 = Fintype.card K := by exact_mod_cast hcard
  simp only [nsmul_eq_mul]
  linarith

end MathlibExt.GraphTheory.HamiltonCyclePacking
