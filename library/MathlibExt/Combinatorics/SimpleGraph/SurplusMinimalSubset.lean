/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith

/-!
# Minimal positive-surplus sets lie in every maximum-surplus set

For a finite simple graph, write `σ X = #X - #N(X)` for the surplus of a vertex set, where `N(X)` is
the union of the neighbourhoods. If `S₀` has positive surplus but every proper subset has
nonpositive surplus, then `S₀` is contained in every set `A` of maximum surplus.

The surplus is supermodular (`#N(X ∪ Y) + #N(X ∩ Y) ≤ #N(X) + #N(Y)`), so if `S₀ ⊄ A` then
`A ∪ S₀` would have larger surplus than `A`.

## Main results

* `SimpleGraph.subset_of_surplus_pos_of_isMax`
-/

@[expose] public section

namespace SimpleGraph

/-- If `S₀` has positive surplus `#S₀ - #N(S₀)`, every proper subset of `S₀` has nonpositive
surplus, and `A` maximises the surplus, then `S₀ ⊆ A`. -/
theorem subset_of_surplus_pos_of_isMax {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A S₀ : Finset V)
    (hS₀_pos : (S₀.card : ℤ) - ((S₀.biUnion (fun v => G.neighborFinset v)).card : ℤ) > 0)
    (hS₀_min : ∀ T : Finset V, T ⊂ S₀ →
      (T.card : ℤ) - ((T.biUnion (fun v => G.neighborFinset v)).card : ℤ) ≤ 0)
    (hA_max : ∀ X : Finset V,
      (X.card : ℤ) - ((X.biUnion (fun v => G.neighborFinset v)).card : ℤ) ≤
      (A.card : ℤ) - ((A.biUnion (fun v => G.neighborFinset v)).card : ℤ)) :
    S₀ ⊆ A := by
  by_contra h_not_sub
  rw [Finset.not_subset] at h_not_sub
  obtain ⟨x, hxS, hxA⟩ := h_not_sub
  have h_ssubset : A ∩ S₀ ⊂ S₀ := by
    constructor
    · exact Finset.inter_subset_right
    · intro h
      have : x ∈ A ∩ S₀ := h hxS
      exact hxA (Finset.mem_inter.mp this).1
  have h_min := hS₀_min (A ∩ S₀) h_ssubset
  have h_max := hA_max (A ∪ S₀)
  have h_card_eq : (A ∪ S₀).card + (A ∩ S₀).card = A.card + S₀.card :=
    Finset.card_union_add_card_inter A S₀
  have h_biUnion_union : (A ∪ S₀).biUnion (fun v => G.neighborFinset v) =
      A.biUnion (fun v => G.neighborFinset v) ∪ S₀.biUnion (fun v => G.neighborFinset v) := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨a, ha | ha, hya⟩
      · left; exact ⟨a, ha, hya⟩
      · right; exact ⟨a, ha, hya⟩
    · rintro (⟨a, ha, hya⟩ | ⟨a, ha, hya⟩)
      · exact ⟨a, Or.inl ha, hya⟩
      · exact ⟨a, Or.inr ha, hya⟩
  have h_biUnion_inter_sub : (A ∩ S₀).biUnion (fun v => G.neighborFinset v) ⊆
      A.biUnion (fun v => G.neighborFinset v) ∩ S₀.biUnion (fun v => G.neighborFinset v) := by
    intro y hy
    simp only [Finset.mem_biUnion, Finset.mem_inter] at hy ⊢
    obtain ⟨a, ha_mem, hya⟩ := hy
    exact ⟨⟨a, ha_mem.1, hya⟩, ⟨a, ha_mem.2, hya⟩⟩
  have h_card_inter_le := Finset.card_le_card h_biUnion_inter_sub
  have h_card_union_inter :
    (A.biUnion (fun v => G.neighborFinset v) ∪ S₀.biUnion (fun v => G.neighborFinset v)).card +
    (A.biUnion (fun v => G.neighborFinset v) ∩ S₀.biUnion (fun v => G.neighborFinset v)).card =
    (A.biUnion (fun v => G.neighborFinset v)).card +
      (S₀.biUnion (fun v => G.neighborFinset v)).card :=
    Finset.card_union_add_card_inter _ _
  have h_biUnion_union_card :
    ((A ∪ S₀).biUnion (fun v => G.neighborFinset v)).card =
    (A.biUnion (fun v => G.neighborFinset v) ∪ S₀.biUnion (fun v => G.neighborFinset v)).card := by
    rw [h_biUnion_union]
  linarith

end SimpleGraph
