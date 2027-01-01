/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A modular relation for weighted proper colorings

Adjoining either or both of two incident edges gives a four-term identity when the other
endpoints are already adjacent. The palette is finite; the coloring weights are arbitrary.

## References

* [M. Guay-Paquet, *A modular relation for the chromatic symmetric functions of (3+1)-free
  posets* (Proposition 3.1)][guayPaquet2013modular].
-/

namespace SimpleGraph

variable {V K A : Type*}

open Classical in
/-- The sum of `w` over the proper `K`-colorings of `G`, for a finite vertex set and palette. -/
@[expose] public noncomputable def properColoringWeightSum [Fintype V] [Fintype K] [AddCommMonoid A]
    (G : SimpleGraph V) (w : (V → K) → A) : A :=
  ∑ k ∈ Finset.univ.filter (fun k : V → K => ∀ u v, G.Adj u v → k u ≠ k v), w k

private theorem proper_sup_edge_iff {G : SimpleGraph V} {k : V → K} {x y : V} (hxy : x ≠ y) :
    (∀ u v, (G ⊔ edge x y).Adj u v → k u ≠ k v) ↔
      (∀ u v, G.Adj u v → k u ≠ k v) ∧ k x ≠ k y := by
  constructor
  · intro h
    exact ⟨fun u v huv => h u v (.inl huv), h x y (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl, rfl⟩, hxy⟩))⟩
  · rintro ⟨hg, h⟩ u v (huv | huv)
    · exact hg u v huv
    · obtain ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩ := (edge_adj ..).mp huv
      · exact h
      · exact h.symm

/-- For finite vertices and colors, if `x` and `z` are adjacent and both differ from `y`,
the sums of coloring weights for `G` and for `G` with both `xy` and `zy` adjoined add up to
the corresponding sums for the two single-edge additions. -/
public theorem properColoringWeightSum_modular [Fintype V] [Fintype K] [AddCommMonoid A]
    (G : SimpleGraph V) {x y z : V} (hxz : G.Adj x z) (hxy : x ≠ y) (hzy : z ≠ y)
    (w : (V → K) → A) :
    G.properColoringWeightSum w + ((G ⊔ edge x y) ⊔ edge z y).properColoringWeightSum w =
      (G ⊔ edge x y).properColoringWeightSum w + (G ⊔ edge z y).properColoringWeightSum w := by
  classical
  simp only [properColoringWeightSum, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [proper_sup_edge_iff (k := k) hzy, proper_sup_edge_iff (k := k) hxy]
  by_cases hp : ∀ u v, G.Adj u v → k u ≠ k v
  · have hxk := hp x z hxz
    by_cases h₁ : k x = k y <;> by_cases h₂ : k z = k y <;> simp_all
  · simp [hp]

end SimpleGraph
