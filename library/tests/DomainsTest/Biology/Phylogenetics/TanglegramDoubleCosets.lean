/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.TanglegramDoubleCosets
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Option

/-! # Tests for tanglegram classification -/

@[expose] public section

namespace Phylogenetics.Tanglegram.Tests

private abbrev edge := SimpleGraph.completeGraph (Fin 2)

private theorem edge_degree : ∀ i : Fin 2, edge.degree i = 1 := by decide

private def twoLeafTree : MarkedTree 2 false where
  V := Fin 2
  G := edge
  isTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨SimpleGraph.connected_top, ?_⟩
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
    decide
  label :=
    { toFun := fun i => ⟨i, (SimpleGraph.ncard_neighborSet _ _).trans (edge_degree i)⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  root := Fin.elim0

-- Both permutations of the two leaves extend to actual graph automorphisms.
private theorem edge_aut (p : Equiv.Perm (Fin 2)) : p ∈ leafAut twoLeafTree :=
  ⟨SimpleGraph.Iso.completeGraph p, fun _ => rfl, fun j => Fin.elim0 j⟩

example : Isomorphic twoLeafTree twoLeafTree 1 (Equiv.swap 0 1) :=
  ⟨1, (leafAut twoLeafTree).one_mem, _, edge_aut (Equiv.swap 0 1), by simp⟩

-- A nonbinary tree: the center has degree four and every permutation of the four rays extends.
private abbrev star := SimpleGraph.starGraph (none : Option (Fin 4))

private theorem star_leaf (i : Fin 4) : (star.neighborSet (some i)).ncard = 1 := by
  rw [SimpleGraph.ncard_neighborSet]
  exact SimpleGraph.degree_starGraph_of_ne_center (by simp)

private theorem star_center : (star.neighborSet none).ncard = 4 := by
  calc (star.neighborSet none).ncard = Fintype.card (Option (Fin 4)) - 1 := by
         rw [SimpleGraph.ncard_neighborSet, SimpleGraph.degree_starGraph_center]
       _ = 4 := by decide

private noncomputable def fourLeafStar : MarkedTree 4 false where
  V := Option (Fin 4)
  G := star
  isTree := SimpleGraph.isTree_starGraph _
  label := Equiv.ofBijective (fun i => ⟨some i, star_leaf i⟩) (by
    constructor
    · intro i j e
      exact Option.some.inj (congrArg Subtype.val e)
    · rintro ⟨v, hv⟩
      cases v with
      | none => rw [star_center] at hv; contradiction
      | some i => exact ⟨i, rfl⟩)
  root := Fin.elim0

private def starAut (p : Equiv.Perm (Fin 4)) : star ≃g star where
  toEquiv := p.optionCongr
  map_rel_iff' := by
    intro a b
    cases a <;> cases b <;> simp [star, SimpleGraph.starGraph_adj, Equiv.optionCongr]

private theorem star_leafAut : leafAut fourLeafStar = ⊤ := by
  apply top_unique
  intro p _
  exact ⟨starAut p, fun _ => rfl, fun j => Fin.elim0 j⟩

example : Nat.card (leafAut fourLeafStar) = 24 := by
  calc Nat.card (leafAut fourLeafStar) = (Fintype.card (Fin 4)).factorial := by
         rw [star_leafAut, Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm]
       _ = 24 := by decide

-- The bijection takes a quotient representative to the double coset of the same matching.
example {n : ℕ} {r : Bool} (T S : MarkedTree n r) (w : Equiv.Perm (Fin n)) :
    orderedClassesEquivDoubleCosets T S (Quot.mk _ w) = DoubleCoset.mk (leafAut S) (leafAut T) w :=
  rfl

-- Reversing the presentation works on *every* pair; only returning to one orientation can require
-- an isomorphism between the trees.
example {n : ℕ} {r : Bool} (T S : MarkedTree n r) (w : Equiv.Perm (Fin n)) :
    UnorderedIsoBetween S T T S w⁻¹ w := by
  simpa only [inv_inv] using unorderedIsoBetween_swap S T w⁻¹

example {n : ℕ} {r : Bool} (T S : MarkedTree n r) (hne : ∀ p, ¬Induces T S p)
    (w v : Equiv.Perm (Fin n)) : UnorderedIsomorphic T S w v ↔ Isomorphic T S w v := by
  rw [unorderedIsomorphic_iff, isomorphic_iff_mem_doubleCoset]
  exact or_iff_left fun ⟨p, hp, _⟩ => hne p hp

end Phylogenetics.Tanglegram.Tests
