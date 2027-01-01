/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Sym2

/-!
# Balance of internal edges on a spanning cycle

The starts and the ends of the cycle steps count each side equally often. If the larger side
has only as many available internal edges as its excess, no step stays inside the other side.
-/

namespace SimpleGraph.Walk
open Finset

private theorem preimage_count {V : Type*} [Fintype V]
    [DecidableEq V] {k : ℕ}
    (hk : k = Fintype.card V) (f : ℕ → V) (hinj : Set.InjOn f ↑(range k)) (A : Finset V) :
    ((range k).filter (fun i ↦ f i ∈ A)).card = A.card := by
  have he : (range k).image f = univ :=
    eq_univ_of_card _ (by rw [card_image_of_injOn hinj, card_range, hk])
  have him : ((range k).filter (fun i ↦ f i ∈ A)).image f = A := by
    ext v
    constructor
    · rintro hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hi).2
    · intro hv
      obtain ⟨i, hi, eq⟩ := mem_image.mp (he.symm ▸ mem_univ v)
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, eq.symm ▸ hv⟩, eq⟩
  exact (card_image_of_injOn (hinj.mono (filter_subset ..))).symm.trans (congrArg Finset.card him)

/-- If a spanning cycle can use at most `|A|-|Aᶜ|` different edges inside `A`, where `A` is
the larger side, then no two consecutive vertices of the cycle both lie outside `A`. -/
public theorem IsHamiltonianCycle.every_step_meets_larger_side {V : Type*} [Fintype V]
    [DecidableEq V]
    {G : SimpleGraph V} {v : V} {c : G.Walk v v} (hc : c.IsHamiltonianCycle)
    (A : Finset V) (F : Finset (Finset V)) (hsize : A.card = Aᶜ.card + F.card)
    (hin : ∀ i < c.length, c.getVert i ∈ A → c.getVert (i + 1) ∈ A →
      {c.getVert i, c.getVert (i + 1)} ∈ F) :
    ∀ i < c.length, c.getVert i ∈ A ∨ c.getVert (i + 1) ∈ A := by
  let I := range c.length
  let X := I.filter fun i ↦ c.getVert i ∈ A
  let Y := I.filter fun i ↦ c.getVert (i + 1) ∈ A
  have hx : X.card = A.card := preimage_count hc.length_eq _ (fun i hi j hj eq ↦
    hc.isCycle.getVert_injOn'
    (show i ≤ c.length - 1 by have h := mem_range.mp hi; omega)
    (show j ≤ c.length - 1 by have h := mem_range.mp hj; omega) eq) A
  have hy : Y.card = A.card := by
    apply preimage_count hc.length_eq (fun i ↦ c.getVert (i + 1)) _ A
    intro i hi j hj h
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have he := hc.isCycle.getVert_injOn (show 1 ≤ i + 1 ∧ i + 1 ≤ c.length by omega)
      (show 1 ≤ j + 1 ∧ j + 1 ≤ c.length by omega) h
    omega
  have hcard : (X ∩ Y).card ≤ F.card := by
    let f (i : ℕ) : Finset V := {c.getVert i, c.getVert (i + 1)}
    have hm {i} (hi : i ∈ X ∩ Y) : i < c.length :=
      mem_range.mp (mem_filter.mp (mem_inter.mp hi).1).1
    refine card_le_card_of_injOn f (fun i hi ↦ hin i (hm hi) (mem_filter.mp (mem_inter.mp hi).1).2
      (mem_filter.mp (mem_inter.mp hi).2).2) ?_
    intro i hi j hj he
    have ei : i < c.edges.length := by simpa using hm hi
    have ej : j < c.edges.length := by simpa using hm hj
    have hedge : c.edges[i] = c.edges[j] := by
      apply Sym2.ext
      intro z
      simpa only [← Sym2.mem_toFinset, Walk.getElem_edges, Sym2.toFinset_mk_eq] using
        (show z ∈ f i ↔ z ∈ f j by rw [he])
    exact congrArg Fin.val (List.nodup_iff_injective_get.mp hc.isCycle.isTrail.edges_nodup
      (a₁ := ⟨i, ei⟩) (a₂ := ⟨j, ej⟩) hedge)
  have hsub : X ∪ Y ⊆ I := union_subset (filter_subset ..) (filter_subset ..)
  have hh := card_union_add_card_inter X Y
  have hsum := card_add_card_compl A
  have hI : I.card = Fintype.card V := (card_range _).trans hc.length_eq
  have hall := eq_of_subset_of_card_le hsub (show I.card ≤ (X ∪ Y).card by omega)
  intro i hi
  have hm : i ∈ X ∪ Y := hall.symm ▸ mem_range.mpr hi
  rcases mem_union.mp hm with h | h
  · exact Or.inl (mem_filter.mp h).2
  · exact Or.inr (mem_filter.mp h).2

end SimpleGraph.Walk
