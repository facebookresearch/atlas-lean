/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.PatternUnion
public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.HereditaryStep
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# Clique and independent-set capacity

The product of the two largest homogeneous-set sizes is superadditive when vertex sets are
joined monochromatically. This gives the same square-root gain used for cographs without
changing the ambient vertex type.
-/

namespace MathlibExt.Combinatorics.PureBlocks

open Finset

/-- Largest cardinality of a subset of `S` homogeneous in color `c`. -/
@[expose] public noncomputable def homNumber {V : Type*} (R : V → V → Bool) (c : Bool)
    (S : Finset V) : ℕ := by
  classical
  exact (S.powerset.filter (Hom R c)).sup card

/-- Every homogeneous subset is bounded by the corresponding homogeneous-set number. -/
public theorem le_homNumber {V : Type*} {R : V → V → Bool} {c : Bool} {A S : Finset V}
    (sub : A ⊆ S) (hA : Hom R c A) : A.card ≤ homNumber R c S := by
  classical
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr sub, hA⟩)

/-- The homogeneous-set number is achieved inside every finite set, including the empty set. -/
public theorem attain_homNumber {V : Type*} (R : V → V → Bool) (c : Bool) (S : Finset V) :
    ∃ A ⊆ S, Hom R c A ∧ A.card = homNumber R c S := by
  classical
  let F := S.powerset.filter (Hom R c)
  have hF : ∅ ∈ F := by simp [F, Hom]
  obtain ⟨A, hA, hmax⟩ := exists_max_image F card ⟨_, hF⟩
  obtain ⟨hs, h⟩ := mem_filter.mp hA
  exact ⟨A, mem_powerset.mp hs, h, le_antisymm (le_homNumber (mem_powerset.mp hs) h)
    (Finset.sup_le hmax)⟩

/-- Enlarging the vertex set cannot decrease its maximum homogeneous-set size in either color. -/
public theorem homNumber_mono {V : Type*} {R : V → V → Bool} (c : Bool) {A S : Finset V}
    (sub : A ⊆ S) : homNumber R c A ≤ homNumber R c S := by
  obtain ⟨U, hU, h, e⟩ := attain_homNumber R c A
  exact e ▸ le_homNumber (hU.trans sub) h

/-- The product of clique number and independent-set number of the table induced on `S`. -/
@[expose] public noncomputable def capacity {V : Type*} (R : V → V → Bool) (S : Finset V) : ℕ :=
  homNumber R false S * homNumber R true S

private theorem capacity_color {V : Type*} (R : V → V → Bool) (c : Bool) (S : Finset V) :
    capacity R S = homNumber R c S * homNumber R (!c) S := by cases c <;> simp [capacity, mul_comm]

/-- On a nonempty vertex set, its homogeneous-set number in either color is positive. -/
public theorem homNumber_pos {V : Type*} {R : V → V → Bool} {S : Finset V} (c : Bool)
    (hn : S.Nonempty) : 0 < homNumber R c S := by
  obtain ⟨v, hv⟩ := hn
  have hu := le_homNumber (R := R) (c := c) (singleton_subset_iff.mpr hv) (by simp [Hom])
  rw [card_singleton] at hu
  omega

/-- Every single homogeneous set fits under the product capacity of its ambient set. -/
public theorem card_le_capacity {V : Type*} {R : V → V → Bool} {c : Bool} {A S : Finset V}
    (sub : A ⊆ S) (hom : Hom R c A) : A.card ≤ capacity R S := by
  rcases A.eq_empty_or_nonempty with rfl | hn
  · simp
  rw [capacity_color R c S]
  exact (le_homNumber sub hom).trans (Nat.le_mul_of_pos_right _ (homNumber_pos _ (hn.mono sub)))

/-- Every symmetric table on at least two vertices has product capacity at least two. -/
public theorem two_le_capacity {V : Type*} (R : V → V → Bool) (sym : ∀ x y, R x y = R y x)
    {S : Finset V} (hs : 2 ≤ S.card) : 2 ≤ capacity R S := by
  classical
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp hs
  have h : Hom R (R a b) {a, b} := by simp [Hom, ne, ne.symm, sym b a]
  simpa [ne] using card_le_capacity (insert_subset ha (singleton_subset_iff.mpr hb)) h

private theorem hom_union {V : Type*} [DecidableEq V] {R : V → V → Bool}
    (sym : ∀ x y, R x y = R y x) {c : Bool} {A B : Finset V} (a : Hom R c A) (b : Hom R c B)
    (j : Joined R c A B) : Hom R c (A ∪ B) := by
  intro x hx y hy ne
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact a _ hx _ hy ne
  · exact j.2 _ hx _ hy
  · exact (j.symm sym).2 _ hx _ hy
  · exact b _ hx _ hy ne

private theorem combine {V : Type*} {R : V → V → Bool} (sym : ∀ x y, R x y = R y x)
    {c : Bool} (L : List (Finset V)) (hl : L.Pairwise (Joined R c)) :
    ∃ U : Finset V, (∀ x ∈ U, ∃ A ∈ L, x ∈ A) ∧ Hom R c U ∧
      U.card = (L.map (homNumber R c)).sum := by
  classical
  induction L with
  | nil => exact ⟨∅, by simp, by simp [Hom], rfl⟩
  | cons A L ih =>
    obtain ⟨hA, hl⟩ := List.pairwise_cons.mp hl
    obtain ⟨U, sub, hU, card⟩ := ih hl
    obtain ⟨B, hB, hb, cb⟩ := attain_homNumber R c A
    have j : Joined R c B U := by
      refine ⟨disjoint_left.mpr (fun x hx hy => ?_), fun x hx y hy => ?_⟩
      · obtain ⟨D, hD, hd⟩ := sub x hy
        exact disjoint_left.mp (hA D hD).1 (hB hx) hd
      · obtain ⟨D, hD, hd⟩ := sub y hy
        exact (hA D hD).2 x (hB hx) y hd
    refine ⟨B ∪ U, ?_, hom_union sym hb hU j, by simp [card_union_of_disjoint j.1, cb, card]⟩
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact ⟨A, by simp, hB hx⟩
    · obtain ⟨D, hD, hd⟩ := sub x hx
      exact ⟨D, List.mem_cons_of_mem _ hD, hd⟩

/-- The capacity of the ambient set bounds the sum of the capacities of disjoint blocks with
all cross edges of one color. -/
public theorem sum_capacity_le {V : Type*} {R : V → V → Bool} (sym : ∀ x y, R x y = R y x)
    {S : Finset V} {c : Bool} (L : List (Finset V)) (hl : L.Pairwise (Joined R c))
    (sub : ∀ A ∈ L, A ⊆ S) : (L.map (capacity R)).sum ≤ capacity R S := by
  obtain ⟨U, hU, hu, e⟩ := combine sym L hl
  have hs : U ⊆ S := by
    intro x hx
    obtain ⟨A, hA, ha⟩ := hU _ hx
    exact sub _ hA ha
  have le : (L.map (capacity R)).sum ≤ (L.map (homNumber R c)).sum * homNumber R (!c) S := by
    clear hU e hl
    induction L with
    | nil => simp
    | cons A L ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      rw [capacity_color R c A]
      apply Nat.add_le_add (Nat.mul_le_mul_left _ (homNumber_mono (!c) (sub A (by simp))))
      exact ih fun a ha => sub a (List.mem_cons_of_mem A ha)
  rw [capacity_color R c S]
  exact le.trans (Nat.mul_le_mul_right _ (e ▸ le_homNumber hs hu))

end MathlibExt.Combinatorics.PureBlocks
