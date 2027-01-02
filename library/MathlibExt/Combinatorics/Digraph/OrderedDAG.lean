/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Separators and greedy deletion in ordered DAGs

An `OrderedDAG q` gives each vertex of `Fin q` a set of children, each smaller than its parent: a
directed acyclic graph listed in reverse topological order (`OrderedDAG.isAcyclic_toDigraph`).

* Separator. If no vertex of a set `X` has two parents in `X`, so that `X` is a forest, then
  some `J ⊆ X` with `B |J| ≤ |X|` leaves every vertex `t` of `X \ J` with fewer than `B` vertices
  below it inside `X \ J`, `t` itself included (`OrderedDAG.exists_separator`): cut repeatedly a
  lowest vertex with at least `B` vertices below it, together with everything below it.
* Greedy deletion. Let `parentExcess S = ∑_{t ∈ S} (parentCount S t - 1)⁺` count the parents in
  `S` beyond the first, and `shared S` be the set of the vertices of `S` with at least two parents
  in `S`. Deleting from `S`, while possible, a vertex whose deletion lowers `parentExcess` by at
  least two gives a set `H` with `2 |H| + |shared (S \ H)| ≤ parentExcess S`
  (`OrderedDAG.exists_deletion`). In what is left no vertex has three parents, no shared vertex is
  a child of another, and a child of a shared vertex has no other parent
  (`OrderedDAG.Stable.parentCount_le_two`, `OrderedDAG.Stable.notMem_children`,
  `OrderedDAG.Stable.eq_of_mem_children`). For a set `S` closed under children,
  `parentExcess S` plus the number of vertices of `S` with a parent in `S` is the sum of the
  numbers of children of the vertices of `S` (`OrderedDAG.parentExcess_add_card_nonRoots`).
-/

@[expose] public section

open Finset

/-- Children on `Fin q`, each smaller than its parent: a DAG in reverse topological order. -/
structure OrderedDAG (q : ℕ) where
  /-- The children of each vertex. -/
  children : Fin q → Finset (Fin q)
  /-- Every child is smaller than its parent. -/
  children_lt : ∀ t, ∀ s ∈ children t, s < t

namespace OrderedDAG

variable {q : ℕ} (F : OrderedDAG q)

/-- The digraph with an edge from each vertex to each of its children. -/
def toDigraph : Digraph (Fin q) where
  Adj t s := s ∈ F.children t

/-- The digraph of an ordered DAG is acyclic. -/
theorem isAcyclic_toDigraph : F.toDigraph.IsAcyclic := by
  have key : ∀ a b, Relation.TransGen F.toDigraph.Adj a b → b < a := by
    intro a b h
    induction h with
    | single h => exact F.children_lt _ _ h
    | tail _ h ih => exact (F.children_lt _ _ h).trans ih
  exact fun v hv => lt_irrefl v (key v v hv)

/-- The number of vertices of `X` of which `s` is a child. -/
def parentCount (X : Finset (Fin q)) (s : Fin q) : ℕ :=
  (X.filter fun t => s ∈ F.children t).card

section Separator

/-- The vertices reached from `t` going down children inside `X`, `t` itself included if in `X`. -/
def descIn (X : Finset (Fin q)) (t : Fin q) : Finset (Fin q) :=
  if t ∈ X then insert t ((F.children t).attach.biUnion fun s => descIn X s.1) else ∅
termination_by t.val
decreasing_by exact F.children_lt t _ s.2

/-- `s ∈ descIn X t` iff `t ∈ X` and either `s = t` or `s ∈ descIn X c` for a child `c` of `t`. -/
theorem mem_descIn {X : Finset (Fin q)} {s t : Fin q} :
    s ∈ F.descIn X t ↔ t ∈ X ∧ (s = t ∨ ∃ c ∈ F.children t, s ∈ F.descIn X c) := by
  rw [descIn]
  by_cases ht : t ∈ X
  · simp only [ht, ↓reduceIte, mem_insert, mem_biUnion, mem_attach, true_and, Subtype.exists,
      exists_prop]
  · simp only [ht, ↓reduceIte, notMem_empty, false_and]

namespace Internal

/-- Going down inside a larger set reaches more vertices. -/
private theorem descIn_mono {X Y : Finset (Fin q)} (h : X ⊆ Y) (t : Fin q) :
    F.descIn X t ⊆ F.descIn Y t := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
      intro s hs
      obtain ⟨htX, hst⟩ := (mem_descIn F).mp hs
      refine (mem_descIn F).mpr ⟨h htX, ?_⟩
      rcases hst with rfl | ⟨c, hc, hsc⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨c, hc, ih c (F.children_lt t c hc) hsc⟩

/-- The vertices below a vertex below `t` are below `t`. -/
private theorem descIn_trans {X : Finset (Fin q)} {s t : Fin q} (hs : s ∈ F.descIn X t) :
    F.descIn X s ⊆ F.descIn X t := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
      obtain ⟨htX, rfl | ⟨c, hc, hsc⟩⟩ := (mem_descIn F).mp hs
      · exact subset_rfl
      · refine (ih c (F.children_lt t c hc) hsc).trans fun x hx => ?_
        exact (mem_descIn F).mpr ⟨htX, Or.inr ⟨c, hc, hx⟩⟩

/-- A vertex below `t`, other than `t`, is the child of a vertex below `t`. -/
private theorem exists_parent_of_mem_descIn {X : Finset (Fin q)} {s t : Fin q}
    (hs : s ∈ F.descIn X t) (hne : s ≠ t) : ∃ p ∈ F.descIn X t, s ∈ F.children p := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
      obtain ⟨htX, h | ⟨c, hc, hsc⟩⟩ := (mem_descIn F).mp hs
      · exact absurd h hne
      · have hcX : c ∈ X := ((mem_descIn F).mp hsc).1
        by_cases hsc' : s = c
        · exact ⟨t, (mem_descIn F).mpr ⟨htX, Or.inl rfl⟩, hsc' ▸ hc⟩
        · obtain ⟨p, hp, hsp⟩ := ih c (F.children_lt t c hc) hsc hsc'
          exact ⟨p, descIn_trans F ((mem_descIn F).mpr ⟨htX, Or.inr ⟨c, hc,
            (mem_descIn F).mpr ⟨hcX, Or.inl rfl⟩⟩⟩) hp, hsp⟩

/-- Going down inside `Z` from `Y ⊆ Z` stays in `Y` when no vertex of `Y` has a child in `Z \ Y`. -/
private theorem descIn_eq_of_closed {Y Z : Finset (Fin q)} (hYZ : Y ⊆ Z)
    (hcl : ∀ u ∈ Y, ∀ s ∈ F.children u, s ∈ Z → s ∈ Y) {t : Fin q} (ht : t ∈ Y ∨ t ∉ Z) :
    F.descIn Z t = F.descIn Y t := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
      rcases ht with htY | htZ
      · rw [descIn, descIn]
        simp only [hYZ htY, htY, ↓reduceIte]
        congr 1
        refine biUnion_congr rfl fun c _ => ih c.1 (F.children_lt t c.1 c.2) ?_
        by_cases hcZ : c.1 ∈ Z
        · exact Or.inl (hcl t htY c.1 c.2 hcZ)
        · exact Or.inr hcZ
      · have htY : t ∉ Y := fun h => htZ (hYZ h)
        rw [descIn, descIn]
        simp only [htZ, htY, ↓reduceIte]

end Internal

/-- A vertex of `X` lies among the vertices below it inside `X`. -/
theorem self_mem_descIn {X : Finset (Fin q)} {t : Fin q} (ht : t ∈ X) : t ∈ F.descIn X t :=
  (mem_descIn F).mpr ⟨ht, Or.inl rfl⟩

/-- The vertices below `t` inside `X` lie in `X`. -/
theorem descIn_subset (X : Finset (Fin q)) (t : Fin q) : F.descIn X t ⊆ X := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
      intro s hs
      obtain ⟨htX, rfl | ⟨c, hc, hsc⟩⟩ := (mem_descIn F).mp hs
      · exact htX
      · exact ih c (F.children_lt t c hc) hsc

/-- In a forest `X`, some `J ⊆ X`, `B |J| ≤ |X|`, has `|descIn (X \ J) t| < B` for `t ∈ X \ J`. -/
theorem exists_separator {X : Finset (Fin q)} (hX : ∀ s ∈ X, F.parentCount X s ≤ 1) (B : ℕ) :
    ∃ J ⊆ X, B * J.card ≤ X.card ∧ ∀ t ∈ X \ J, (F.descIn (X \ J) t).card < B := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · exact ⟨X, subset_rfl, by simp, by simp⟩
  induction hXc : X.card using Nat.strong_induction_on generalizing X with
  | _ n ih =>
      by_cases hlight : ∀ t ∈ X, (F.descIn X t).card < B
      · exact ⟨∅, empty_subset _, by simp, by simpa using hlight⟩
      · have hne : (X.filter fun t => B ≤ (F.descIn X t).card).Nonempty := by
          by_contra hemp
          refine hlight fun t ht => ?_
          by_contra hle
          exact hemp ⟨t, mem_filter.mpr ⟨ht, not_lt.mp hle⟩⟩
        set t := (X.filter fun t => B ≤ (F.descIn X t).card).min' hne with htdef
        have htH := (X.filter fun t => B ≤ (F.descIn X t).card).min'_mem hne
        obtain ⟨htX, htB⟩ := mem_filter.mp htH
        have hchild : ∀ c ∈ F.children t, (F.descIn X c).card < B := by
          intro c hc
          by_contra hcon
          have hcX : c ∈ X := by
            by_contra hcX
            rw [descIn] at hcon
            simp only [hcX, ↓reduceIte, card_empty] at hcon
            omega
          have := (X.filter fun t => B ≤ (F.descIn X t).card).min'_le c
            (mem_filter.mpr ⟨hcX, not_lt.mp hcon⟩)
          exact absurd (F.children_lt t c hc) (not_lt.mpr this)
        set D := F.descIn X t with hD
        have hDX : D ⊆ X := descIn_subset F X t
        have htD : t ∈ D := F.self_mem_descIn htX
        have hlt : (X \ D).card < n := by
          have := card_sdiff_of_subset hDX
          have := card_le_card hDX
          omega
        have hX' : ∀ s ∈ X \ D, F.parentCount (X \ D) s ≤ 1 := fun s hs =>
          (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hX s (mem_sdiff.mp hs).1)
        obtain ⟨J', hJ', hBJ', hJ'light⟩ := ih (X \ D).card hlt hX' rfl
        have htJ' : t ∉ J' := fun h => (mem_sdiff.mp (hJ' h)).2 htD
        refine ⟨insert t J', insert_subset htX (hJ'.trans sdiff_subset), ?_, ?_⟩
        · rw [card_insert_of_notMem htJ', Nat.mul_add, Nat.mul_one]
          have := card_sdiff_of_subset hDX
          have := card_le_card hDX
          omega
        · intro u hu
          obtain ⟨huX, huJ⟩ := mem_sdiff.mp hu
          rw [mem_insert, not_or] at huJ
          by_cases huD : u ∈ D
          · obtain ⟨-, h | ⟨c, hc, huc⟩⟩ := (mem_descIn F).mp huD
            · exact absurd h huJ.1
            · calc (F.descIn (X \ insert t J') u).card ≤ (F.descIn X u).card :=
                    card_le_card (Internal.descIn_mono F sdiff_subset u)
                _ ≤ (F.descIn X c).card := card_le_card (Internal.descIn_trans F huc)
                _ < B := hchild c hc
          · have hcl : ∀ v ∈ (X \ D) \ J', ∀ s ∈ F.children v, s ∈ X \ insert t J' →
                s ∈ (X \ D) \ J' := by
              intro v hv s hs hsZ
              obtain ⟨hsX, hsJ⟩ := mem_sdiff.mp hsZ
              rw [mem_insert, not_or] at hsJ
              have hvX : v ∈ X := (mem_sdiff.mp (mem_sdiff.mp hv).1).1
              have hvD : v ∉ D := (mem_sdiff.mp (mem_sdiff.mp hv).1).2
              refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hsX, fun hsD => ?_⟩, hsJ.2⟩
              obtain ⟨p, hp, hsp⟩ := Internal.exists_parent_of_mem_descIn F hsD hsJ.1
              have hvp : v ≠ p := fun h => hvD (h ▸ hp)
              have h2 : ({v, p} : Finset (Fin q)) ⊆ X.filter fun w => s ∈ F.children w := by
                intro w hw
                rcases mem_insert.mp hw with rfl | hw
                · exact mem_filter.mpr ⟨hvX, hs⟩
                · rw [mem_singleton.mp hw]
                  exact mem_filter.mpr ⟨hDX hp, hsp⟩
              have h3 := card_le_card h2
              rw [card_pair hvp] at h3
              have h4 := hX s hsX
              rw [parentCount] at h4
              omega
            have huY : u ∈ (X \ D) \ J' := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨huX, huD⟩, huJ.2⟩
            have hYZ : (X \ D) \ J' ⊆ X \ insert t J' := by
              intro w hw
              obtain ⟨hw1, hwJ⟩ := mem_sdiff.mp hw
              obtain ⟨hwX, hwD⟩ := mem_sdiff.mp hw1
              refine mem_sdiff.mpr ⟨hwX, ?_⟩
              rw [mem_insert, not_or]
              exact ⟨fun h => hwD (h ▸ htD), hwJ⟩
            rw [Internal.descIn_eq_of_closed F hYZ hcl (Or.inl huY)]
            exact hJ'light u huY

end Separator

section Deletion

/-- The excess `∑_{t ∈ S} (parentCount S t - 1)⁺` of the parents in `S` beyond the first. -/
def parentExcess (S : Finset (Fin q)) : ℕ :=
  ∑ t ∈ S, (F.parentCount S t - 1)

/-- No vertex of `S` can be deleted so as to lower `parentExcess` by two or more. -/
def Stable (S : Finset (Fin q)) : Prop :=
  ∀ z ∈ S, F.parentExcess S < F.parentExcess (S.erase z) + 2

/-- The vertices of `S` with at least two parents in `S`. -/
def shared (S : Finset (Fin q)) : Finset (Fin q) :=
  S.filter fun u => 2 ≤ F.parentCount S u

/-- The vertices of `S` that are a child of some vertex of `S`. -/
def nonRoots (S : Finset (Fin q)) : Finset (Fin q) :=
  S.filter fun s => ∃ t ∈ S, s ∈ F.children t

/-- `S` contains the children of its vertices. -/
def DownClosed (S : Finset (Fin q)) : Prop :=
  ∀ t ∈ S, ∀ s ∈ F.children t, s ∈ S

namespace Internal

/-- Deleting a vertex does not raise the parent count of another. -/
private theorem parentCount_erase_le (S : Finset (Fin q)) (z t : Fin q) :
    F.parentCount (S.erase z) t ≤ F.parentCount S t :=
  card_le_card (filter_subset_filter _ (erase_subset _ _))

/-- Deleting a vertex lowers by one the parent count of each of its children. -/
private theorem parentCount_erase_add_one {S : Finset (Fin q)} {z t : Fin q} (hz : z ∈ S)
    (ht : t ∈ F.children z) : F.parentCount (S.erase z) t + 1 = F.parentCount S t := by
  have h : (S.erase z).filter (fun s => t ∈ F.children s)
      = (S.filter fun s => t ∈ F.children s).erase z := by
    ext s
    simp only [mem_filter, mem_erase]
    tauto
  rw [parentCount, parentCount, h, card_erase_add_one (mem_filter.mpr ⟨hz, ht⟩)]

/-- Deleting a vertex lowers `parentExcess` by at least its own excess. -/
private theorem parentExcess_erase_add_le {S : Finset (Fin q)} {z : Fin q} (hz : z ∈ S) :
    F.parentExcess (S.erase z) + (F.parentCount S z - 1) ≤ F.parentExcess S := by
  have hsum : ∑ t ∈ S.erase z, (F.parentCount (S.erase z) t - 1)
      ≤ ∑ t ∈ S.erase z, (F.parentCount S t - 1) :=
    sum_le_sum fun t _ => Nat.sub_le_sub_right (parentCount_erase_le F S z t) 1
  have h : F.parentExcess S
      = (F.parentCount S z - 1) + ∑ t ∈ S.erase z, (F.parentCount S t - 1) := by
    rw [parentExcess, ← add_sum_erase S _ hz]
  rw [h, parentExcess]
  omega

/-- Deleting a vertex with two parents and a child with two parents lowers it by two. -/
private theorem parentExcess_erase_add_two_le {S : Finset (Fin q)} {z a : Fin q} (hz : z ∈ S)
    (ha : a ∈ S) (haz : a ∈ F.children z) (hza : 2 ≤ F.parentCount S z)
    (hda : 2 ≤ F.parentCount S a) : F.parentExcess (S.erase z) + 2 ≤ F.parentExcess S := by
  have ha' : a ∈ S.erase z := mem_erase.mpr ⟨ne_of_lt (F.children_lt z a haz), ha⟩
  have hsum : ∑ t ∈ S.erase z, (F.parentCount (S.erase z) t - 1) + 1
      ≤ ∑ t ∈ S.erase z, (F.parentCount S t - 1) := by
    rw [← add_sum_erase _ _ ha',
      ← add_sum_erase (S.erase z) (fun t => F.parentCount S t - 1) ha']
    have hrest : ∑ t ∈ (S.erase z).erase a, (F.parentCount (S.erase z) t - 1)
        ≤ ∑ t ∈ (S.erase z).erase a, (F.parentCount S t - 1) :=
      sum_le_sum fun t _ => Nat.sub_le_sub_right (parentCount_erase_le F S z t) 1
    have := parentCount_erase_add_one F hz haz
    omega
  have : F.parentExcess S
      = (F.parentCount S z - 1) + ∑ t ∈ S.erase z, (F.parentCount S t - 1) := by
    rw [parentExcess, ← add_sum_erase S _ hz]
  rw [parentExcess, this]
  omega

end Internal

/-- Some `H ⊆ S` leaves `S \ H` stable with `2 |H| + |shared (S \ H)| ≤ parentExcess S`. -/
theorem exists_deletion (S : Finset (Fin q)) :
    ∃ H ⊆ S, 2 * H.card + (F.shared (S \ H)).card ≤ F.parentExcess S ∧ F.Stable (S \ H) := by
  induction hS : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
      by_cases h : ∃ z ∈ S, F.parentExcess (S.erase z) + 2 ≤ F.parentExcess S
      · obtain ⟨z, hz, hphi⟩ := h
        obtain ⟨H, hH, hcount, hstab⟩ :=
          ih (S.erase z).card (by have := card_pos.mpr ⟨z, hz⟩; rw [card_erase_of_mem hz]; omega)
            (S.erase z) rfl
        have hzH : z ∉ H := fun h => notMem_erase z S (hH h)
        have hdiff : S \ insert z H = S.erase z \ H := by
          ext x
          simp only [mem_sdiff, mem_insert, mem_erase]
          tauto
        refine ⟨insert z H, insert_subset hz (hH.trans (erase_subset _ _)), ?_, ?_⟩
        · rw [hdiff, card_insert_of_notMem hzH]
          omega
        · rw [hdiff]
          exact hstab
      · refine ⟨∅, empty_subset _, ?_, ?_⟩
        · rw [card_empty, Nat.mul_zero, Nat.zero_add, sdiff_empty]
          calc (F.shared S).card
              = ∑ _u ∈ F.shared S, 1 := card_eq_sum_ones _
            _ ≤ ∑ u ∈ F.shared S, (F.parentCount S u - 1) :=
                sum_le_sum fun u hu => by have := (mem_filter.mp hu).2; omega
            _ ≤ F.parentExcess S := sum_le_sum_of_subset (filter_subset _ _)
        · intro z hz
          rw [sdiff_empty] at hz ⊢
          by_contra hcon
          exact h ⟨z, hz, by omega⟩

variable {F}

/-- In a stable `S`, no vertex has three parents or more in `S`. -/
theorem Stable.parentCount_le_two {S : Finset (Fin q)} (hS : F.Stable S) {u : Fin q}
    (hu : u ∈ S) : F.parentCount S u ≤ 2 := by
  have h1 := Internal.parentExcess_erase_add_le F hu
  have h2 := hS u hu
  omega

/-- In stable `S`, a child in `S` of a vertex with `≥ 2` parents in `S` has `≤ 1` parent in `S`. -/
theorem Stable.parentCount_child_le_one {S : Finset (Fin q)} (hS : F.Stable S) {u a : Fin q}
    (hu : u ∈ S) (ha : a ∈ S) (hau : a ∈ F.children u) (hdu : 2 ≤ F.parentCount S u) :
    F.parentCount S a ≤ 1 := by
  by_contra h
  have h1 := Internal.parentExcess_erase_add_two_le F hu ha hau hdu (by omega)
  have h2 := hS u hu
  omega

/-- In stable `S`, no vertex with `≥ 2` parents in `S` is a child of another such vertex. -/
theorem Stable.notMem_children {S : Finset (Fin q)} (hS : F.Stable S) {u u' : Fin q}
    (hu : u ∈ S) (hu' : u' ∈ S) (hdu : 2 ≤ F.parentCount S u) (hdu' : 2 ≤ F.parentCount S u') :
    u' ∉ F.children u := fun h => by
  have := hS.parentCount_child_le_one hu hu' h hdu
  omega

/-- In stable `S`, a child in `S` of a vertex of `shared S` has no other parent in `S`. -/
theorem Stable.eq_of_mem_children {S : Finset (Fin q)} (hS : F.Stable S) {u u' a : Fin q}
    (hu : u ∈ S) (hu' : u' ∈ S) (ha : a ∈ S) (hdu : 2 ≤ F.parentCount S u)
    (hau : a ∈ F.children u) (hau' : a ∈ F.children u') : u = u' := by
  by_contra hne
  have h1 := hS.parentCount_child_le_one hu ha hau hdu
  have h2 : ({u, u'} : Finset (Fin q)) ⊆ S.filter fun s => a ∈ F.children s := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨hu, hau⟩
    · rw [mem_singleton.mp hx]
      exact mem_filter.mpr ⟨hu', hau'⟩
  have h3 := card_le_card h2
  rw [card_pair hne] at h3
  rw [parentCount] at h1
  omega

variable (F)

/-- For down-closed `S`, `parentExcess S + |nonRoots S| = ∑_{s ∈ S} |children s|`. -/
theorem parentExcess_add_card_nonRoots {S : Finset (Fin q)} (hS : F.DownClosed S) :
    F.parentExcess S + (F.nonRoots S).card = ∑ s ∈ S, (F.children s).card := by
  classical
  have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := S)
    (r := fun t s => t ∈ F.children s)
  simp only [bipartiteAbove, bipartiteBelow] at hdc
  have hargs : ∀ s ∈ S, (S.filter fun t => t ∈ F.children s).card = (F.children s).card :=
    fun s hs => by
      rw [filter_mem_eq_inter, inter_eq_right.mpr fun t ht => hS s hs t ht]
  have hused : (F.nonRoots S).card = ∑ t ∈ S, if 1 ≤ F.parentCount S t then 1 else 0 := by
    rw [← card_filter]
    congr 1
    refine filter_congr fun t _ => ?_
    rw [parentCount, Nat.one_le_iff_ne_zero, Ne, card_eq_zero, ← Ne, ← nonempty_iff_ne_empty]
    simp only [Finset.Nonempty, mem_filter]
  rw [hused, parentExcess, ← sum_add_distrib, ← sum_congr rfl hargs, ← hdc]
  refine sum_congr rfl fun t _ => ?_
  split <;> simp only [parentCount] at * <;> omega

end Deletion

end OrderedDAG
