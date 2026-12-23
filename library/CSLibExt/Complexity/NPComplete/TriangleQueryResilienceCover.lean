/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TriangleQueryResilienceMemNP
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Nodup

/-!
# Encoding vertex covers by triangle deletions

For each edge `u < v` in position `i`, put the following three triangles in the database:

* `R(u,u), S(u,i), T(i,u)`;
* `R(u,v), S(v,i), T(i,u)`;
* `R(v,v), S(v,i), T(i,v)`.

The diagonal tuples of `R` are shared across edges. The other five tuples belong to this
edge alone. The middle triangle costs at least one of those five, even if both diagonals
have been deleted. If neither diagonal has been deleted, the two outer triangles cost at
least two. Conversely one private deletion suffices if either diagonal has been deleted.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TriangleQueryResilience

open Cslib.Databases.ConjunctiveQueries

/-! ### Accounting for deletions by relation and tuple -/

private abbrev Fact := ℕ × List ℕ

private def Hits (I : TriangleQueryResilienceInstance) (C : Finset Fact) : Prop :=
  ∀ x y z, (x, y) ∈ I.1 → (y, z) ∈ I.2.1 → (z, x) ∈ I.2.2.1 →
    (0, [x, y]) ∈ C ∨ (1, [y, z]) ∈ C ∨ (2, [z, x]) ∈ C

private theorem triple (I : TriangleQueryResilienceInstance) (x y z : ℕ) :
    [x, y] ∈ database I 0 ∧ [y, z] ∈ database I 1 ∧ [z, x] ∈ database I 2 ↔
      (x, y) ∈ I.1 ∧ (y, z) ∈ I.2.1 ∧ (z, x) ∈ I.2.2.1 := by
  simp [database, List.mem_map, Prod.exists]

private theorem feasible_iff_hits (I : TriangleQueryResilienceInstance) :
    TriangleQueryResilienceFeasible I ↔
      (∃ x y z, (x, y) ∈ I.1 ∧ (y, z) ∈ I.2.1 ∧ (z, x) ∈ I.2.2.1) ∧
      ∃ C : Finset Fact, C.card ≤ I.2.2.2 ∧ Hits I C := by
  simp only [TriangleQueryResilienceFeasible, satisfies_iff, triple, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨D, -, hk, hf⟩
    let C := (Finset.range 3).biUnion fun r => (database I r \ D r).image (Prod.mk r)
    have hmem (r : ℕ) (t : List ℕ) (hr : r < 3) (ht : t ∈ database I r) (hd : (r, t) ∉ C) :
        t ∈ D r := by
      by_contra h
      exact hd (Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr,
        Finset.mem_image.mpr ⟨t, Finset.mem_sdiff.mpr ⟨ht, h⟩, rfl⟩⟩)
    refine ⟨C, Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun _ _ =>
      Finset.card_image_le).trans hk), ?_⟩
    intro x y z hr hs ht
    obtain ⟨hx, hy, hz⟩ := (triple I x y z).mpr ⟨hr, hs, ht⟩
    by_contra! h
    exact hf ⟨x, y, z, hmem 0 _ (by decide) hx h.1, hmem 1 _ (by decide) hy h.2.1,
      hmem 2 _ (by decide) hz h.2.2⟩
  · rintro ⟨C, hk, hit⟩
    let D : DB := fun r => (database I r).filter fun t => (r, t) ∉ C
    refine ⟨D, fun _ => Finset.filter_subset _ _, ?_, ?_⟩
    · calc
        _ ≤ ∑ r ∈ Finset.range 3, (C.filter fun p => p.1 = r).card := by
          apply Finset.sum_le_sum
          intro r _
          apply Finset.card_le_card_of_injOn (Prod.mk r)
          · intro t ht
            obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp ht
            exact Finset.mem_filter.mpr ⟨of_not_not fun h => hn (Finset.mem_filter.mpr ⟨hm, h⟩),
              rfl⟩
          · exact fun _ _ _ _ h => (Prod.mk.inj h).2
        _ ≤ I.2.2.2 := by
          rw [Finset.sum_card_fiberwise_eq_card_filter C _ Prod.fst]
          exact (Finset.card_filter_le _ _).trans hk
    · rintro ⟨x, y, z, hr, hs, ht⟩
      obtain ⟨hr, h₀⟩ := Finset.mem_filter.mp hr
      obtain ⟨hs, h₁⟩ := Finset.mem_filter.mp hs
      obtain ⟨ht, h₂⟩ := Finset.mem_filter.mp ht
      obtain ⟨hr, hs, ht⟩ := (triple I x y z).mp ⟨hr, hs, ht⟩
      exact h₂ (((hit x y z hr hs ht).resolve_left h₀).resolve_left h₁)

/-! ### The three relations -/

/-- For a vertex bound `N`, a cover budget `k` and a list of directed edges `es`, form `R`
from the diagonal on `0, …, N - 1` followed by `es`. Relation `S` relates each endpoint to
its edge's zero-based index, and `T` is its converse. The deletion budget is `k + es.length`. -/
@[expose] public def coverInstance (N k : ℕ) (es : List (ℕ × ℕ)) :
    TriangleQueryResilienceInstance :=
  let indices := List.range es.length
  let s := indices.map (fun i => ((es.getD i (0, 0)).1, i)) ++
    indices.map (fun i => ((es.getD i (0, 0)).2, i))
  ((List.range N).map (fun u => (u, u)) ++ es, s, s.map Prod.swap, k + es.length)

private abbrev Edges := List (ℕ × ℕ)

private def edge (es : Edges) (i : ℕ) := es.getD i (0, 0)

variable {N k : ℕ} {es : Edges}

private theorem edge_mem {i : ℕ} (hi : i < es.length) : edge es i ∈ es := by
  rw [edge, List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private theorem memR {x y : ℕ} : (x, y) ∈ (coverInstance N k es).1 ↔
    (x < N ∧ x = y) ∨ (x, y) ∈ es := by
  simp only [coverInstance, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
  grind

private theorem memS {y i : ℕ} : (y, i) ∈ (coverInstance N k es).2.1 ↔
    i < es.length ∧ (y = (edge es i).1 ∨ y = (edge es i).2) := by
  simp [coverInstance, edge, List.mem_map, and_or_left, eq_comm]

private theorem memT {i x : ℕ} : (i, x) ∈ (coverInstance N k es).2.2.1 ↔
    i < es.length ∧ (x = (edge es i).1 ∨ x = (edge es i).2) := by
  change (i, x) ∈ (coverInstance N k es).2.1.map Prod.swap ↔ _
  rw [← memS (N := N) (k := k)]
  simp

private theorem wellFormed_cover (hn : es.Nodup) (he : ∀ e ∈ es, e.1 < e.2) :
    WellFormed (coverInstance N k es) := by
  have hs : (coverInstance N k es).2.1.Nodup := by
    refine List.Nodup.append (List.nodup_range.map fun _ _ h => (Prod.mk.inj h).2)
      (List.nodup_range.map fun _ _ h => (Prod.mk.inj h).2) ?_
    intro p ha hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, h⟩ := List.mem_map.mp hb
    obtain ⟨h, rfl⟩ := Prod.mk.inj h
    exact (he _ (edge_mem (es := es) (List.mem_range.mp hi))).ne h.symm
  refine ⟨List.Nodup.append (List.nodup_range.map fun _ _ h => (Prod.mk.inj h).1) hn ?_,
    hs, hs.map Prod.swap_injective⟩
  intro p ha hb
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
  exact (he _ hb).ne rfl

/-! ### From a cover to deletions -/

private def diag (u : ℕ) : Fact := (0, [u, u])

private theorem feasible_of_cover (hne : es ≠ []) (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < N)
    (s : Finset ℕ) (hk : s.card ≤ k) (hc : ∀ e ∈ es, e.1 ∈ s ∨ e.2 ∈ s) :
    TriangleQueryResilienceFeasible (coverInstance N k es) := by
  let charge (i : ℕ) : Fact := if (edge es i).1 ∈ s then (1, [(edge es i).2, i])
    else (2, [i, (edge es i).1])
  let C := s.image diag ∪ (Finset.range es.length).image charge
  refine (feasible_iff_hits _).mpr ⟨?_, C, ?_, ?_⟩
  · have hi := List.length_pos_iff.mpr hne
    exact ⟨(edge es 0).1, (edge es 0).2, 0, memR.mpr (.inr (edge_mem hi)),
      memS.mpr ⟨hi, .inr rfl⟩, memT.mpr ⟨hi, .inl rfl⟩⟩
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le.trans hk)
      (Finset.card_image_le.trans (Finset.card_range _).le))
  intro x y i hr hs ht
  obtain ⟨hi, hy⟩ := memS.mp hs
  have hx := (memT.mp ht).2
  have hd (u : ℕ) (hu : u ∈ s) : (0, [u, u]) ∈ C :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
  have hm : charge i ∈ C := Finset.mem_union_right _ (Finset.mem_image_of_mem charge
    (Finset.mem_range.mpr hi))
  have hl := (he _ (edge_mem (es := es) hi)).1
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · by_cases h : (edge es i).1 ∈ s
    · exact .inl (hd _ h)
    · exact .inr (.inr (by simpa [charge, h] using hm))
  · by_cases h : (edge es i).1 ∈ s
    · exact .inr (.inl (by simpa [charge, h] using hm))
    · exact .inr (.inr (by simpa [charge, h] using hm))
  · rcases memR.mp hr with h | h
    · exact (hl.ne h.2.symm).elim
    · exact (hl.not_gt (he _ h).1).elim
  · by_cases h : (edge es i).1 ∈ s
    · exact .inr (.inl (by simpa [charge, h] using hm))
    · exact .inl (hd _ ((hc _ (edge_mem hi)).resolve_left h))

/-! ### Recovering a cover: charge each edge once, and every uncovered edge twice -/

private def block (es : Edges) (i : ℕ) : Finset Fact :=
  let u := (edge es i).1
  let v := (edge es i).2
  {(0, [u, v]), (1, [u, i]), (1, [v, i]), (2, [i, u]), (2, [i, v])}

private theorem blocks_disjoint (hn : es.Nodup) (C : Finset Fact) :
    (↑(Finset.range es.length) : Set ℕ).PairwiseDisjoint fun i => block es i ∩ C := by
  intro i hi j hj hij
  have hne : edge es i ≠ edge es j := by
    rw [edge, edge, List.getD_eq_getElem _ _ (Finset.mem_range.mp hi),
      List.getD_eq_getElem _ _ (Finset.mem_range.mp hj)]
    exact fun h => hij (hn.getElem_inj_iff.mp h)
  refine Finset.disjoint_left.mpr fun p h₁ h₂ => ?_
  have hp := (Finset.mem_inter.mp h₁).1
  have hq := (Finset.mem_inter.mp h₂).1
  simp only [block, Finset.mem_insert, Finset.mem_singleton] at hp hq
  have hdiff : ¬ ((edge es i).1 = (edge es j).1 ∧ (edge es i).2 = (edge es j).2) :=
    fun h => hne (Prod.ext h.1 h.2)
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [hij, hdiff] at hq

private def missed (C : Finset Fact) (e : ℕ × ℕ) : Prop :=
  diag e.1 ∉ C ∧ diag e.2 ∉ C

private theorem block_cost (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < N)
    {C : Finset Fact} (hit : Hits (coverInstance N k es) C) {i : ℕ} (hi : i < es.length) :
    1 ≤ (block es i ∩ C).card ∧
      (missed C (edge es i) → 1 < (block es i ∩ C).card) := by
  let u := (edge es i).1
  let v := (edge es i).2
  obtain ⟨huv, hv⟩ : u < v ∧ v < N := he _ (edge_mem hi)
  have hs (y : ℕ) := memS (N := N) (k := k) (es := es) (i := i) (y := y)
  have ht (x : ℕ) := memT (N := N) (k := k) (es := es) (i := i) (x := x)
  have su := (hs u).mpr ⟨hi, .inl rfl⟩
  have sv := (hs v).mpr ⟨hi, .inr rfl⟩
  have tu := (ht u).mpr ⟨hi, .inl rfl⟩
  have tv := (ht v).mpr ⟨hi, .inr rfl⟩
  constructor
  · apply Finset.card_pos.mpr
    rcases hit u v i (memR.mpr (.inr (edge_mem hi))) sv tu with h | h | h <;>
      exact ⟨_, Finset.mem_inter.mpr ⟨by simp [block, u, v], h⟩⟩
  · rintro ⟨hu', hv'⟩
    have hl := (hit u u i (memR.mpr (.inl ⟨huv.trans hv, rfl⟩)) su tu).resolve_left hu'
    have hr := (hit v v i (memR.mpr (.inl ⟨hv, rfl⟩)) sv tv).resolve_left hv'
    apply Finset.one_lt_card.mpr
    rcases hl with h | h <;> rcases hr with g | g <;>
      exact ⟨_, Finset.mem_inter.mpr ⟨by simp [block, u], h⟩,
        _, Finset.mem_inter.mpr ⟨by simp [block, v], g⟩, by simp [huv.ne]⟩

private theorem cover_of_feasible (hn : es.Nodup) (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < N)
    (hf : TriangleQueryResilienceFeasible (coverInstance N k es)) :
    ∃ s : Finset ℕ, s.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ s ∨ e.2 ∈ s := by
  classical
  obtain ⟨C, hk, hit⟩ := ((feasible_iff_hits _).mp hf).2
  change C.card ≤ k + es.length at hk
  let inds := Finset.range es.length
  let bad := inds.filter fun i => missed C (edge es i)
  let s := (Finset.range N).filter fun u => diag u ∈ C
  let parts := inds.biUnion fun i => block es i ∩ C
  have cost : es.length + bad.card ≤ parts.card := by
    rw [show parts.card = ∑ i ∈ inds, (block es i ∩ C).card from
      Finset.card_biUnion (blocks_disjoint hn C)]
    calc
      _ = ∑ i ∈ inds, (1 + if missed C (edge es i) then 1 else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [bad, inds]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨h, h'⟩ := block_cost he hit (Finset.mem_range.mp hi)
        split
        · exact h' (by assumption)
        · simpa using h
  have hdis : Disjoint (s.image diag) parts := by
    refine Finset.disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp hq
    have hm : u = (edge es i).1 ∧ u = (edge es i).2 := by
      simpa [diag, block] using (Finset.mem_inter.mp h).1
    exact (he _ (edge_mem (Finset.mem_range.mp hi))).1.ne (hm.1.symm.trans hm.2)
  have total : s.card + parts.card ≤ C.card := by
    have hinj : Function.Injective diag := by intro x y h; simpa [diag] using h
    rw [← Finset.card_image_of_injective s hinj, ← Finset.card_union_eq_card_add_card.mpr hdis]
    apply Finset.card_le_card
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hu).2
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_inter.mp hi).2
  refine ⟨s ∪ bad.image (fun i => (edge es i).1), (Finset.card_union_le _ _).trans
    ((Nat.add_le_add_left Finset.card_image_le _).trans (by omega)), ?_⟩
  intro e hm
  obtain ⟨huv, hv⟩ := he e hm
  by_cases hu' : diag e.1 ∈ C
  · exact .inl (Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (huv.trans hv), hu'⟩))
  by_cases hv' : diag e.2 ∈ C
  · exact .inr (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, hv'⟩))
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  have heq : edge es i = es[i] := List.getD_eq_getElem _ _ hi
  refine .inl (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, ?_, by rw [heq]⟩))
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, heq.symm ▸ show missed C es[i] from
    ⟨hu', hv'⟩⟩

/-- For a nonempty list of distinct edges `u < v < N`, the triangle instance is well formed
and accepts exactly when at most `k` natural numbers meet every edge. -/
public theorem coverInstance_iff {N k : ℕ} {es : List (ℕ × ℕ)} (hne : es ≠ []) (hn : es.Nodup)
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < N) :
    WellFormed (coverInstance N k es) ∧ TriangleQueryResilienceFeasible (coverInstance N k es) ↔
      ∃ s : Finset ℕ, s.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ s ∨ e.2 ∈ s := by
  rw [and_iff_right (wellFormed_cover hn fun e h => (he e h).1)]
  exact ⟨cover_of_feasible hn he, fun ⟨s, hk, hc⟩ => feasible_of_cover hne he s hk hc⟩

end MetaMathlibExt.Complexity.NPComplete.TriangleQueryResilience
