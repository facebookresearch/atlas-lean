/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.Kingdomino.Selector
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.ByContra

/-!
# Scoring by crowned cells

For the hardness reduction, each crown asks for all cells of its color to be present in its
component. This gives a computable upper bound without any geometry. Equality forces every
domino carrying a crown to be played, and makes each crowned color connected on the board.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Kingdomino

open SimpleGraph Selector

/-- Positions occupied by a specified color. -/
def Occupied (B : List PlacedCell) (k : ℕ) (u : ℤ × ℤ) := ∃ n, (u, k, n) ∈ B

/-- All cells of each crowned color are joined by steps of that color. -/
def Joined (B : List PlacedCell) : Prop :=
  ∀ c ∈ B, c.2.2 ≠ 0 → ∀ d ∈ B, c.2.1 = d.2.1 → Route (Occupied B c.2.1) c.1 d.1

/-- Score when every cell in the inventory belongs to the full region of its color. -/
def ceilingScore (L : List (ℕ × ℕ)) :=
  (L.map fun c => (L.map Prod.fst).count c.1 * c.2).sum

private theorem path_of_reachable {B : List PlacedCell} {i j : Fin B.length}
    (h : (regionGraph B).Reachable i j) : (B.get i).2.1 = (B.get j).2.1 ∧
      Route (Occupied B (B.get i).2.1) (B.get i).1 (B.get j).1 := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨rfl, .refl⟩
  | @tail k j _ e ih =>
    rw [regionGraph, inf_adj, comap_adj, fromRel_adj] at e
    have ha := e.1
    have he := e.2.2.elim id Eq.symm
    refine ⟨ih.1.trans he, Relation.ReflTransGen.tail ih.2 ⟨?_, ?_, ha⟩⟩
    · exact ⟨(B.get k).2.2, by rw [ih.1]; exact B.get_mem k⟩
    · exact ⟨(B.get j).2.2, by rw [ih.1, he]; exact B.get_mem j⟩

private theorem reachable_of_path {B : List PlacedCell} (hn : (B.map Prod.fst).Nodup)
    {i j : Fin B.length} (hc : (B.get i).2.1 = (B.get j).2.1)
    (h : Route (Occupied B (B.get i).2.1) (B.get i).1 (B.get j).1) :
    (regionGraph B).Reachable i j := by
  have uniq (k l : Fin B.length) (e : (B.get k).1 = (B.get l).1) : k = l := by
    have h' := List.nodup_iff_injective_get.mp hn
    have hk := h' (a₁ := ⟨k, by simp⟩) (a₂ := ⟨l, by simp⟩) (by simpa using e)
    exact Fin.ext (congrArg (fun t : Fin (B.map Prod.fst).length => t.val) hk)
  suffices ∀ u, Route (Occupied B (B.get i).2.1) (B.get i).1 u →
      ∀ k, (B.get k).1 = u → (B.get k).2.1 = (B.get i).2.1 →
        (regionGraph B).Reachable i k from this _ h j rfl hc.symm
  intro u r
  induction r with
  | refl =>
    intro k hk _
    rw [uniq k i hk]
  | @tail x y _ e ih =>
    obtain ⟨⟨n, hn⟩, _, ha⟩ := e
    obtain ⟨l, hl⟩ := List.get_of_mem hn
    intro k hk c
    refine (ih l (by rw [hl]) (by rw [hl])).trans (Adj.reachable ?_)
    rw [regionGraph, inf_adj, comap_adj, fromRel_adj]
    have adj : boardGraph.Adj (B.get l).1 (B.get k).1 := by rw [hl, hk]; exact ha
    exact ⟨adj, fun h => adj.ne (by rw [h]), .inl (by rw [hl, c])⟩

private def group (B : List PlacedCell) (i : Fin B.length) :=
  Finset.univ.filter fun j => (B.get i).2.1 = (B.get j).2.1

open Classical in
private noncomputable def region (B : List PlacedCell) (i : Fin B.length) :=
  Finset.univ.filter fun j => (regionGraph B).connectedComponentMk j =
    (regionGraph B).connectedComponentMk i

private theorem score_eq (B : List PlacedCell) :
    score B = ∑ i, (region B i).card * (B.get i).2.2 := by
  classical
  let g := (regionGraph B).connectedComponentMk
  rw [score, ← Finset.sum_fiberwise Finset.univ g]
  refine Finset.sum_congr rfl fun C _ => ?_
  have hc : C.supp.ncard = (Finset.univ.filter (fun j => g j = C)).card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext i
    simp [ConnectedComponent.mem_supp_iff, g]
  rw [Finset.mul_sum]
  simp only [ConnectedComponent.mem_supp_iff]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he : g i = C := (Finset.mem_filter.mp hi).2
  rw [hc, ← he]
  rfl

private theorem ceiling_eq (B : List PlacedCell) :
    ceilingScore (B.map Prod.snd) = ∑ i, (group B i).card * (B.get i).2.2 := by
  have sm (f : PlacedCell → ℕ) : (B.map f).sum = ∑ i, f (B.get i) := by
    have h' := congrArg (fun l => (l.map f).sum) (List.ofFn_get B).symm
    rw [List.map_ofFn, List.sum_ofFn] at h'
    exact h'
  unfold ceilingScore
  rw [List.map_map, sm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, List.map_map, Function.comp_def]
  congr 1
  rw [group, Finset.card_filter, ← sm (fun c => if (B.get i).2.1 = c.2.1 then 1 else 0)]
  generalize (B.get i).2.1 = k
  clear * - B k
  induction B with
  | nil => simp
  | cons c B ih =>
    by_cases h : k = c.2.1 <;> simp_all [eq_comm, Nat.add_comm]

private theorem region_sub (B : List PlacedCell) (i : Fin B.length) : region B i ⊆ group B i := by
  classical
  intro j hj
  have e := (Finset.mem_filter.mp hj).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (path_of_reachable (ConnectedComponent.exact e.symm)).1⟩

/-- The score of any board is at most the ceiling score of its list of color and crown pairs. -/
theorem score_le_ceiling (B : List PlacedCell) : score B ≤ ceilingScore (B.map Prod.snd) := by
  rw [score_eq, ceiling_eq]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _
    (Finset.card_le_card (region_sub B i))

/-- **Attaining the ceiling.** On a board without repeated positions, the score reaches the
inventory bound exactly when each crowned color is connected. -/
theorem ceiling_le_score_iff {B : List PlacedCell} (hn : (B.map Prod.fst).Nodup) :
    ceilingScore (B.map Prod.snd) ≤ score B ↔ Joined B := by
  classical
  rw [score_eq, ceiling_eq]
  constructor
  · intro he c hc hc' d hd hcd
    obtain ⟨i, rfl⟩ := List.get_of_mem hc
    obtain ⟨j, rfl⟩ := List.get_of_mem hd
    have e : region B i = group B i := by
      refine Finset.eq_of_subset_of_card_le (region_sub B i) ?_
      by_contra! ht
      exact he.not_gt (Finset.sum_lt_sum
        (fun k _ => Nat.mul_le_mul_right _ (Finset.card_le_card (region_sub B k)))
        ⟨i, Finset.mem_univ _, Nat.mul_lt_mul_of_pos_right ht (Nat.pos_of_ne_zero hc')⟩)
    have hj : j ∈ region B i := e.symm ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcd⟩ :
      j ∈ group B i)
    exact (path_of_reachable (ConnectedComponent.exact (Finset.mem_filter.mp hj).2.symm)).2
  · intro h
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hz : (B.get i).2.2 = 0
    · rw [hz, Nat.mul_zero, Nat.mul_zero]
    refine Nat.mul_le_mul_right _ (Finset.card_le_card ?_)
    intro j hj
    have hc := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ConnectedComponent.sound
      (reachable_of_path hn hc (h _ (B.get_mem i) hz _ (B.get_mem j) hc))).symm⟩

/-- Cells for which the number of crowns is determined by the parity of their color. -/
def Tagged (L : List (ℕ × ℕ)) : Prop := ∀ c ∈ L, c.2 = c.1 % 2

/-- **Inserting a cell.** For tagged inventories, a zero-crown cell leaves the ceiling unchanged,
whereas a crowned cell strictly raises it. -/
theorem ceiling_insert (l r : List (ℕ × ℕ)) (c : ℕ × ℕ) (ht : Tagged (l ++ c :: r)) :
    ceilingScore (l ++ r) ≤ ceilingScore (l ++ c :: r) ∧
      (ceilingScore (l ++ c :: r) = ceilingScore (l ++ r) ↔ c.2 = 0) := by
  let f (x : ℕ × ℕ) := ((l ++ r).map Prod.fst).count x.1 * x.2
  let g (x : ℕ × ℕ) := ((l ++ c :: r).map Prod.fst).count x.1 * x.2
  have h (x : ℕ × ℕ) : g x = f x + (if c.1 = x.1 then x.2 else 0) := by
    by_cases hx : c.1 = x.1 <;>
      simp [g, f, List.count_append, hx, Nat.add_mul, Nat.add_comm, Nat.add_left_comm]
  have h' (s : List (ℕ × ℕ)) : (s.map f).sum ≤ (s.map g).sum := by
    induction s with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, h]; omega
  change ((l ++ r).map f).sum ≤ ((l ++ c :: r).map g).sum ∧
    (((l ++ c :: r).map g).sum = ((l ++ r).map f).sum ↔ _)
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  have := h' l
  have := h' r
  refine ⟨by omega, ?_, ?_⟩
  · intro he
    have := h c
    simp only [ite_true] at this
    omega
  · intro hz
    have e (x : ℕ × ℕ) (hx : x ∈ l ++ c :: r) : g x = f x := by
      rw [h]
      split
      · rename_i hh
        have := ht c (by simp)
        have := ht x hx
        omega
      · exact Nat.add_zero _
    rw [List.map_congr_left (l := l) (g := f) (fun x hx => e x (by simp [hx])),
      List.map_congr_left (l := r) (g := f) (fun x hx => e x (by simp [hx]))]
    simp [g, hz]

end MetaMathlibExt.Complexity.NPComplete.Kingdomino
