/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.CircularCover.Seam
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.List.MinMax

/-!
# Minimum-cost covering of the circle by supplied arcs

Buy a subfamily of indexed arcs at their nonnegative purchase prices. Minimize the sum
paid, subject to covering **every point** on the unit circle. There are no probabilities,
sheets of a covering map, or order-dependent first-cover times in this objective.
-/

public section
namespace Cslib.Algorithms.Lean.CircularCover
open Finset
variable {n : ℕ}

private def candidate (A : Fin n → Arc) (w : Fin n → ℚ≥0)
    (B : List (ℚ × Vector (Option (Finset (Fin n))) n)) (z : Anchor n) :=
  (fromBank A w B z.2.1 z.2.2).map (fun S => z.1 ∪ S)

/-- **Exact minimum purchase cost and an attaining set of original arc IDs.** Prices
are paid once per ID even if one arc witnesses both extreme seam pieces. Distinct input
IDs may have identical endpoints and unequal prices. Reject malformed coordinates and
return no answer if the catalog leaves a gap.

Source: anchored interval-chain algorithm proved here for the stated coverage objective. -/
def solve (A : Fin n → Arc) (w : Fin n → ℚ≥0) : Option (ℚ≥0 × Finset (Fin n)) :=
  if ∀ i, (A i).valid = true then
    let zs := anchors A; let B := bank A w (zs.map (fun z => z.2.2))
    ((zs.filterMap (candidate A w B)).minOn? (price w)).map (fun S => (price w S,S))
  else none

/-- **Acceptance, attainment and optimality against every purchasing decision.** The
catalog is accepted precisely when its coordinates are valid and it covers the circle.
The actual selected subfamily covers every point of `AddCircle 1`, its distinct-ID costs
sum to the reported value, and every other covering subfamily costs at least that much.

Source: completeness of the seam reduction and interval optimization proved here. -/
theorem solve_spec (A : Fin n → Arc) (w : Fin n → ℚ≥0) :
    ((solve A w).isSome ↔ (∀ i, (A i).valid = true) ∧ Covers A univ) ∧
    ∀ v S, solve A w = some (v,S) → Covers A S ∧ price w S = v ∧
      IsLeast {t | ∃ F, Covers A F ∧ price w F = t} v := by
  by_cases valid : ∀ i, (A i).valid = true
  · let goals := (anchors A).map (fun z => z.2.2); let B := bank A w goals
    let l := (anchors A).filterMap (candidate A w B)
    have lookup {z : Anchor n} (m : z ∈ anchors A) :
        fromBank A w B z.2.1 z.2.2 = line A w z.2.1 z.2.2 :=
      fromBank_eq _ _ _ _ _ (List.mem_map_of_mem m)
    have sound {S} (m : S ∈ l) : Covers A S := by
      obtain ⟨z,mz,c⟩ := List.mem_filterMap.mp m
      rw [candidate,lookup mz] at c
      obtain ⟨F,ret,rfl⟩ := Option.map_eq_some_iff.mp c
      exact anchored_cover mz (((line_spec A w _ _ (anchor_grid mz)).1 F ret).1)
    have dominate {F} (cover : Covers A F) : ∃ S ∈ l, price w S ≤ price w F := by
      obtain ⟨z,mz,sub,span⟩ := anchors_complete valid cover
      obtain ⟨S,ret,best⟩ := (line_spec A w _ _ (anchor_grid mz)).2 _ span
      have chain := ((line_spec A w _ _ (anchor_grid mz)).1 S ret).2
      have ds : Disjoint z.1 S := disjoint_left.mpr (fun {i} m h => by
        have yes := anchor_seam mz i m; have no := (chain i h).1; simp [yes] at no)
      have costs : price w z.1 + price w (F \ z.1) = price w F := by
        rw [add_comm]; change (∑ i ∈ F \ z.1, w i) + ∑ i ∈ z.1, w i = _
        rw [← sum_union sdiff_disjoint,sdiff_union_of_subset sub]; rfl
      refine ⟨z.1 ∪ S,List.mem_filterMap.mpr ⟨z,mz,by simp [candidate,lookup mz,ret]⟩,?_⟩
      change (∑ i ∈ z.1 ∪ S, w i) ≤ _; rw [sum_union ds,← costs]
      exact add_le_add_right best _
    rw [solve,ite_eq_left valid]; change (((l.minOn? (price w)).map _).isSome ↔ _) ∧
      ∀ v S, (l.minOn? (price w)).map _ = some (v,S) → _
    by_cases empty : l = []
    · have no : ¬ Covers A univ := by
        intro h; obtain ⟨S,m,_⟩ := dominate h; rw [empty] at m; cases m
      simp [empty,no]
    · let win := l.minOn (price w) empty; have mem : win ∈ l := List.minOn_mem
      have result := sound mem
      have catalog : Covers A univ := by
        intro p; obtain ⟨i,_,hi⟩ := result p; exact ⟨i,mem_univ _,hi⟩
      rw [List.minOn?_eq_some_minOn empty]; refine ⟨⟨fun _ => ⟨valid,catalog⟩,fun _ => rfl⟩,?_⟩
      rintro _ _ eq; cases eq; refine ⟨result,rfl,⟨win,result,rfl⟩,?_⟩
      rintro _ ⟨F,cover,rfl⟩; obtain ⟨S,m,cheap⟩ := dominate cover
      exact (List.apply_minOn_le_of_mem (f := price w) m).trans cheap
  · have ret : solve A w = none := by rw [solve,ite_eq_right valid]
    simp [ret,valid]

/-- **A purchase budget is attainable exactly at or above the optimum.** This compares
with arbitrary subfamilies, including those containing redundant or zero-price arcs.
Coordinates are checked independently of the budget.

Source: decision consequence of the exact optimum proved here. -/
theorem budget_iff (A : Fin n → Arc) (w : Fin n → ℚ≥0) (k : ℚ≥0) :
    (∃ v S, solve A w = some (v,S) ∧ v ≤ k) ↔
      (∀ i, (A i).valid = true) ∧ ∃ F, Covers A F ∧ price w F ≤ k := by
  obtain ⟨accept,spec⟩ := solve_spec A w; constructor
  · rintro ⟨v,S,ret,le⟩; obtain ⟨cover,cost,_⟩ := spec _ _ ret
    exact ⟨(accept.mp (Option.isSome_iff_exists.mpr ⟨_,ret⟩)).1,S,cover,cost.trans_le le⟩
  · rintro ⟨valid,F,cover,le⟩; have all : Covers A univ := by
      intro p; obtain ⟨i,_,ok⟩ := cover p; exact ⟨i,mem_univ _,ok⟩
    obtain ⟨⟨v,S⟩,ret⟩ := Option.isSome_iff_exists.mp (accept.mpr ⟨valid,all⟩)
    exact ⟨v,S,ret,((spec _ _ ret).2.2.2 ⟨F,cover,rfl⟩).trans le⟩


/-- **The returned optimum purchases at most two seam arcs.** This is a property of
the actual output, even with zero-cost ties, not just the existence of some equally
cheap subcover. Whole-circle candidates and repeated IDs across roles obey the same bound.

Source: follows here from disjoint ordinary-chain reconstruction and the seam pair bound. -/
theorem bought_seam_card {A : Fin n → Arc} {w : Fin n → ℚ≥0} {v S} (ret : solve A w = some (v, S)) :
    (S.filter (fun i => (A i).seam = true)).card ≤ 2 := by
  let goals := (anchors A).map (fun z => z.2.2); let B := bank A w goals
  let l := (anchors A).filterMap (candidate A w B)
  have val := ((solve_spec A w).1.mp (Option.isSome_iff_exists.mpr ⟨_,ret⟩)).1
  rw [solve,ite_eq_left val] at ret
  obtain ⟨Q,eq,pair⟩ := Option.map_eq_some_iff.mp ret; obtain ⟨_,rfl⟩ := Prod.mk.inj pair
  change l.minOn? (price w) = some Q at eq
  by_cases empty : l = []
  · simp [empty] at eq
  rw [List.minOn?_eq_some_minOn empty,Option.some.injEq] at eq
  have m : Q ∈ l := eq ▸ List.minOn_mem
  obtain ⟨z,mz,found⟩ := List.mem_filterMap.mp m
  rw [candidate,fromBank_eq (goals := goals) _ _ _ _ (List.mem_map_of_mem mz)] at found
  obtain ⟨T,h,rfl⟩ := Option.map_eq_some_iff.mp found
  have only := ((line_spec A w _ _ (anchor_grid mz)).1 T h).2
  apply (Finset.card_le_card _).trans (anchor_card mz); intro i mi
  obtain ⟨union,yes⟩ := Finset.mem_filter.mp mi; rcases Finset.mem_union.mp union with a|t
  · exact a
  · have no := (only i t).1; simp [yes] at no

/-- **Unit tolls recover the least number of purchased original arcs.** Generally the
cheapest cover may use more arcs; minimizing the number of arcs is not the objective
with nonuniform tolls.

Source: direct specialization of the purchase-cost theorem here. -/
theorem unit_minimum {A : Fin n → Arc} {v S} (ret : solve A (fun _ => 1) = some (v, S)) :
    IsLeast {k : ℕ | ∃ F, Covers A F ∧ F.card = k} S.card := by
  obtain ⟨cover,cost,best⟩ := (solve_spec ..).2 _ _ ret
  refine ⟨⟨S,cover,rfl⟩,?_⟩; rintro _ ⟨F,h,rfl⟩
  have le := best.2 ⟨F,h,rfl⟩; rw [← cost] at le; simpa [price] using le

end Cslib.Algorithms.Lean.CircularCover
