/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import MathlibExt.Combinatorics.SetFamily.OverlapUnionBound
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Counting incidences by intersections

Count the second moment of incidence degrees by ordered pairs of sets.
For a graph we allow a larger bound on common neighbors of adjacent vertices.
-/

namespace MathlibExt.Geometry.MotionIncidences

variable {α β : Type}

private theorem ordered_intersections [DecidableEq α] (A : List (Finset α)) :
    (A.map Finset.card).sum + 2 * Finset.OverlapBound.pairOverlap A =
      (A.map fun s => (A.map fun t => (s ∩ t).card).sum).sum := by
  induction A with
  | nil => simp [Finset.OverlapBound.pairOverlap]
  | cons S A ih =>
    have e (T : Finset α) : (T ∩ S).card = (S ∩ T).card := by rw [Finset.inter_comm]
    simp only [List.map_cons, List.sum_cons, Finset.inter_self, Finset.OverlapBound.pairOverlap]
    rw [List.sum_map_add]
    simp_rw [e]
    omega

/-- For a finite family of subsets of `S`, the square of the sum of their
sizes is at most the size of `S` times the sum of all ordered intersection
sizes, including the diagonal. This is the ordered form of
`Finset.OverlapBound.mass_sq_le_union_mul`. -/
public theorem incidence_square [DecidableEq α] (S : Finset α) (T : Finset β) (f : β → Finset α)
    (h : ∀ b ∈ T, f b ⊆ S) :
    (∑ b ∈ T, (f b).card) ^ 2 ≤
      S.card * ∑ b ∈ T, ∑ c ∈ T, (f b ∩ f c).card := by
  classical
  let A := T.toList.map f
  have hu : A.toFinset.biUnion id ⊆ S := by
    intro x hx
    obtain ⟨U, hU, hu⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hU)
    exact h b (Finset.mem_toList.mp hb) hu
  have hc := (Finset.OverlapBound.mass_sq_le_union_mul A).trans
    (Nat.mul_le_mul_right _ (Finset.card_le_card hu))
  rw [ordered_intersections] at hc
  simpa only [A, List.map_map, Function.comp_def, Finset.sum_map_toList] using hc

/-- Members of a finite set related to a given first argument. -/
@[expose] public noncomputable def neighbors (S : Finset α) (R : α → α → Prop) (x : α) :
    Finset α := by
  classical
  exact S.filter (R x)

/-- Ordered pairs of members of a finite set satisfying a relation. -/
@[expose] public noncomputable def pairs (S : Finset α) (R : α → α → Prop) : Finset (α × α) := by
  classical
  exact (S ×ˢ S).filter fun p => R p.1 p.2

variable {S : Finset α} {R : α → α → Prop}

/-- Membership in a neighborhood requires membership in the set and the relation. -/
public theorem mem_neighbors {x y : α} :
    y ∈ neighbors S R x ↔ y ∈ S ∧ R x y := by
  classical
  exact Finset.mem_filter

/-- Membership in the ordered pair set unpacks both endpoints and the relation. -/
public theorem mem_pairs {p : α × α} :
    p ∈ pairs S R ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ R p.1 p.2 := by
  simp only [pairs, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- The number of ordered pairs satisfying a relation is the sum of the
corresponding neighborhood sizes. -/
public theorem card_pairs (S : Finset α) (R : α → α → Prop) :
    (pairs S R).card = ∑ x ∈ S, (neighbors S R x).card := by
  classical
  simp only [pairs, neighbors, Finset.card_filter, Finset.sum_product]

private theorem solve_square {n E d k : ℕ} (hn : n ≤ k ^ 2)
    (he : E ^ 2 ≤ n * (n * (n * (d * d + 1)) + k * E)) :
    E ≤ (d + 2) * n * k := by
  by_contra! h
  have he' : (d + 1) * n * k < E := by nlinarith
  have hsq := Nat.mul_le_mul_left (n ^ 2) hn
  have hl : n * (n * (n * (d * d + 1))) ≤ ((d + 1) * n * k) ^ 2 := by
    nlinarith only [Nat.mul_le_mul (show d * d + 1 ≤ (d + 1) ^ 2 by nlinarith)
      hsq]
  nlinarith only [he, hl, Nat.mul_lt_mul_of_pos_right h (show 0 < E by omega),
    Nat.mul_le_mul_left ((d + 1) * n * k) he'.le]

/-- On a finite vertex set of size at most `k²`, if distinct vertices have
at most `d²` common out-neighbors plus an allowance of `k` when the first
is related to the second, the number of ordered pairs `(x,y)` in the vertex set
satisfying `R x y` is at most `(d+2)k` times the vertex count. -/
public theorem card_pairs_le_of_common [DecidableEq α] [DecidableRel R] {d k : ℕ}
    (hk : S.card ≤ k ^ 2)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (neighbors S R x ∩ neighbors S R y).card ≤
        d * d + (if R x y then k else 0)) :
    (pairs S R).card ≤ (d + 2) * S.card * k := by
  classical
  rw [card_pairs]
  apply solve_square hk
  refine (incidence_square S S (neighbors S R) (fun _ _ _ hx =>
    (mem_neighbors.mp hx).1)).trans (Nat.mul_le_mul_left _ ?_)
  rw [Finset.mul_sum, show S.card * (S.card * (d * d + 1)) =
      ∑ _x ∈ S, S.card * (d * d + 1) by simp,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  calc
    _ ≤ ∑ y ∈ S, (d * d + (if y = x then S.card else 0) +
        k * (if R x y then 1 else 0)) := by
      refine Finset.sum_le_sum fun y hy => ?_
      by_cases he : y = x
      · subst y
        have hu : (neighbors S R x ∩ neighbors S R x).card ≤ S.card :=
          Finset.card_le_card fun z hz => (mem_neighbors.mp (Finset.mem_inter.mp hz).1).1
        rw [ite_eq_left rfl]
        omega
      · simpa [he, mul_ite] using h x hx y hy (Ne.symm he)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_eq', ite_eq_left hx, Finset.sum_boole, Nat.cast_id]
      rw [mul_add S.card, mul_one]
      rw [mul_left_comm d S.card d]
      congr 2
      apply congrArg Finset.card
      ext y
      rw [mem_neighbors, Finset.mem_filter]

end MathlibExt.Geometry.MotionIncidences
