/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmalgamSQ.Corridors
import Mathlib.Data.Nat.Dist

/-! # A single marked point and a folded transition on the natural number ray -/

open MathlibExt.GroupTheory.AmalgamSQ

namespace AmalgamSQTest

private def ray : Tree ℕ where
  dist := Nat.dist
  zero _ _ := ⟨Nat.eq_of_dist_eq_zero, Nat.dist_eq_zero⟩
  symm := Nat.dist_comm
  triangle x y z := by unfold Nat.dist; omega
  point x y i hi := by
    unfold Nat.dist at *
    by_cases h : x ≤ y
    · exact ⟨x + i, by omega, by omega⟩
    · exact ⟨x - i, by omega, by omega⟩
  tripod x y z w h := by unfold Nat.dist at *; omega

private def seg (a b : ℕ) : Set ℕ := {i | a ≤ i ∧ i ≤ b}

private theorem convex (a b : ℕ) : ray.Convex (seg a b) := by
  intro x y z hx hz h
  simp only [seg, Set.mem_ofPred_eq, Tree.On, ray, Nat.dist] at *
  omega

private theorem thin (s : Set ℕ) : ray.Thin 1 s (seg 4 5) := by
  intro x y _ hx _ hy
  simp only [seg, Set.mem_ofPred_eq, ray, Nat.dist] at *
  omega

private theorem clear (x y : ℕ) : ray.Clear 1 (seg 4 5) x y := by
  intro u v hu hv _ _
  exact Nat.le_trans (thin (seg 4 5) hu hu hv hv) (by decide)

example : ray.On 0 5 11 ∧ 1 ≤ ray.dist 0 11 ∧ ray.Clear 1 (seg 4 5) 0 11 := by
  have h : ray.Guard 1 (seg 4 5) 0 5 11 :=
    Tree.guard_of_tails (a := 0) (b := 11) (convex 0 11) (thin _) (by simp [seg])
      (by simp [seg]) (by unfold Tree.On; decide) (by decide) (by decide)
      (fun _ h _ => h) (fun _ h _ => h)
  exact (Tree.Corridor.step (clear _ _) h (.last (clear _ _))).chord (convex 4 5)

-- The itinerary through anchors 0, 11, 10, 21 doubles back across [10,11].
-- Both marked points survive, even though the two anchors occur in the wrong order.
example : ray.On 0 5 21 ∧ 2 ≤ ray.dist 0 21 ∧ ray.Clear 1 (seg 4 5) 0 21 := by
  have hab : ray.Thin 1 (seg 0 11) (seg 10 21) := by
    intro x y hx hx' hy hy'
    simp only [seg, Set.mem_ofPred_eq, ray, Nat.dist] at *
    omega
  have ha : ray.Thin 1 (seg 0 11) (seg 10 11) := by
    intro x y _ hx _ hy
    simp only [seg, Set.mem_ofPred_eq, ray, Nat.dist] at *
    omega
  have hb : ray.Thin 1 (seg 10 21) (seg 10 11) := by
    intro x y _ hx _ hy
    simp only [seg, Set.mem_ofPred_eq, ray, Nat.dist] at *
    omega
  have h : ray.Guard 1 (seg 4 5) 0 5 16 := by
    refine Tree.guard_of_tails (a := 0) (b := 11) (convex 0 11) (thin _) (by simp [seg])
      (by simp [seg]) (by unfold Tree.On; decide) (by decide) (by decide) (fun _ h _ => h) ?_
    exact fun _ hu hd => Tree.protected_tail (b := 10) (convex 0 11) (convex 10 21)
      (convex 10 11) ha hab (by simp [seg]) (by simp [seg]) (by simp [seg])
      (by decide) (by simp [seg]) (by simp [seg]) (by simp [seg]) hu hd
  have g : ray.Guard 1 (seg 4 5) 5 16 21 := by
    refine Tree.guard_of_tails (a := 10) (b := 21) (convex 10 21) (thin _) (by simp [seg])
      (by simp [seg]) (by unfold Tree.On; decide) (by decide) (by decide) ?_ (fun _ h _ => h)
    exact fun _ hu hd => Tree.protected_tail (b := 11) (convex 10 21) (convex 0 11)
      (convex 10 11) hb hab.symm (by simp [seg]) (by simp [seg])
      (by simp [seg]) (by decide) (by simp [seg]) (by simp [seg])
      (by simp [seg]) hu hd
  have hmiss : Disjoint (seg 10 11) (seg 4 5) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    simp only [seg, Set.mem_ofPred_eq] at *
    omega
  have gap : ray.Clear 1 (seg 4 5) 5 16 :=
    Tree.clear_gap (a := 11) (b := 10) (convex 0 11) (convex 10 21) (convex 10 11)
      (convex 4 5) hmiss (thin _) (thin _) (by simp [seg]) (by simp [seg])
      (by simp [seg]) (by simp [seg]) (by simp [seg]) (by simp [seg])
  exact (Tree.Corridor.step (clear _ _) h (.step gap g (.last (clear _ _)))).chord (convex 4 5)

end AmalgamSQTest
