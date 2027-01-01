/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Int.Basic

import Mathlib.Tactic

/-!
# Joining an isolated vertex to a set of vertices
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

open Classical in
/-- The degree as an integer. -/
noncomputable def dg {V : Type*} [Fintype V] (L : SimpleGraph V) (x : V) : ℤ :=
  (#{y | L.Adj x y} : ℤ)

/-- Join `u` to every vertex of `A`. -/
def addStar {V : Type*} (L : SimpleGraph V) (u : V) (A : Finset V) : SimpleGraph V where
  Adj x y := L.Adj x y ∨ (x = u ∧ y ∈ A ∧ y ≠ u) ∨ (y = u ∧ x ∈ A ∧ x ≠ u)
  symm.symm x y h := by
    rcases h with h | h | h
    · exact .inl h.symm
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  loopless.irrefl x h := by
    rcases h with h | h | h
    · exact h.ne rfl
    · exact h.2.2 h.1
    · exact h.2.2 h.1

section

variable {V : Type*} [Fintype V] {L : SimpleGraph V} {u : V} {A : Finset V}

omit [Fintype V] in
private theorem le_addStar : L ≤ addStar L u A := fun _ _ h => .inl h

/-- Joining an isolated centre to a set not containing it gives it degree `#A`. -/
theorem dg_addStar_self (hu : ∀ y, ¬ L.Adj u y) (hA : u ∉ A) : dg (addStar L u A) u = #A := by
  classical
  unfold dg
  congr 2
  ext y
  simp only [addStar, mem_filter, mem_univ, true_and, hu, false_or]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact absurd h.1 (fun h' => h.2.2 rfl)
  · exact fun h => .inl ⟨h, fun h' => hA (h' ▸ h)⟩

open Classical in
/-- Adding a star at an isolated centre raises the degree of each other vertex by one if it is a
leaf and by zero otherwise. -/
theorem dg_addStar_of_ne (hu : ∀ y, ¬ L.Adj u y) {x : V} (hx : x ≠ u) :
    dg (addStar L u A) x = dg L x + if x ∈ A then 1 else 0 := by
  unfold dg
  split_ifs with h
  · have : ({y | (addStar L u A).Adj x y} : Finset V) = insert u ({y | L.Adj x y} : Finset V) := by
      ext y
      simp only [addStar, mem_filter, mem_univ, true_and, mem_insert, hx, false_and, false_or]
      constructor
      · rintro (h1 | h1)
        · exact .inr h1
        · exact .inl h1.1
      · rintro (h1 | h1)
        · exact .inr ⟨h1, h, hx⟩
        · exact .inl h1
    rw [this, card_insert_of_notMem]
    · push_cast; ring
    · simpa using fun h1 => hu x h1.symm
  · have : ({y | (addStar L u A).Adj x y} : Finset V) = ({y | L.Adj x y} : Finset V) := by
      ext y
      simp [addStar, hx, h]
    rw [this, add_zero]

omit [Fintype V] in
/-- An isolated vertex reaches only itself. -/
theorem eq_of_reachable_isolated (hu : ∀ y, ¬ L.Adj u y) {x : V} (h : L.Reachable u x) :
    x = u := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ h1 ih => subst ih; exact absurd h1 (hu _)

omit [Fintype V] in
/-- After joining an isolated centre to a set of other vertices, it reaches precisely itself and
the original components of those vertices. -/
theorem reachable_addStar_self (hu : ∀ y, ¬ L.Adj u y) (hA : u ∉ A) {y : V} :
    (addStar L u A).Reachable u y ↔ y = u ∨ ∃ a ∈ A, L.Reachable a y := by
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact .inl rfl
    | @tail b c _ h1 ih =>
      rcases h1 with h1 | h1 | h1
      · rcases ih with rfl | ⟨a, ha, hab⟩
        · exact absurd h1 (hu _)
        · exact .inr ⟨a, ha, hab.trans h1.reachable⟩
      · exact .inr ⟨c, h1.2.1, .rfl⟩
      · exact .inl h1.1
  · rintro (rfl | ⟨a, ha, h⟩)
    · exact .rfl
    · have h1 : (addStar L u A).Adj u a := .inr (.inl ⟨rfl, ha, fun h' => hA (h' ▸ ha)⟩)
      exact h1.reachable.trans (h.mono le_addStar)

omit [Fintype V] in
/-- Adding a star at an isolated centre does not change reachability from any other vertex whose
component misses the leaves. -/
theorem reachable_addStar_of_not (hu : ∀ y, ¬ L.Adj u y) {x y : V} (hx : x ≠ u)
    (hxA : ∀ a ∈ A, ¬ L.Reachable a x) :
    (addStar L u A).Reachable x y ↔ L.Reachable x y := by
  refine ⟨fun h => ?_, fun h => h.mono le_addStar⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .rfl
  | @tail b c _ h1 ih =>
    rcases h1 with h1 | h1 | h1
    · exact ih.trans h1.reachable
    · exact absurd (eq_of_reachable_isolated hu (h1.1 ▸ ih.symm)) hx
    · exact absurd ih.symm (hxA b h1.2.1)

end

end MathlibExt.GraphTheory.HamiltonCyclePacking
