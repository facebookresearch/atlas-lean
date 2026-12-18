/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
public import Mathlib.Logic.Function.Basic

/-! # Closest Stack Tape -/

@[expose] public section

namespace Cslib.Complexity.ClosestWorkTape

open Function

/- A work-tape head sits at the first blank above the stack. Cells to its
right are blank, and a peek to the left sees the top of the stack. -/
structure Holds (xs : List Bool) (head : ℤ) (tape : ℤ → Option Bool) : Prop where
  below : ∀ i : ℕ, tape (head - (i : ℤ) - 1) = xs[i]?
  above : ∀ x ≥ head, tape x = none

lemma holds_empty (head : ℤ) : Holds [] head (fun _ => none) := ⟨fun _ => rfl, fun _ _ => rfl⟩

lemma read_top {xs : List Bool} {head : ℤ} {tape : ℤ → Option Bool} (h : Holds xs head tape) :
    tape (head - 1) = xs.head? := by
  have h₀ := h.below 0
  rw [show head - ((0 : ℕ) : ℤ) - 1 = head - 1 from by omega] at h₀
  cases xs <;> exact h₀

lemma push {xs : List Bool} {head : ℤ} {tape : ℤ → Option Bool} (h : Holds xs head tape) (b :
  Bool) :
    Holds (b :: xs) (head + 1) (update tape head (some b)) := by
  constructor
  · intro i
    cases i with
    | zero =>
      have he : head + 1 - ((0 : ℕ) : ℤ) - 1 = head := by omega
      simp only [he, update_self, List.getElem?_cons_zero]
    | succ i =>
      have he : head + 1 - ((i+1 : ℕ) : ℤ) - 1 = head - (i : ℤ) - 1 := by omega
      rw [he, update_of_ne (by omega)]
      exact h.below i
  · intro x hx
    rw [update_of_ne (by omega)]
    exact h.above x (by omega)

lemma pop {xs : List Bool} {head : ℤ} {tape : ℤ → Option Bool} {b : Bool}
    (h : Holds (b :: xs) head tape) :
    Holds xs (head - 1) (update tape (head - 1) none) := by
  constructor
  · intro i
    rw [update_of_ne (by omega)]
    have he : (head - 1) - (i : ℤ) - 1 = head - ((i+1 : ℕ) : ℤ) - 1 := by omega
    rw [he]
    exact h.below (i+1)
  · intro x hx
    by_cases he : x = head - 1
    · rw [he, update_self]
    · rw [update_of_ne he]
      exact h.above x (by omega)

end Cslib.Complexity.ClosestWorkTape
