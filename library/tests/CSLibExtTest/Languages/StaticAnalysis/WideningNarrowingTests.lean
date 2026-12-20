/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.WideningNarrowing

/-!
# Tests for widening and narrowing
-/

open Cslib.AbstractInterpretation

-- The recursion equations have a solution for every input. Check the adjacent-step form
-- of each chain condition on that solution.
variable {α : Type*} [PartialOrder α] {op : α → α → α} {x : ℕ → α}

example (h : IsWidening op) (hx : Monotone x) :
    let y : ℕ → α := Nat.rec (x 0) (fun n a => op a (x (n + 1)))
    ¬ ∀ n, y n < y (n + 1) := by
  intro y hs
  exact h.2 x hx y rfl (fun _ => rfl) (strictMono_nat_of_lt_succ hs)

example (h : IsNarrowing op) (hx : Antitone x) :
    let y : ℕ → α := Nat.rec (x 0) (fun n a => op a (x (n + 1)))
    ¬ ∀ n, y (n + 1) < y n := by
  intro y hs
  exact h.2 x hx y rfl (fun _ => rfl) (strictAnti_nat_of_succ_lt hs)

-- In the reverse order, zero is a common upper bound. Even if the first step is strict,
-- the outputs at indices one and two coincide.
example : IsWidening (fun _ _ : ℕᵒᵈ => OrderDual.toDual 0) := by
  refine ⟨fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩, ?_⟩
  intro x hx y h₀ step h
  exact (h (Nat.lt_succ_self 1)).ne ((step 0).trans (step 1).symm)

-- Keeping the first argument is a narrowing, even when it exceeds the second one.
example : IsNarrowing (fun a _ : α => a) := by
  refine ⟨fun _ _ h => ⟨h, le_rfl⟩, ?_⟩
  intro x hx y h₀ step h
  exact (h (Nat.lt_succ_self 0)).ne (step 0)

-- Neither projection bounds both arguments on the naturals.
example : ¬ IsWidening (fun a _ : ℕ => a) := fun h => Nat.not_succ_le_zero 0 (h.1 0 1).2
example : ¬ IsWidening (fun _ b : ℕ => b) := fun h => Nat.not_succ_le_zero 0 (h.1 1 0).1

-- On equal inputs a narrowing can move neither below nor above their value.
example : ¬ IsNarrowing (fun _ _ : ℕ => 0) := fun h => Nat.not_succ_le_zero 0 (h.1 1 1 le_rfl).1
example : ¬ IsNarrowing (fun _ _ : ℕ => 1) := fun h => Nat.not_succ_le_zero 0 (h.1 0 0 le_rfl).2

-- The bounds alone do not suffice: these operations reproduce a strict input chain.
example : ¬ IsWidening (max : ℕ → ℕ → ℕ) := by
  intro h
  exact h.2 id monotone_id id rfl (fun n => (max_eq_right (Nat.le_succ n)).symm) strictMono_id

example : ¬ IsNarrowing (fun _ b : ℕᵒᵈ => b) := by
  intro h
  exact h.2 OrderDual.toDual (fun _ _ h => h) OrderDual.toDual rfl (fun _ => rfl) (fun _ _ h => h)
