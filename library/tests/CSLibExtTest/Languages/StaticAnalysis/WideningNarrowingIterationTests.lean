/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.WideningNarrowingIteration
import Mathlib.Order.BourbakiWitt

/-! # Boundary cases for guarded widening and narrowing -/

open Cslib.StaticAnalysis OmegaCompletePartialOrder
open scoped Classical

private abbrev State := Set Bool

private noncomputable def toMiddle : State →𝒄 State := ContinuousHom.const {false}

private def jumpToTop (_ _ : State) : State := ⊤

private theorem jumpToTop_bounds (a b : State) : a ≤ jumpToTop a b ∧ b ≤ jumpToTop a b :=
  ⟨le_top, le_top⟩

private theorem jumpToTop_chain (x y : ℕ → State) (_ : Monotone x) (_ : y 0 = x 0)
    (hy : ∀ n, y (n + 1) = jumpToTop (y n) (x (n + 1))) : ∃ n, ¬ y n < y (n + 1) := by
  refine ⟨1, ?_⟩
  rw [hy 1, hy 0]
  exact lt_irrefl _

private theorem middle_lt_top : ({false} : State) < ⊤ := by
  apply lt_of_le_of_ne le_top
  intro h
  have hmem : true ∈ ({false} : State) := h.symm ▸ Set.mem_univ true
  simp at hmem

/-- A widening that would jump to top is not invoked when the initial guard holds. -/
example : guardedWidenIterate (ContinuousHom.const (⊥ : State)) jumpToTop 1 = ⊥ := by
  rw [guardedWidenIterate_succ, guardedWidenIterate_zero]
  split
  · rfl
  · rename_i h
    exact (h (le_rfl : (⊥ : State) ≤ ⊥)).elim

private theorem guard_fails_at_bottom : ¬ toMiddle ⊥ ≤ ⊥ := by
  intro h
  have hmem : false ∈ (⊥ : State) := h (by simp [toMiddle])
  simp at hmem

private theorem widen_one : guardedWidenIterate toMiddle jumpToTop 1 = ⊤ := by
  rw [guardedWidenIterate_succ, guardedWidenIterate_zero]
  split
  · rename_i h
    exact (guard_fails_at_bottom h).elim
  · rfl

/-- Guarded widening can settle at a strict prefixed point above the least fixed point. -/
example : ∃ n, let a := guardedWidenIterate toMiddle jumpToTop n
    toMiddle a < a ∧ toMiddle.lfp < a ∧
      ∀ m, n ≤ m → guardedWidenIterate toMiddle jumpToTop m = a := by
  obtain ⟨n, hn, -, hstay⟩ :=
    guardedWidenIterate_stabilizes toMiddle jumpToTop jumpToTop_bounds jumpToTop_chain
  have hn1 : 1 ≤ n := by
    cases n with
    | zero => exact (guard_fails_at_bottom hn).elim
    | succ n => exact Nat.succ_le_succ (Nat.zero_le n)
  have hle := guardedWidenIterate_monotone toMiddle jumpToTop
    (fun a b => (jumpToTop_bounds a b).1) hn1
  rw [widen_one] at hle
  have ha := top_unique hle
  refine ⟨n, ?_, ?_, hstay⟩
  · rw [ha]
    exact middle_lt_top
  · rw [ha, ← toMiddle.lfp_eq]
    exact middle_lt_top

/-- The first-projection narrowing stops even at a bound that is not a fixed point of `F`. -/
example : narrowIterate toMiddle (fun a _ => a) ⊤ 1 = ⊤ ∧ toMiddle ⊤ < ⊤ :=
  ⟨rfl, middle_lt_top⟩

private noncomputable def lowerTop (a b : State) : State := if a = ⊤ then b else a

private theorem lowerTop_bounds (a b : State) (h : b ≤ a) :
    b ≤ lowerTop a b ∧ lowerTop a b ≤ a := by
  unfold lowerTop
  split
  · exact ⟨le_rfl, h⟩
  · exact ⟨h, le_rfl⟩

private theorem lowerTop_chain (x y : ℕ → State) (_ : Antitone x) (_ : y 0 = x 0)
    (hy : ∀ n, y (n + 1) = lowerTop (y n) (x (n + 1))) : ∃ n, ¬ y (n + 1) < y n := by
  by_cases h0 : y 0 = ⊤
  · by_cases h1 : y 1 = ⊤
    · exact ⟨0, fun h => h.ne (h1.trans h0.symm)⟩
    · refine ⟨1, ?_⟩
      rw [hy 1, lowerTop, ite_eq_right h1]
      exact lt_irrefl _
  · refine ⟨0, ?_⟩
    rw [hy 0, lowerTop, ite_eq_right h0]
    exact lt_irrefl _

/-- Starting at an independently supplied bound, narrowing can improve it strictly and all
iterates still lie above their own images, which lie above the least fixed point. -/
example : let v := narrowIterate toMiddle lowerTop ⊤
    v 1 < v 0 ∧ (∀ n, toMiddle.lfp ≤ toMiddle (v n) ∧ toMiddle (v n) ≤ v n) ∧
      ∃ n, ∀ m, n ≤ m → v m = v n := by
  obtain ⟨-, hsound, hstay⟩ :=
    narrowIterate_stabilizes toMiddle lowerTop lowerTop_bounds lowerTop_chain le_top le_top
  refine ⟨?_, hsound, hstay⟩
  rw [narrowIterate_succ, narrowIterate_zero]
  change lowerTop (⊤ : State) {false} < ⊤
  rw [lowerTop, ite_eq_left rfl]
  exact middle_lt_top
