/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.HoudiniGreatestSubset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option

/-! # Tests for Houdini candidate elimination -/

open Cslib.StaticAnalysis.Houdini

/-- Stores are pairs of Booleans `(x, y)`; the loop starts at `(true, true)`. -/
private abbrev swapI (s : Bool × Bool) : Prop := s = (true, true)

/-- The loop guard is always true. -/
private abbrev swapG (_ : Bool × Bool) : Prop := True

/-- The loop body swaps `x` and `y`. -/
private abbrev swapT (s t : Bool × Bool) : Prop := t = (s.2, s.1)

/-- Candidates: `some true` is `x`, `some false` is `y`, and `none` is `¬x`. -/
private def cand : Option Bool → Bool × Bool → Prop
  | some true, s => s.1 = true
  | some false, s => s.2 = true
  | none, s => s.1 = false

/-- Checked together, `x` and `y` form an inductive conjunction: the pair is fixed by a round. -/
private theorem swap_pair_fixed :
    exactFilter swapI swapG swapT cand {some true, some false} = {some true, some false} := by
  rw [exactFilter_eq_self_iff]
  refine ⟨?_, ?_⟩
  · rintro s rfl i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> exact rfl
  · rintro ⟨a, b⟩ t hB - rfl i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hB (some false) (by simp)
    · exact hB (some true) (by simp)

/-- Checked alone, `x` is refuted by the step from `(true, false)` to `(false, true)`. -/
example : some true ∉ exactFilter swapI swapG swapT cand {some true} := by
  rw [mem_exactFilter]
  rintro ⟨-, -, hpres⟩
  have h : false = true := hpres (true, false) (false, true) (by simp [cand]) trivial rfl
  cases h

/-- Checked alone, `y` is refuted by the step from `(false, true)` to `(true, false)`. -/
example : some false ∉ exactFilter swapI swapG swapT cand {some false} := by
  rw [mem_exactFilter]
  rintro ⟨-, -, hpres⟩
  have h : false = true := hpres (false, true) (true, false) (by simp [cand]) trivial rfl
  cases h

/-- Non-vacuity of `greatest_subset`: Houdini returns exactly `{x, y}`, dropping `¬x`, which
fails initiation. -/
example : active swapI swapG swapT cand (Fintype.card (Option Bool)) = {some true, some false} := by
  apply Finset.Subset.antisymm
  · intro i hi
    rcases i with _ | (_ | _)
    · rw [← exactFilter_active_card, mem_exactFilter] at hi
      have h : true = false := hi.2.1 (true, true) rfl
      cases h
    · simp
    · simp
  · exact (greatest_subset swapI swapG swapT cand).2.2 _ swap_pair_fixed

/-- The first unchanged round is reached within `|ι|` rounds and returns the same set. -/
example (n : ℕ) (hn : active swapI swapG swapT cand (n + 1) = active swapI swapG swapT cand n)
    (hfirst : ∀ m < n, active swapI swapG swapT cand (m + 1) ≠ active swapI swapG swapT cand m) :
    n ≤ 3 ∧ active swapI swapG swapT cand n = {some true, some false} := by
  obtain ⟨hle, heq, -⟩ := first_eq_le_card hn hfirst
  refine ⟨by simpa [Fintype.card_option, Fintype.card_bool] using hle, heq.trans ?_⟩
  apply Finset.Subset.antisymm
  · intro i hi
    rcases i with _ | (_ | _)
    · rw [← exactFilter_active_card, mem_exactFilter] at hi
      have h : true = false := hi.2.1 (true, true) rfl
      cases h
    · simp
    · simp
  · exact subset_active_card_of_exactFilter_eq swap_pair_fixed
