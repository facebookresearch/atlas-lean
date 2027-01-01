/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.RecurrentTiling

/-! # Tests for recurrent quadrant tilings -/

open Cslib.Decidability WangTile

namespace CSLibExtTest.Computability.Decidability.RecurrentTiling

private def blank : WangTile Bool := ⟨false, false, false, false⟩

-- The designated tile can be the only tile.
example : HasRecurrentTiling {blank} ⟨blank, by simp⟩ := by
  rw [hasRecurrentTiling_iff]
  refine ⟨fun _ => ⟨blank, by simp⟩, fun _ _ => ⟨rfl, rfl⟩, ?_⟩
  simpa using Set.infinite_univ (α := ℕ)

private def mismatch : WangTile Bool := ⟨false, true, false, false⟩

-- No horizontal pair is legal, even after forgetting recurrence.
example : ¬HasRecurrentTiling {mismatch} ⟨mismatch, by simp⟩ := by
  intro h
  obtain ⟨f, hf⟩ := h.hasQuadrantTiling
  have he : (f (0, 0)).1.east = (f (1, 0)).1.west := (hf 0 0).1
  rw [Finset.mem_singleton.mp (f (0, 0)).2, Finset.mem_singleton.mp (f (1, 0)).2] at he
  contradiction

private def lower : WangTile Bool := ⟨true, false, false, false⟩
private def upper : WangTile Bool := ⟨false, true, true, true⟩
private def pair : Finset (WangTile Bool) := {lower, upper}

-- Alternating rows put the designated tile at precisely the odd heights.
example : HasRecurrentTiling pair ⟨upper, by simp [pair]⟩ := by
  let row (m : ℕ) : pair :=
    if m % 2 = 0 then ⟨lower, by simp [pair]⟩ else ⟨upper, by simp [pair]⟩
  rw [hasRecurrentTiling_iff]
  refine ⟨fun p => row p.2, fun n m => ?_, ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
      simp [row, ← Nat.mod_add_mod m 2 1, hm, lower, upper]
  · refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * k + 1)
      (fun _ _ e => Nat.eq_of_mul_eq_mul_left (by decide) (Nat.succ.inj e)) ?_
    intro k
    simp [row, ← Nat.mod_add_mod (2 * k) 2 1]

-- With only blank and upper available, upper can occur only in the bottom row.
example : ¬HasRecurrentTiling {blank, upper} ⟨upper, by simp⟩ := by
  rw [hasRecurrentTiling_iff]
  rintro ⟨f, hf, h⟩
  obtain ⟨_ | m, hm, hpos⟩ := h.exists_gt 0
  · exact (lt_irrefl 0) hpos
  have hv := (hf 0 m).2
  rw [show f (0, m + 1) = ⟨upper, by simp⟩ from hm] at hv
  have ht := (f (0, m)).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ht | ht <;> rw [ht] at hv <;> contradiction

end CSLibExtTest.Computability.Decidability.RecurrentTiling
