/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.AccessibleSetsFiniteRemoval
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Order.Interval.Finset.Nat

/-! # Finite removal for large sets of common differences -/

namespace MathlibExtTest.AccessibleSetsFiniteRemoval
open MetaMathlibExt

-- Use van der Waerden on the odd positive integers to obtain even differences, then remove a finite initial segment.
-- This tests the conclusion with a genuine large set, not an assumed one.
example (N : ℕ) : IsRLarge 2 {d : ℕ | N < d ∧ Even d} := by
  let D := {d : ℕ | 0 < d ∧ Even d}
  have large : IsRLarge 2 D := by
    refine ⟨fun _ h => h.1, by decide, ?_⟩
    intro c k _
    let lift (v : ℕ) : ℕ+ := ⟨2 * v + 1, Nat.succ_pos _⟩
    obtain ⟨d, hd, b, col, mono⟩ := Combinatorics.exists_mono_homothetic_copy
      (Finset.range k) (fun v => c (lift v))
    refine ⟨fun i => lift (d • i.val + b),
      IsMonochromatic.of_color_eq (fun i => mono i.val (Finset.mem_range.mpr i.isLt)),
      lift b, 2 * d, ⟨by omega, ⟨d, by omega⟩⟩, ?_⟩
    intro i
    change 2 * (d * i.val + b) + 1 = 2 * b + 1 + i.val * (2 * d)
    ring
  have rem := rLarge_sdiff_finite 2 D (Set.Iic N) (by decide) large (Set.finite_Iic N)
  have eqn : D \ Set.Iic N = {d : ℕ | N < d ∧ Even d} := by
    ext d; change (0 < d ∧ Even d) ∧ ¬ d ≤ N ↔ N < d ∧ Even d
    exact ⟨fun h => ⟨Nat.lt_of_not_ge h.2, h.1.2⟩, fun h => ⟨⟨by omega, h.2⟩, h.1.not_ge⟩⟩
  rwa [eqn] at rem

-- One color is genuinely different: all lengths exist with gap one, but none remain
-- after that single gap is removed.
example : IsRLarge 1 {1} ∧ ¬ IsRLarge 1 (({1} : Set ℕ) \ {1}) := by
  constructor
  · refine ⟨by simp, le_rfl, ?_⟩
    intro c k _
    refine ⟨fun i => ⟨i.val + 1, Nat.succ_pos _⟩, fun _ _ => Subsingleton.elim _ _,
      1, 1, rfl, fun i => ?_⟩
    change i.val + 1 = 1 + i.val * 1; omega
  · intro h
    obtain ⟨_, _, _, d, hd, _⟩ := h.2.2 (fun _ => 0) 1 le_rfl
    exact hd.2 hd.1

end MathlibExtTest.AccessibleSetsFiniteRemoval
