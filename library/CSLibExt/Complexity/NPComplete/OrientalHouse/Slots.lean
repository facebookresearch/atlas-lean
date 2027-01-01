/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Weld
import Mathlib.Tactic.FinCases

/-!
# Clockwise numbering of the three types of switch

Each arm contributes four consecutive slots of the main switch: the inner
three in reverse of the constraint's order, followed by the dummy. Its gap
holds two transpositions. Every abstract slot has a physical address in one
of these three types of switch.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Net

open Track

variable {A : Type} {n : ℕ} (N : Net A)

/-- Four consecutive main slots per incidence. The hub has width `2 * n` blocks. -/
def mainSlot (arms : Fin n → A) (j : Fin (2 * (2 * n))) : A × Track :=
  (arms ⟨j.val / 4, by omega⟩, if j.val % 4 = 0 then right else if j.val % 4 = 1 then center
    else if j.val % 4 = 2 then left else dummy)

/-- Slots of either auxiliary core in the gap after `a`, from left to right at its outlets. -/
def gapSlot (a : A) (second : Bool) (j : Fin 2) : A × Track :=
  if second then if j = 0 then (a, after) else (N.sig a, east)
  else if j = 0 then (a, west) else (a, before)

variable {arms : Fin n → A}

/-- The main core advances across an arm boundary precisely at a dummy slot. -/
theorem mainSlot_next (next : ∀ j, arms (finRotate _ j) = N.sig (arms j))
    (j : Fin (2 * (2 * n))) : mainSlot arms (finRotate _ j) = N.advance (mainSlot arms j) := by
  let i : Fin n := ⟨j.val / 4, by omega⟩
  let k := finRotate (2 * (2 * n)) j
  let t : Fin n := ⟨k.val / 4, by omega⟩
  have step := Switch.next_spec j
  change (k.val = j.val + 1 ∧ _) ∨ (k.val = 0 ∧ _) at step
  by_cases h : j.val % 4 = 3
  · have he : t = finRotate n i := by
      have u := Switch.next_spec i
      apply Fin.ext
      dsimp only [t, i] at u ⊢
      omega
    have e := (congrArg arms he).trans (next i)
    have hk : k.val % 4 = 0 := by omega
    change mainSlot arms k = _
    simp only [mainSlot, hk, h, ite_true, advance, show ¬ (3 : ℕ) = 0 by decide,
      show ¬ (3 : ℕ) = 1 by decide, show ¬ (3 : ℕ) = 2 by decide, ite_false]
    exact Prod.ext e rfl
  · have e : arms t = arms i := congrArg arms (Fin.ext (by dsimp only [t, i]; omega))
    change mainSlot arms k = _
    unfold mainSlot
    split_ifs <;> first | omega | exact Prod.ext e rfl

theorem gapSlot_next (a : A) (b : Bool) (j : Fin 2) :
    N.gapSlot a b (finRotate _ j) = N.advance (N.gapSlot a b j) := by
  cases b <;> fin_cases j <;> norm_num [gapSlot, advance, finRotate_apply]

/-- Every main slot is present at an arm on the main core. -/
theorem mainSlot_at (arms : Fin n → A) (i : Fin n) (k : Fin 4) :
    mainSlot arms ⟨4 * i.val + k.val, by omega⟩ =
      (arms i, ![right, center, left, dummy] k) := by
  apply Prod.ext
  · exact congrArg arms (Fin.ext (by dsimp only [mainSlot]; omega))
  · have h : (4 * i.val + k.val) % 4 = k.val := by omega
    simp only [mainSlot, h]
    fin_cases k <;> rfl

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Net
