/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.JacobiSum.QuarticGaussian
import Mathlib.Tactic.IntervalCases

open GaussianInt

namespace QuarticJacobiTest

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

local notation "G" => GaussianInt
local notation "π₅" => (⟨-1, 2⟩ : G)

private def values (x : ZMod 5) : G :=
  if x = 0 then 0 else if x = 1 then 1 else if x = 2 then ⟨0, -1⟩ else if x = 3 then ⟨0, 1⟩ else -1

private def χ₅ : MulChar (ZMod 5) G where
  toFun := values
  map_one' := by decide
  map_mul' := by decide
  map_nonunit' := by
    intro x hx
    have : x = 0 := by simpa only [isUnit_iff_ne_zero, not_not] using hx
    subst x; decide

-- Here i reduces to 3 modulo π₅, so the four nonzero character values reduce to 1,2,3,4.
private lemma reduction (t : ℤ) : π₅ ∣ (t : G) - χ₅ t := by
  have h₅ : π₅ ∣ (5 : G) := ⟨⟨-1, -2⟩, by decide⟩
  have h (r : ℤ) (hr : 0 ≤ r) (hr' : r < 5) : π₅ ∣ (r : G) - χ₅ r := by
    interval_cases r
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨⟨0, -1⟩, by decide⟩
    · exact ⟨⟨-1, -1⟩, by decide⟩
    · exact ⟨⟨-1, -2⟩, by decide⟩
  have hr := h (t % 5) (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))
  have ht : π₅ ∣ ((5 * (t / 5) : ℤ) : G) := by push_cast; exact dvd_mul_of_dvd_left h₅ _
  have he : ((t % 5 : ℤ) : ZMod 5) = (t : ZMod 5) := ZMod.intCast_mod t 5
  rw [he] at hr
  convert dvd_add ht hr using 1
  rw [← add_sub_assoc, ← Int.cast_add, Int.mul_ediv_add_emod]

-- A genuine order-four character: the value is π₅, not −π₅ or its conjugate.
example : jacobiSum χ₅ χ₅ = π₅ := by
  have h := jacobiSum_quartic_eq_neg_mul (p := 5) (by decide) π₅ (by decide)
    ⟨⟨0, 1⟩, by decide⟩ χ₅ (fun t ↦ by simpa using reduction t)
  rw [show χ₅ (-1) = -1 by decide, neg_neg, one_mul] at h
  exact h

end QuarticJacobiTest
