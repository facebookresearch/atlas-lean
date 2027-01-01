/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.TwoAbsorbing
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.NormNum

open Ideal

namespace MathlibExtTest.RingTheory.Ideal.TwoAbsorbing

-- The zero ideal and the unit ideal of `ℤ` are excluded.
example : ¬ (⊥ : Ideal ℤ).IsTwoAbsorbing := fun h => h.ne_bot rfl

example : ¬ (⊤ : Ideal ℤ).IsTwoAbsorbing := fun h => h.ne_top rfl

-- The ideal `4ℤ` is two-absorbing: the condition holds in `ZMod 4`.
example : (span {(4 : ℤ)}).IsTwoAbsorbing where
  ne_bot := by simp
  ne_top := by
    rw [Ne, span_singleton_eq_top, Int.isUnit_iff]
    norm_num
  mul_mem_or_mul_mem_or_mul_mem a b c h := by
    have key : ∀ x y z : ZMod 4, x * y * z = 0 → x * y = 0 ∨ x * z = 0 ∨ y * z = 0 := by
      decide
    simp only [mem_span_singleton] at h ⊢
    have h4 : ∀ n : ℤ, (4 : ℤ) ∣ n ↔ (n : ZMod 4) = 0 := fun n => by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd n 4).symm
    simp only [h4, Int.cast_mul] at h ⊢
    exact key _ _ _ h

-- The ideal `8ℤ` is not: `2 * 2 * 2 = 8`, but `2 * 2 = 4` is not a multiple of `8`.
example : ¬ (span {(8 : ℤ)}).IsTwoAbsorbing := by
  intro h
  have h4 := h.mul_mem_or_mul_mem_or_mul_mem 2 2 2 (mem_span_singleton.mpr (by norm_num))
  simp only [or_self, mem_span_singleton] at h4
  norm_num at h4

end MathlibExtTest.RingTheory.Ideal.TwoAbsorbing
