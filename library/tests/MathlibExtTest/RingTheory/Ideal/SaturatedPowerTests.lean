/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.SaturatedPower
import Mathlib.Tactic.NormNum

/-!
# Saturated power tests

* With respect to the whole ring, the `j`th saturated power of `U` is `U^j`.
* With respect to the zero ideal of a nontrivial ring, every saturated power is the whole ring.
* In `ℤ`, the first saturated power of `(4)` with respect to `(2)` is `ℤ`, and the first saturated
  power of `(2)` with respect to `(3)` does not contain `1`.
-/

namespace MathlibExtTest.RingTheory.Ideal.SaturatedPower

open _root_.Ideal

variable {C : Type*} [CommRing C]

/-- With respect to the whole ring, the `j`th saturated power of `U` is `U^j`. -/
example (U : Ideal C) (j : ℕ) : U.saturatedPow ⊤ j = U ^ j := by
  ext c
  rw [mem_saturatedPow_iff]
  constructor
  · rintro ⟨t, -, h⟩
    simpa using h 1 (by rw [Ideal.top_pow]; exact Submodule.mem_top)
  · intro hc
    exact ⟨1, le_rfl, fun v _ ↦ (U ^ j).mul_mem_right v hc⟩

/-- With respect to the zero ideal of a nontrivial ring, every saturated power is the whole ring. -/
example [Nontrivial C] (U : Ideal C) (j : ℕ) : U.saturatedPow ⊥ j = ⊤ := by
  rw [eq_top_iff_one, mem_saturatedPow_iff]
  refine ⟨1, le_rfl, fun v hv ↦ ?_⟩
  rw [pow_one, mem_bot] at hv
  simp [hv]

/-- In `ℤ`, the first saturated power of `(4)` with respect to `(2)` is `ℤ`. -/
example : (span {(4 : ℤ)}).saturatedPow (span {2}) 1 = ⊤ := by
  rw [eq_top_iff_one, mem_saturatedPow_iff]
  refine ⟨2, by norm_num, fun v hv ↦ ?_⟩
  rw [span_singleton_pow, mem_span_singleton] at hv
  rw [pow_one, one_mul, mem_span_singleton]
  simpa using hv

/-- In `ℤ`, the first saturated power of `(2)` with respect to `(3)` does not contain `1`. -/
example : (1 : ℤ) ∉ (span {(2 : ℤ)}).saturatedPow (span {3}) 1 := by
  rw [mem_saturatedPow_iff]
  rintro ⟨t, -, h⟩
  have h3 := h (3 ^ t) (by rw [span_singleton_pow]; exact mem_span_singleton_self _)
  rw [pow_one, one_mul, mem_span_singleton] at h3
  have hodd : Odd ((3 : ℤ) ^ t) := Odd.pow ⟨1, by norm_num⟩
  exact Int.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h3)

end MathlibExtTest.RingTheory.Ideal.SaturatedPower
