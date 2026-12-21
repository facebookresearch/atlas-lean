/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SpecialFunctions.Complex.MultivaluedPow
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Tests for the multivalued complex power

The exponent `1`, the base `1`, the principal value, and the empty set at the base `0`.
-/

open Complex Real

-- With exponent `1`, every value is `exp L = a`.
example {a : ℂ} (ha : a ≠ 0) : multivaluedPow a 1 = {a} := by
  ext w
  simp only [multivaluedPow, one_mul, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨L, hL, hw⟩ => hw ▸ hL,
    fun hw => ⟨log a, Complex.exp_log ha, by rw [hw, Complex.exp_log ha]⟩⟩

-- With base `1`, the logarithms are `2πin`, so the values are `exp (2πinb)`.
example (b : ℂ) :
    multivaluedPow 1 b = Set.range fun n : ℤ => exp (b * (2 * π * n * I)) := by
  rw [multivaluedPow_eq_range one_ne_zero]
  simp only [norm_one, Real.log_one, ofReal_zero, arg_one, zero_add]

-- The principal value `a ^ b = exp (b log a)` is one of the values.
example {a : ℂ} (ha : a ≠ 0) (b : ℂ) : a ^ b ∈ multivaluedPow a b :=
  ⟨log a, Complex.exp_log ha, by rw [cpow_def_of_ne_zero ha, mul_comm]⟩

-- At the base `0` there is no logarithm, so the set is empty.
example (b : ℂ) : multivaluedPow 0 b = ∅ := by
  simp [multivaluedPow, Complex.exp_ne_zero]
