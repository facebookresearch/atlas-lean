/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.HaymanRobertson39
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! # Tests for `MathlibExt.Analysis.HaymanRobertson39` -/

open MathlibExt.Analysis.HaymanRobertson39Wanted

namespace MathlibExtTest.HaymanRobertson39

-- Test section: the hypotheses are satisfiable. The identity map is in the class `S`, has real
-- Taylor coefficients, is close-to-convex, and is its own normalized odd square root.
private theorem id_isSchlicht : haymanIsSchlicht fun z : ℂ ↦ z :=
  ⟨fun _ _ ↦ analyticAt_id, Set.injOn_id _, rfl, hasDerivAt_id 0⟩

private theorem id_hasRealCoeffs : haymanHasRealCoeffs fun z : ℂ ↦ z := by
  intro n
  rcases n with _ | _ | n
  · simp
  · simp
  · rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp [Function.iterate_fixed]

private theorem id_isCloseToConvex : haymanIsCloseToConvex fun z : ℂ ↦ z := by
  refine ⟨id_isSchlicht, fun z ↦ z, 0, ⟨id_isSchlicht, fun z _ hz ↦ ?_⟩, fun z _ hz ↦ ?_⟩ <;>
    simp [hz]

private theorem id_isOddSqrt : haymanIsOddSqrt (fun z ↦ z) fun z : ℂ ↦ z :=
  ⟨fun _ _ ↦ analyticAt_id, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, hasDerivAt_id 0⟩

-- Test section: both clauses of the theorem, applied to the identity map.
example : haymanRobertsonBound (fun z ↦ z) 3 :=
  conjecture_holds.1 _ _ id_isSchlicht id_hasRealCoeffs id_isOddSqrt 3 (by decide)

example : haymanRobertsonBound (fun z ↦ z) 3 :=
  conjecture_holds.2 _ _ id_isSchlicht id_isCloseToConvex id_isOddSqrt 3 (by decide)

-- The bound can fail: the function `2 z` has `|c₁|² = 4 > 1`, so the normalization matters.
example : ¬ haymanRobertsonBound (fun z ↦ 2 * z) 1 := by
  simp [haymanRobertsonBound, haymanOddSqrtCoeff]

-- For `n = 2` the theorem bounds the third coefficient by `1`.
example {f h : ℂ → ℂ} (hf : haymanIsSchlicht f) (hc : haymanIsCloseToConvex f)
    (hh : haymanIsOddSqrt h f) : ‖haymanOddSqrtCoeff h 3‖ ≤ 1 := by
  have h2 := conjecture_holds.2 f h hf hc hh 2 (by decide)
  have h1 : haymanOddSqrtCoeff h 1 = 1 := by
    simp [haymanOddSqrtCoeff, hh.2.2.2.2.deriv]
  simp only [haymanRobertsonBound, Finset.sum_range_succ, Finset.sum_range_zero, mul_zero,
    zero_add, h1, norm_one, one_pow, mul_one, Nat.cast_ofNat] at h2
  norm_num at h2
  nlinarith [norm_nonneg (haymanOddSqrtCoeff h 3)]

end MathlibExtTest.HaymanRobertson39
