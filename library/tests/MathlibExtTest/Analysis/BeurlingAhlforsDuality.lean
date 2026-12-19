/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.BeurlingAhlforsDuality

/-! Tests for `MathlibExt.Analysis.BeurlingAhlforsDuality`. -/

set_option autoImplicit false

namespace MathlibExtTest.BeurlingAhlforsDuality

open MathlibExt.Analysis.BeurlingAhlfors MathlibExt.Analysis.BeurlingAhlforsDuality
open MathlibExt.Analysis.BeurlingAhlforsConformalBound

/-- At `p = 3/2` the conjugate exponent is `3`, so the bound is `√(2 · 3 · 2) = √12`. -/
example : IsBound (3 / 2) (Real.sqrt (2 * 3 * (3 - 1))) := by
  have h := isBound_sqrt_two_mul_pstar (p := 3 / 2) (by norm_num)
  have hs : pstar (3 / 2) = 3 := by rw [pstar_of_lt_two] <;> norm_num
  rwa [hs] at h

/-- A bound at `q = 3` transfers to `p = 3/2` with the same constant. -/
example {C : ℝ} (hC : 0 < C) (h : IsBound 3 C) : IsBound (3 / 2) C :=
  isBound_of_isBound_holderConjugate (by norm_num) (by
    rw [Real.holderConjugate_iff]; norm_num) hC h

/-- `p* = p` from `2` on. -/
example : pstar 5 = 5 := pstar_of_two_le (by norm_num)

/-- The duality test function is now continuous for every `p > 1`. -/
example : Continuous (dualPow (3 / 2)) := continuous_dualPow (by norm_num)

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsDuality.fourier_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsDuality.fourier_conj

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsDuality.contDiff_conj_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsDuality.contDiff_conj_comp

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsDuality.hasCompactSupport_conj_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsDuality.hasCompactSupport_conj_comp

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsDuality.integral_beurlingTransform_mul_conj_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsDuality.integral_beurlingTransform_mul_conj_eq

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsDuality.isBound_of_isBound_holderConjugate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsDuality.isBound_of_isBound_holderConjugate

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsDuality.pstar_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsDuality.pstar_of_two_le

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsDuality.pstar_of_lt_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsDuality.pstar_of_lt_two

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsDuality.isBound_pstar_of_ge_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsDuality.isBound_pstar_of_ge_two

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsDuality.isBound_sqrt_two_mul_pstar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsDuality.isBound_sqrt_two_mul_pstar

end MathlibExtTest.BeurlingAhlforsDuality
