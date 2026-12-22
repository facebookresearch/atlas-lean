/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.BeurlingAhlforsBounds
import MathlibExt.Analysis.BeurlingAhlforsL2

/-! Tests for `MathlibExt.Analysis.BeurlingAhlforsBounds`. -/

set_option autoImplicit false

namespace MathlibExtTest.BeurlingAhlforsBounds

open MathlibExt.Analysis.BeurlingAhlfors MathlibExt.Analysis.BeurlingAhlforsWanted

/-- The upper bound at `p = 4/3` (conjugate exponent `4`): `‖B‖_{4/3} ≤ 1.575 · 3`. -/
example : beurlingNorm (4 / 3) ≤ (1575 / 1000 : ℝ) * (pstar (4 / 3) - 1) :=
  beurlingNorm_le_of_isBound
    (mul_nonneg (by norm_num) (by linarith [two_le_pstar (p := 4 / 3) (by norm_num)]))
    (banuelosJanakiramanUpperBound_wanted _ (by norm_num))

/-- Lehto and Bañuelos–Janakiraman together: `p* - 1 ≤ ‖B‖_p ≤ 1.575 (p* - 1)` at `p = 3`. -/
example : pstar 3 - 1 ≤ beurlingNorm 3 ∧
    beurlingNorm 3 ≤ (1575 / 1000 : ℝ) * (pstar 3 - 1) :=
  ⟨lehtoLowerBound_wanted 3 (by norm_num),
    beurlingNorm_le_of_isBound
      (mul_nonneg (by norm_num) (by linarith [two_le_pstar (p := 3) (by norm_num)]))
      (banuelosJanakiramanUpperBound_wanted 3 (by norm_num))⟩

/-- The `L²` norm. -/
example : beurlingNorm 2 = 1 := l2Norm_wanted

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsWanted.lehtoLowerBound_wanted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsWanted.lehtoLowerBound_wanted

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsWanted.banuelosJanakiramanUpperBound_wanted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsWanted.banuelosJanakiramanUpperBound_wanted

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsWanted.l2Norm_wanted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsWanted.l2Norm_wanted

end MathlibExtTest.BeurlingAhlforsBounds
