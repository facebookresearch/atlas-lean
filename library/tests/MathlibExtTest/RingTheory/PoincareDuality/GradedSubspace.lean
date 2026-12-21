/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PoincareDuality.GradedSubspace

/-! Tests for `MathlibExt.RingTheory.PoincareDuality.GradedSubspace`. -/

@[expose] public section

open MathlibExt.RingTheory.PoincareDuality

#check @SatisfiesHardLefschetz
#check @SatisfiesHodgeRiemann
#check @SatisfiesHodgeRiemann.satisfiesHardLefschetz
#check @satisfiesHodgeRiemann_iff
#check @satisfiesHardLefschetz_iff
#check @satisfiesHodgeRiemann_bot
#check @SatisfiesHardLefschetz.sup
#check @SatisfiesHodgeRiemann.sup
#check @SatisfiesHodgeRiemann.biSup
#check @hodgeRiemannPairing_eq_zero_of_deg_mul_eq_zero
#check @hodgeRiemannPairing_map
#check @satisfiesHodgeRiemann_map_iff
