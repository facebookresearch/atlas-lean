/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TotientExactSqrtThreshold

example : ¬ Real.sqrt 6 ≤ Nat.totient 6 := fun h ↦ (Nat.sqrt_le_totient_iff 6).mp h |>.2 rfl

example : Nat.totient 12 ≤ 5 := (Nat.totient_le_five_iff (by decide : 0 < 12)).mpr (by decide)
