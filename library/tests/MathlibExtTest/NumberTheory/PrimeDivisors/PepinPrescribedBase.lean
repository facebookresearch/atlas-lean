/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeDivisors.PepinPrescribedBase

-- A fixed nonprime base (12=3·2²) is allowed at F₁=5.
example : (Nat.fermatNumber 1).Prime ↔
    ((12 : ℤ) : ZMod (Nat.fermatNumber 1)) ^ ((Nat.fermatNumber 1 - 1) / 2) = -1 := by
  exact Nat.fermatNumber_prime_iff_pepin_base 1 12 (by decide +kernel)
