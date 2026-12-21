/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PepinEquivalence

example : (3 : ZMod (Nat.fermatNumber 1)) ^ ((Nat.fermatNumber 1 - 1) / 2) = -1 :=
  (Nat.fermatNumber_prime_iff_pepin (by decide : 0 < 1)).mp (by decide)
