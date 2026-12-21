/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeRadixStrongTest

open Polynomial

-- With N = 19, K = 2, p = 3 and e = 2, a = 2 cannot pass at the initial step.
example : ∃ j < 2, (cyclotomic 3 (ZMod 19)).eval ((2 : ZMod 19) ^ (2 * 3 ^ j)) = 0 :=
  (Nat.prime_radix_strong_test (K := 2) (e := 2) (by decide : Nat.Prime 19) Nat.prime_three
    rfl (by decide : (2 : ZMod 19) ≠ 0)).resolve_left (by decide)
