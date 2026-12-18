/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SolovayStrassenBound

open MathlibExt.NumberTheory

-- Carmichael numbers defeat the universal Fermat check, but still obey the Euler–Jacobi bound.
example : 2 * Nat.card (eulerJacobiSubgroup 561) ≤ Nat.totient 561 :=
  (solovay_strassen_bound (by decide : 1 < 561) (by decide)).2 (by decide +kernel)

#print axioms mem_eulerJacobiSubgroup
#print axioms solovay_strassen_bound
