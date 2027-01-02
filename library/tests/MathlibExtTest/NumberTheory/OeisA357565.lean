/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA357565

open MathlibExt.NumberTheory.OeisA357565Wanted

example : weightedMultichooseSum 3 = 2926 := by
  simp only [weightedMultichooseSum, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.multichoose_eq]
  decide +kernel

example : Nat.ModEq (3 ^ 9) (weightedMultichooseSum 9) (weightedMultichooseSum 3) :=
  weighted_multichoose_prime_power_congruence_holds 3 2 (by decide) le_rfl le_rfl

example (p r : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hr : 2 ≤ r) :
    Nat.ModEq (p ^ (3 * r + 3)) (weightedMultichooseSum (p ^ r))
      (weightedMultichooseSum (p ^ (r - 1))) :=
  weighted_multichoose_prime_power_congruence_holds p r hp hp3 hr
