/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MannShanksPrimality

example : ¬ ∀ m : ℕ, 2 * m ≤ 15 → m ∣ m.choose (15 - 2 * m) :=
  (Nat.prime_iff_dvd_choose_sub_two_mul (by decide : 3 ≤ 15)).not.mp (by decide)
