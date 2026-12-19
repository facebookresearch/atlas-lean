/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BabbagePrimality

example : ¬ ∀ m < 9, (9 + m).choose 9 ≡ 1 [MOD 9] :=
  (Nat.prime_iff_choose_add_modEq_one (by decide : 2 ≤ 9)).not.mp (by decide)
