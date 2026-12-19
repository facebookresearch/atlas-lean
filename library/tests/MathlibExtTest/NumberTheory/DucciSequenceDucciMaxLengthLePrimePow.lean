/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DucciSequenceDucciMaxLengthLePrimePow

open MathlibExt.NumberTheory.DucciWanted

-- A binary prime power with a nontrivial odd component.
example : ducciMaxLength 40 12 ≤ 8 :=
  ducciMaxLength_le_prime_pow 40 12 2 2 3 3 5 (by decide) (by decide) (by decide)
    (by decide) rfl rfl (by decide) (by decide) (by decide)

-- An odd prime with both exponents greater than one.
example : ducciMaxLength 45 18 ≤ 15 :=
  ducciMaxLength_le_prime_pow 45 18 3 2 2 2 5 (by decide) (by decide) (by decide)
    (by decide) rfl rfl (by decide) (by decide) (by decide)

-- At the first power of the prime the bound reduces to the prime part of the length.
example : ducciMaxLength 15 12 ≤ 3 :=
  ducciMaxLength_le_prime_pow 15 12 3 1 1 4 5 (by decide) (by decide) (by decide)
    (by decide) rfl rfl (by decide) (by decide) (by decide)
