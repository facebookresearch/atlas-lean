/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IdempotentsModuloCardinality

-- 60 has a repeated prime but only three distinct primes.
example : Nat.card {x : ZMod 60 // x ^ 2 = x} = 8 :=
  (ZMod.card_idempotent_residues 60 (by decide)).trans (by decide +kernel)

example : Nat.card {x : ZMod 1 // x ^ 2 = x} = 1 :=
  (ZMod.card_idempotent_residues 1 (by decide)).trans (by decide +kernel)
