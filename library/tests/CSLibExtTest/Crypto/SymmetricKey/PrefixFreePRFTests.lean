/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.PrefixFreePRF

/-! # Tests for extendable prefix-free pseudorandom functions -/

open Cslib.Crypto.PRF

example (ℓ : ℕ → ℕ)
    (Efficient : ((n : ℕ) → Unit → OracleComp (BoundedInput Bool (ℓ n)) Bool Bool) → Prop)
    (F : (n : ℕ) → Unit → BoundedInput Bool (ℓ n) → Bool) :
    (extendablePrefixFreePRF ℓ Efficient).1 F ↔
      PrefixFreePRFSecure F Efficient ∧ ∀ n, Extendable (F n) :=
  Iff.rfl
