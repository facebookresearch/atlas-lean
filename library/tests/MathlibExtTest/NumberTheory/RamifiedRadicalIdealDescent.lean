/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RamifiedRadicalIdealDescent

open MetaMathlibExt FractionalIdeal
open scoped NumberField nonZeroDivisors

example {K : Type*} [Field K] [NumberField K] (t : K) (ht : t ^ 2 = 2) :
    ∀ J : FractionalIdeal ℤ⁰ ℚ, extendedHom K (𝓞 K) J ≠ spanSingleton (𝓞 K)⁰ t :=
  (ramified_radical_ideal_fixed_not_extended 2 Nat.prime_two t ht).2.2
