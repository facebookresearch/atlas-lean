/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

namespace WantedExt.RingTheory.ReductionWanted

/-- The predicate `P` expressing that `J` is a reduction of `I` in a commutative ring
with identity is specified, for all ideals `J` and `I`, by
`P J I ↔ J ≤ I ∧ ∃ n : ℕ, J * I ^ n = I ^ (n + 1)`.
The exponent may be zero, and `I ^ 0 = ⊤` is the whole ring.

Source: I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*,
London Mathematical Society Lecture Note Series 336, Definition 1.2.1, p. 5,
[author-hosted PDF, July 5, 2024](https://www.math.purdue.edu/~iswanso/book/SwansonHuneke.pdf). -/
public def_wanted isReduction (R : Type*) [CommRing R] :
    {P : Ideal R → Ideal R → Prop //
      ∀ J I, P J I ↔ J ≤ I ∧ ∃ n : ℕ, J * I ^ n = I ^ (n + 1)}

end WantedExt.RingTheory.ReductionWanted
