/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.SetTheory.InfinitaryCombinatorics.PartitionRelation

@[expose] public section

open Cardinal

namespace MathlibExt.SetTheory.InfinitaryCombinatoricsWanted

universe u

/-- **No homogeneous set of successor cardinality.** For every infinite cardinal `κ`, there is
a two-colouring of the two-element subsets of `2 ^ κ` with no homogeneous set of cardinality
`Order.succ κ`: `2 ^ κ ↛ (κ⁺, κ⁺)²`. Consequently `κ⁺ ↛ (κ⁺, κ⁺)²`; taking `κ = ℵ₀` gives
`ℵ₁ ↛ (ℵ₁)²₂`, so Ramsey's theorem for pairs fails at `ℵ₁`.
Infinitude and Cantor's theorem ensure that the parameters of both negative partition relations
are admissible.

Source: J. D. Monk, *Notes on Set Theory*, University of Colorado Boulder, July 22, 2024,
Chapter 24, Theorem 24.5 (using Theorem 21.5) and Corollary 24.6,
http://euclid.colorado.edu/~monkd/full.pdf. -/
theorem_wanted not_partitionRelation_two_power_of_aleph0_le
    (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    (¬ MetaMathlibExt.PartitionRelation ((2 : Cardinal.{u}) ^ κ) 2 2
      (fun _ ↦ Order.succ κ)) ∧
    (¬ MetaMathlibExt.PartitionRelation (Order.succ κ) 2 2 (fun _ ↦ Order.succ κ))

end MathlibExt.SetTheory.InfinitaryCombinatoricsWanted
