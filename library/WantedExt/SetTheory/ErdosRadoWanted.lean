/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.SetTheory.InfinitaryCombinatorics.PartitionRelation
public import Mathlib.Logic.Function.Iterate

@[expose] public section

open Cardinal Order

namespace MathlibExt.SetTheory.InfinitaryCombinatoricsWanted

universe u

/-- **Erdős–Rado theorem.** For every infinite cardinal `κ` and positive natural number `n`,
let `E₀(κ) = κ` and `Eₘ₊₁(κ) = 2 ^ Eₘ(κ)`. Then `Eₙ₋₁(κ)⁺ → (κ⁺)ⁿ_κ`: every
`κ`-colouring of the `n`-element subsets of a set of cardinality `Eₙ₋₁(κ)⁺` has a
homogeneous subset of cardinality `κ⁺`.

Source: J. D. Monk, *Notes on Set Theory*, July 22, 2024, Chapter 24, Theorem 24.7
and Corollary 24.8, http://euclid.colorado.edu/~monkd/full.pdf. -/
theorem_wanted partitionRelation_erdosRado {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {n : ℕ} (hn : 0 < n) :
    MetaMathlibExt.PartitionRelation
      (succ ((fun μ : Cardinal.{u} ↦ (2 : Cardinal.{u}) ^ μ)^[n - 1] κ))
      (n : Cardinal.{u}) κ (fun _ ↦ succ κ)

end MathlibExt.SetTheory.InfinitaryCombinatoricsWanted
