/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.SetTheory.Cardinal.Regular
public import MathlibExt.SetTheory.InfinitaryCombinatorics.DeltaSystem

/-!
# The Δ-system lemma for infinite families of finite sets

The intersections of distinct members of a Δ-system are all equal to the same root.
Here the sets in the family are finite; their cardinalities need not be uniformly bounded.

## References

* J. D. Monk, *Notes on Set Theory* (July 22, 2024), Theorem 21.29 and Proposition 21.30.
-/

@[expose] public section

open Cardinal

namespace MathlibExt.SetTheory.DeltaSystemWanted

universe u

/-- At an uncountable regular cardinal `κ`, every family of at least `κ` finite sets
contains a Δ-system of size exactly `κ`. In particular, taking `κ = ℵ₁` gives an
uncountable Δ-system inside any uncountable family of finite sets. -/
theorem_wanted exists_deltaSystem_of_isRegular {α : Type u} {κ : Cardinal.{u}}
    (hunc : ℵ₀ < κ) (hreg : κ.IsRegular) (A : Set (Set α))
    (hfin : ∀ s ∈ A, s.Finite) (hsize : κ ≤ #A) :
    ∃ B ⊆ A, #B = κ ∧ ∃ r : Set α, MetaMathlibExt.IsDeltaSystem B r

/-- At an uncountable singular cardinal `κ`, there is a family of `κ` two-element subsets
of `κ` with no Δ-system of size `κ`, even if the root is allowed to be empty. -/
theorem_wanted exists_family_of_pairs_without_deltaSystem {κ : Cardinal.{u}}
    (hunc : ℵ₀ < κ) (hsing : κ.IsSingular) :
    ∃ A : Set (Set κ.ord.ToType), #A = κ ∧ (∀ s ∈ A, #s = 2) ∧
      ∀ B ⊆ A, #B = κ → ∀ r : Set κ.ord.ToType, ¬ MetaMathlibExt.IsDeltaSystem B r

end MathlibExt.SetTheory.DeltaSystemWanted
