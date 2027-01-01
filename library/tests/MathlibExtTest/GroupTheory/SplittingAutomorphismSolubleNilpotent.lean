/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SplittingAutomorphismSolubleNilpotent
import Mathlib.Data.ZMod.Basic

/-!
# Tests for splitting automorphisms

Inversion in a commutative group is splitting with respect to `2`. In the cyclic group of order `4`
it has order `2` and fixes an element other than `1`, so the main theorem covers splitting
automorphisms that are not regular. The identity is splitting with respect to `p` exactly when every
`p`-th power is trivial.
-/

namespace MathlibExtTest.GroupTheory.SplittingAutomorphismSolubleNilpotent

open MathlibExt.GroupTheory.SplittingAutomorphismSolubleNilpotentKourovka1Problem10Wanted

private theorem inv_isSplitting (G : Type) [CommGroup G] :
    IsSplitting (MulEquiv.inv G : MulAut G) 2 := fun g => by
  simp [List.range_succ]

private abbrev C4 := Multiplicative (ZMod 4)

-- Inversion satisfies the hypotheses of the main theorem, but it is not regular.
example : orderOf (MulEquiv.inv C4 : MulAut C4) = 2 :=
  orderOf_eq_prime (MulEquiv.ext fun g => inv_inv g)
    fun h => absurd (DFunLike.congr_fun h (.ofAdd 1)) (by decide)

example : ∃ g : C4, MulEquiv.inv C4 g = g ∧ g ≠ 1 := ⟨.ofAdd 2, by decide, by decide⟩

example (G : Type) [Group G] (p : ℕ) : IsSplitting (1 : MulAut G) p ↔ ∀ g : G, g ^ p = 1 := by
  simp [IsSplitting]

-- The length of the product matters: the identity of a group of order `4` is not splitting for `2`.
example : ¬ IsSplitting (1 : MulAut C4) 2 := fun h => absurd (h (.ofAdd 1)) (by decide)

-- The main theorem for automorphisms of order `3`, with the product written out.
example (G : Type) [Group G] [hG : Group.IsSolvable G] (φ : MulAut G) (h3 : orderOf φ = 3)
    (h : ∀ g, g * φ g * φ (φ g) = 1) : Group.IsNilpotent G :=
  splittingAutSolubleNilpotent_holds G 3 φ Nat.prime_three h3
    (fun g => by simpa [List.range_succ, pow_two, mul_assoc] using h g) hG

end MathlibExtTest.GroupTheory.SplittingAutomorphismSolubleNilpotent
