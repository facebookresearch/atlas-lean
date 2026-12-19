/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Padics.RootsOfUnity

-- The roots of unity of `ℚ_[5]` are its fourth roots of unity.
example [Fact (Nat.Prime 5)] (x : ℚ_[5]) : IsOfFinOrder x ↔ x ^ 4 = 1 :=
  Padic.isOfFinOrder_iff_pow_sub_one_eq_one (by norm_num) x

-- `ℤ_[7]` has exactly six sixth roots of unity.
example [Fact (Nat.Prime 7)] : Nat.card (rootsOfUnity 6 ℤ_[7]) = 6 :=
  PadicInt.card_rootsOfUnity (p := 7)

-- In `ℚ_[2]`, an element with `x ^ 6 = 1` is `1` or `-1`.
example (x : ℚ_[2]) (hx : x ^ 6 = 1) : x = 1 ∨ x = -1 :=
  (Padic.isOfFinOrder_iff_eq_one_or_eq_neg_one x).1
    (isOfFinOrder_iff_pow_eq_one.2 ⟨6, by norm_num, hx⟩)

-- The element `3` of `ℤ_[5]` has a unique Teichmüller representative.
example [Fact (Nat.Prime 5)] : ∃! ω : ℤ_[5], ω ^ 5 = ω ∧ PadicInt.toZMod ω = 3 :=
  PadicInt.existsUnique_pow_eq_self_and_toZMod_eq 3

-- The splitting sends a pair to the product of its components.
example [Fact (Nat.Prime 3)] (ζ : rootsOfUnity 2 ℤ_[3])
    (v : IsLocalRing.principalUnits ℤ_[3] 1) :
    PadicInt.rootsOfUnityProdPrincipalUnitsMulEquivUnits (ζ, v) = (ζ : ℤ_[3]ˣ) * v :=
  rfl

example (ζ : rootsOfUnity 2 ℤ_[2]) (v : IsLocalRing.principalUnits ℤ_[2] 2) :
    PadicInt.rootsOfUnityTwoProdPrincipalUnitsMulEquivUnits (ζ, v) = (ζ : ℤ_[2]ˣ) * v :=
  rfl
