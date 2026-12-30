/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.FieldTheory.Finite.OrderDvdCardPowSubOne

/-!
# Examples for the order of a nonzero element dividing `q^m - 1`

Exercises `FiniteField.orderOf_dvd_card_pow_sub_one` for a general finite field and on `ZMod 5`, and
`FiniteField.orderOf_dvd_card_pow_natDegree_sub_one` under the page's hypotheses.
-/

/-- In every finite field `F`, a nonzero element `a` has order dividing `#F ^ 3 - 1`. -/
example {F : Type*} [Field F] [Fintype F] {a : F} (ha : a ≠ 0) :
    orderOf a ∣ Fintype.card F ^ 3 - 1 :=
  FiniteField.orderOf_dvd_card_pow_sub_one ha 3

/-- In `ZMod 5`, the order of `2` divides `5 ^ 2 - 1 = 24`. -/
example : orderOf (2 : ZMod 5) ∣ Fintype.card (ZMod 5) ^ 2 - 1 := by
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact FiniteField.orderOf_dvd_card_pow_sub_one h2 2

/-- Under the page's hypotheses (`a ≠ 0`, `a ≠ 1`, `F` monic and irreducible), the order of `a`
divides `#F_q ^ deg F - 1`. -/
example {Fq : Type*} [Field Fq] [Fintype Fq] {a : Fq} (ha₀ : a ≠ 0) (ha₁ : a ≠ 1)
    {F : Polynomial Fq} (hF : F.Monic) (hirr : Irreducible F) :
    orderOf a ∣ Fintype.card Fq ^ F.natDegree - 1 :=
  FiniteField.orderOf_dvd_card_pow_natDegree_sub_one ha₀ ha₁ hF hirr
