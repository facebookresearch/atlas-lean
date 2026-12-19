/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SqrtFiveOrderRelprimeNonbezoutPair

open MetaMathlibExt

example : IsRelPrime (2 : Zsqrtd 5) ⟨1,1⟩ ∧ ¬IsCoprime (2 : Zsqrtd 5) ⟨1,1⟩ :=
  ⟨sqrt_five_order_relprime_nonbezout_pair.1,sqrt_five_order_relprime_nonbezout_pair.2.1⟩

/-- In `ℤ[√5]`, `2 ∣ (1 + √5)(1 - √5)` but `2 ∤ 1 - √5`. -/
example : (2 : Zsqrtd 5) ∣ ⟨1, 1⟩ * ⟨1, -1⟩ ∧ ¬(2 : Zsqrtd 5) ∣ ⟨1, -1⟩ :=
  ⟨sqrt_five_order_relprime_nonbezout_pair.2.2.1,
    sqrt_five_order_relprime_nonbezout_pair.2.2.2.1⟩

/-- In `ℤ[√5]`, `2 ∣ 4` and `1 + √5 ∣ 4` but `2(1 + √5) ∤ 4`. -/
example : (2 : Zsqrtd 5) ∣ 4 ∧ (⟨1, 1⟩ : Zsqrtd 5) ∣ 4 ∧ ¬(2 * ⟨1, 1⟩ : Zsqrtd 5) ∣ 4 :=
  sqrt_five_order_relprime_nonbezout_pair.2.2.2.2
