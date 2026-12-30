/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicFreeProductOrders

/-!
# Exponents greater than one, infinite cyclic factors, and a trivial factor

If one exponent is `1`, the product of the generators can have finite order.
-/

example {m n : ℕ} (hm : 1 < m) (hn : 1 < n) :
    let G := PresentedGroup ({.of false ^ m, .of true ^ n} : Set (FreeGroup Bool))
    orderOf (.of false : G) = m ∧ orderOf (.of true : G) = n ∧
      ∀ k : ℕ, 0 < k → (.of false * .of true : G) ^ k ≠ 1 := by
  obtain ⟨h1, h2, h3⟩ := PresentedGroup.orderOf_of_pow_eq_one hm.ne' hn.ne'
  exact ⟨h1, h2, fun k hk h => h3 (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, h⟩)⟩

example :
    let G := PresentedGroup ({.of false ^ 0, .of true ^ 0} : Set (FreeGroup Bool))
    ¬IsOfFinOrder (.of false : G) ∧ ¬IsOfFinOrder (.of false * .of true : G) := by
  obtain ⟨h1, -, h3⟩ := PresentedGroup.orderOf_of_pow_eq_one (m := 0) (n := 0)
    (by decide) (by decide)
  exact ⟨orderOf_eq_zero_iff.mp h1, h3⟩

example :
    let G := PresentedGroup ({.of false ^ 1, .of true ^ 2} : Set (FreeGroup Bool))
    IsOfFinOrder (.of false * .of true : G) := by
  intro G
  have h1 : (.of false : G) = 1 :=
    (map_pow (PresentedGroup.mk _) (.of false) 1).symm.trans (PresentedGroup.one_of_mem (by simp))
  have h2 : (.of true : G) ^ 2 = 1 :=
    (map_pow (PresentedGroup.mk _) (.of true) 2).symm.trans (PresentedGroup.one_of_mem (by simp))
  rw [h1, one_mul]
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, h2⟩
