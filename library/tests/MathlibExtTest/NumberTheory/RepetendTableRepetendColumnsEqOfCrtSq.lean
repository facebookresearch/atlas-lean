/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepetendTableRepetendColumnsEqOfCrtSq

/-!
# Tests for Class C matched columns

The examples compare distinct columns modulo `49` and `343`, witness two rows of the
table modulo `49`, and exercise both product congruences used by the row pairing.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Theorem 6.
-/

namespace MathlibExtTest.NumberTheory.RepetendTableRepetendColumnsEqOfCrtSq

public section

private theorem order_three : orderOf ((3 : ℕ) : ZMod (7 ^ 2)) = 6 * 7 ^ 1 := by
  rw [orderOf_eq_iff (by decide : 0 < 6 * 7 ^ 1)]
  decide

example :
    let B := (Finset.Ico 1 49).filter fun c =>
      Nat.Coprime c 49 ∧ orderOf (c : ZMod 49) = 42
    (B.val.map fun c => c ^ 17 / 49 % c) = B.val.map fun c => c ^ 5 / 49 % c := by
  exact MetaMathlibExt.repetend_columns_eq_of_crt_sq 7 2 1 3 16 4
    (by decide) (by decide) (by decide) (by decide) order_three
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

example :
    let B := (Finset.Ico 1 49).filter fun c =>
      Nat.Coprime c 49 ∧ orderOf (c : ZMod 49) = 42
    3 ∈ B ∧ 5 ∈ B := by
  have hfive : orderOf ((5 : ℕ) : ZMod 49) = 42 := by
    rw [orderOf_eq_iff (by decide : 0 < 42)]
    decide
  exact ⟨Finset.mem_filter.mpr ⟨by decide, by decide, order_three⟩,
    Finset.mem_filter.mpr ⟨by decide, by decide, hfive⟩⟩

example : 3 ^ 17 / 49 % 3 = 26 ^ 5 / 49 % 26 ∧ 3 * 26 ≡ 3 + 26 [MOD 49] := by
  decide

example : 5 ^ 17 / 49 % 5 = 10 ^ 5 / 49 % 10 ∧ 5 * 10 ≡ 1 [MOD 49] := by
  decide

example :
    let B := (Finset.Ico 1 343).filter fun c =>
      Nat.Coprime c 343 ∧ orderOf (c : ZMod 343) = 42
    (B.val.map fun c => c ^ 17 / 343 % c) = B.val.map fun c => c ^ 5 / 343 % c := by
  have horder : orderOf ((31 : ℕ) : ZMod (7 ^ 3)) = 6 * 7 ^ 1 := by
    rw [orderOf_eq_iff (by decide : 0 < 6 * 7 ^ 1)]
    decide
  exact MetaMathlibExt.repetend_columns_eq_of_crt_sq 7 3 1 31 16 4
    (by decide) (by decide) (by decide) (by decide) horder
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end

end MathlibExtTest.NumberTheory.RepetendTableRepetendColumnsEqOfCrtSq
