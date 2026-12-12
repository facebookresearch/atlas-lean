/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.NumberTheory.MontgomeryReduction

/-!
# Montgomery reduction tests

`reduction_spec` at the source's worked example, where both cases of the final disjunction occur,
at the edge cases `m = 1` and `R = 1`, and its radix clauses at `R = 16 ^ 2`.
-/

namespace Cslib.Algorithms.Lean.MontgomeryReductionTests

open Cslib.Algorithms.Lean.MontgomeryReduction

/-! ## The source's worked example

HAC Example 14.31: `m = 187` and `R = 190`, so `R⁻¹ mod m = 125`, `m⁻¹ mod R = 63` and
`m' = 127`. For `T = 563`, `U = 61` and `(T + U m) / R = 63 = T R⁻¹ mod m`; for `T = 1125`,
`U = 185` and `(T + U m) / R = 188 = (T R⁻¹ mod m) + m`. -/

-- The inverses of the example, as `ZMod` defines them.
private theorem inv_187 : ((187 : ℕ) : ZMod 190)⁻¹ = 63 :=
  ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)

private theorem inv_190 : ((190 : ℕ) : ZMod 187)⁻¹ = 125 :=
  ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)

private theorem m'_eq : 127 = (-((187 : ℕ) : ZMod 190)⁻¹).val := by
  rw [inv_187]
  decide

-- The example's quantities, computed directly.
example : 563 * 127 % 190 = 61 ∧ (563 + 61 * 187) / 190 = 63 ∧
    1125 * 127 % 190 = 185 ∧ (1125 + 185 * 187) / 190 = 188 := by
  decide

-- Its hypotheses hold, so the clauses apply; at `T = 563` the quotient is `T R⁻¹ mod m`.
example : 190 ∣ 563 + 61 * 187 ∧ (563 + 61 * 187) / 190 < 2 * 187 ∧
    (563 + 61 * 187) / 190 = (((563 : ℕ) : ZMod 187) * ((190 : ℕ) : ZMod 187)⁻¹).val := by
  obtain ⟨-, -, h₁, -, h₂, h₃⟩ := (reduction_spec 187 190 (by decide) (by decide)).1
    (by decide) 127 563 61 m'_eq (by decide) (by decide)
  refine ⟨h₁, h₂, h₃.resolve_right ?_⟩
  rw [inv_190]
  decide

-- At `T = 1125` the quotient is `(T R⁻¹ mod m) + m`: both cases occur.
example : (1125 + 185 * 187) / 190 =
    (((1125 : ℕ) : ZMod 187) * ((190 : ℕ) : ZMod 187)⁻¹).val + 187 := by
  obtain ⟨-, -, -, -, -, h⟩ := (reduction_spec 187 190 (by decide) (by decide)).1
    (by decide) 127 1125 185 m'_eq (by decide) (by decide)
  refine h.resolve_left ?_
  rw [inv_190]
  decide

/-! ## Edge cases

With `m = 1`, every residue modulo `m` is `0`; with `R = 1`, `m' = 0`, `U = 0` and the quotient is
`T` itself. -/

-- In `ZMod 1` every element is `0`.
private theorem val_zmod_one (x : ZMod 1) : x.val = 0 := by
  revert x
  decide

private theorem inv_one_four : ((1 : ℕ) : ZMod 4)⁻¹ = 1 :=
  ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)

private theorem inv_one_five : ((1 : ℕ) : ZMod 5)⁻¹ = 1 :=
  ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)

-- `m = 1`, `R = 4`: `m' = 3`, and at `T = 3`, `U = 1` and the quotient `1` is `(T R⁻¹ mod 1) + 1`.
example : (3 + 1 * 1) / 4 = (((3 : ℕ) : ZMod 1) * ((4 : ℕ) : ZMod 1)⁻¹).val + 1 := by
  obtain ⟨-, -, -, -, -, h⟩ := (reduction_spec 1 4 (by decide) (by decide)).1
    (by decide) 3 3 1 (by rw [inv_one_four]; decide) (by decide) (by decide)
  exact h.resolve_left (by rw [val_zmod_one]; decide)

-- `m = 5`, `R = 1`: `m' = 0`, and at `T = 4`, `U = 0` and the quotient `4` is `T R⁻¹ mod 5`.
example : (4 + 0 * 5) / 1 = (((4 : ℕ) : ZMod 5) * ((1 : ℕ) : ZMod 5)⁻¹).val := by
  obtain ⟨-, -, -, -, -, h⟩ := (reduction_spec 5 1 (by decide) (by decide)).1
    (by decide) 0 4 0 (val_zmod_one _).symm (by decide) (by decide)
  exact h.resolve_right (by rw [inv_one_five]; decide)

/-! ## A power of the radix

With `b = 16` and `n = 2`, `R = 256`: an odd modulus is coprime to `R` and an even one is not, and
reduction modulo `R` and division by `R` keep and drop the two least significant hexadecimal
digits of `x = 4660 = 0x1234`. -/

example : Nat.Coprime 187 256 ∧ ¬ Nat.Coprime 186 256 := by
  have h₁ := ((reduction_spec 187 256 (by decide) (by decide)).2 16 2 (by decide) (by decide)).2.1
    4 (by decide) (by decide)
  have h₂ := ((reduction_spec 186 256 (by decide) (by decide)).2 16 2 (by decide) (by decide)).2.1
    4 (by decide) (by decide)
  exact ⟨h₁.2 (by decide), fun h => absurd (h₂.1 h) (by decide)⟩

example : 4660 % 256 = Nat.ofDigits 16 [4, 3] ∧ 4660 / 256 = Nat.ofDigits 16 [2, 1] := by
  have h := ((reduction_spec 187 256 (by decide) (by decide)).2 16 2 (by decide) (by decide)).2.2
    (by decide) 4660
  have hd : Nat.digits 16 4660 = [4, 3, 2, 1] := by norm_num
  simpa [hd] using h

end Cslib.Algorithms.Lean.MontgomeryReductionTests
