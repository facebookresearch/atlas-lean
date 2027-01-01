/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import MathlibExt.NumberTheory.CentralBinomProductEquationLeTen
public import MathlibExt.NumberTheory.CentralBinomProductEquationOne
public import MathlibExt.NumberTheory.CentralBinomProductEquationSmall
public import MathlibExt.NumberTheory.CentralBinomProductEquationSubOne
public import MathlibExt.NumberTheory.CentralBinomProductEquationSubTwo
public import MathlibExt.NumberTheory.CentralBinomProductInequality
public import
  MathlibExt.NumberTheory.CentralBinomProductEquationCentralBinomAddNeCentralBinomMulChooseSubThree
public import MathlibExt.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfLargeA

import MathlibExt.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfBalanced
import MathlibExt.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfHalfLeOfTwoLe

/-!
# Allen's theorem on central binomial products

`MetaMathlibExt.centralBinom_add_eq_centralBinom_mul_choose_iff` shows that for positive
natural numbers `x` and `b` and any natural number `a`, the product equation holds exactly
when `x = 1` and `a = 1`.
The proof combines the small and large index cases with a direct binomial comparison
when `b > 4a` and `x` is close to `a`.
-/

namespace MetaMathlibExt

private lemma choose_shift_step {b y : ℕ} (hy : 4 * (y + 1) ≤ b) :
    9 * (2 * b + y).choose b ≤ 5 * (2 * b + (y + 1)).choose b := by
  have h := Nat.choose_mul_succ_eq (2 * b + y) b
  rw [show 2 * b + y + 1 - b = b + y + 1 by omega, add_assoc _ y 1] at h
  apply Nat.le_of_mul_le_mul_right (c := b + y + 1) _ (by omega)
  calc
    _ = (2 * b + y).choose b * (9 * (b + y + 1)) := by ac_rfl
    _ ≤ (2 * b + y).choose b * (5 * (2 * b + (y + 1))) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = _ := by rw [← mul_assoc, mul_comm _ 5, mul_assoc, h]; ac_rfl

private lemma choose_shift_linear {b x : ℕ} (hx : 2 ≤ x) (hb : 4 * x ≤ b) :
    (3 * x) * b.centralBinom ≤ 2 * (2 * b + x).choose b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hx
  clear hx
  induction n with
  | zero =>
    have h₀ := choose_shift_step (b := b) (y := 0) (by omega)
    have h₁ := choose_shift_step (b := b) (y := 1) (by omega)
    change 9 * (2 * b).choose b ≤ 5 * (2 * b + 1).choose b at h₀
    rw [← Nat.centralBinom_eq_two_mul_choose] at h₀
    change 9 * _ ≤ 5 * (2 * b + 2).choose b at h₁
    change 6 * b.centralBinom ≤ 2 * (2 * b + 2).choose b
    omega
  | succ n ih =>
    have h := choose_shift_step (b := b) (y := 2 + n) (by omega)
    apply Nat.le_of_mul_le_mul_left (c := 5) _ (by decide)
    calc
      _ = (5 * (3 * (2 + (n + 1)))) * b.centralBinom := by ac_rfl
      _ ≤ (9 * (3 * (2 + n))) * b.centralBinom := Nat.mul_le_mul_right _ (by omega)
      _ = 9 * ((3 * (2 + n)) * b.centralBinom) := by rw [mul_assoc]
      _ ≤ 9 * (2 * (2 * b + (2 + n)).choose b) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = 2 * (9 * (2 * b + (2 + n)).choose b) := by ac_rfl
      _ ≤ 2 * (5 * (2 * b + (2 + (n + 1))).choose b) := Nat.mul_le_mul_left _ h
      _ = _ := by ac_rfl

private lemma centralBinom_add_lt_of_large_b {x a b : ℕ} (hx : 2 ≤ x) (hxa : x < a)
    (hax : 121 * a < 171 * x) (hb : 4 * a < b) :
    (a + b).centralBinom < a.centralBinom * (x + 2 * b).choose b := by
  have hbound (n : ℕ) : (b + n).centralBinom ≤ 4 ^ n * b.centralBinom := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : (b + n + 1).centralBinom ≤ 4 * (b + n).centralBinom := by
        apply Nat.le_of_mul_le_mul_left (c := b + n + 1) _ (by omega)
        rw [Nat.succ_mul_centralBinom_succ, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      calc
        _ ≤ 4 * (b + n).centralBinom := hstep
        _ ≤ 4 * (4 ^ n * b.centralBinom) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ]; ac_rfl
  have hchoose : a * b.centralBinom ≤ (2 * b + x).choose b := by
    have h := choose_shift_linear hx (by omega : 4 * x ≤ b)
    have h' := Nat.mul_le_mul_right b.centralBinom (show 2 * a ≤ 3 * x by omega)
    rw [mul_assoc, mul_assoc] at h'
    rw [mul_assoc] at h
    omega
  calc
    _ ≤ 4 ^ a * b.centralBinom := by simpa [add_comm a b] using hbound a
    _ < (a * a.centralBinom) * b.centralBinom := Nat.mul_lt_mul_of_pos_right
      (Nat.four_pow_lt_mul_centralBinom a (by omega)) (Nat.centralBinom_pos b)
    _ = a.centralBinom * (a * b.centralBinom) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (by simpa [add_comm x (2 * b)] using hchoose)

@[expose] public section

/-- **Allen's theorem on central binomial products.** Let $x$ and $b$ be positive integers and
let $a$ be a nonnegative integer. Then $\binom{2(a+b)}{a+b} = \binom{2a}{a}\binom{x+2b}{b}$ if
and only if $x = 1$ and $a = 1$.

Source: Meaghan Allen, *Solvability of $\binom{2k}{k} = \binom{2a}{a}\binom{x+2b}{b}$*,
INTEGERS 26 (2026), Article A26, Theorem 1 (`integers-2026-A26-thm-1`). -/
public theorem centralBinom_add_eq_centralBinom_mul_choose_iff (x a b : ℕ) (hx : 0 < x)
    (hb : 0 < b) :
    (a + b).centralBinom = a.centralBinom * (x + 2 * b).choose b ↔ x = 1 ∧ a = 1 := by
  by_cases hax : a ≤ x
  · exact (centralBinom_add_le_centralBinom_mul_choose_of_le x a b hx hb hax).2
  have ha : 0 < a := by omega
  by_cases h₁ : x = 1
  · subst x
    simpa using centralBinom_add_eq_centralBinom_mul_choose_one_iff a b ha hb
  have hx₂ : 2 ≤ x := by omega
  suffices hne : (a + b).centralBinom ≠ a.centralBinom * (x + 2 * b).choose b from
    iff_of_false hne (fun h ↦ h₁ h.1)
  by_cases hk : a + b < 150
  · exact centralBinom_add_ne_of_two_le_of_small x a b hx₂ ha hb (by omega) hk
  by_cases hba : b ≤ a
  · exact centralBinom_add_ne_of_half_le_of_two_le x a b hx₂ hb (by omega)
  by_cases hbal : b ≤ 4 * a
  · exact centralBinom_add_ne_of_balanced x a b hx₂ ha hb (by omega) (by omega) (by omega)
  by_cases hlarge : 171 * x ≤ 121 * a
  · exact centralBinom_add_ne_of_large_a x a b hx₂ hb (by omega) hlarge
  exact (centralBinom_add_lt_of_large_b hx₂ (by omega) (by omega) (by omega)).ne

end

end MetaMathlibExt
