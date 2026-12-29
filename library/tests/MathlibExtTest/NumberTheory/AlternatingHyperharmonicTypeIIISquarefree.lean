/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AlternatingHyperharmonicTypeIIISquarefree
import Mathlib.Tactic.NormNum

/-! # Tests for type III alternating hyperharmonic numbers and their power sums over squarefree
numbers -/

open MetaMathlibExt Asymptotics Filter Finset

-- The four asymptotics of the type III numbers, at order parameter two.
example : (fun n : ℕ =>
    signedIteratedPartialSum true (alternatingGeneralizedHarmonic 1) 5 n) ~[atTop]
    fun n : ℕ => (n : ℝ) ^ 2 * Real.log 2 / 8 := by
  simpa [alternatingZeta_one, Nat.factorial] using
    (alternatingHyperharmonic_typeIII_isEquivalent (y := 2) (p := 1)
      (by decide) (by decide)).1

example : (fun n : ℕ =>
    signedIteratedPartialSum true (alternatingGeneralizedHarmonic 1) 4 n) ~[atTop]
    fun n : ℕ => (n : ℝ) * Real.log n / 4 := by
  simpa [Nat.factorial] using
    (alternatingHyperharmonic_typeIII_isEquivalent (y := 2) (p := 1)
      (by decide) (by decide)).2.1

example : (fun n : ℕ =>
    signedIteratedPartialSum true (alternatingGeneralizedHarmonic 2) 4 (2 * n)) ~[atTop]
    fun n : ℕ => (n : ℝ) * ((∑' i : ℕ, 1 / (i : ℝ) ^ 2) - alternatingZeta 2) / 2 := by
  simpa [Nat.factorial] using
    (alternatingHyperharmonic_typeIII_isEquivalent (y := 2) (p := 2)
      (by decide) (by decide)).2.2.1 (by decide)

example : (fun n : ℕ =>
    signedIteratedPartialSum true (alternatingGeneralizedHarmonic 2) 4 (2 * n - 1)) ~[atTop]
    fun n : ℕ => (n : ℝ) * ((∑' i : ℕ, 1 / (i : ℝ) ^ 2) + alternatingZeta 2) / 2 := by
  simpa [Nat.factorial] using
    (alternatingHyperharmonic_typeIII_isEquivalent (y := 2) (p := 2)
      (by decide) (by decide)).2.2.2 (by decide)

-- Both levels of type III summation alternate: `H_2^{(1,2,3)} = H̄_1 - H̄_2 = 1 / 2`, the value
-- `∑_{m ≤ 1} (2m)⁻¹` of the even-index formula.
example : signedIteratedPartialSum true (alternatingGeneralizedHarmonic 1) 2 2 = 1 / 2 := by
  rw [alternatingHyperharmonic_typeIII_two_even 1 1]
  norm_num

-- For `k = 1` the weights are the primes and `ζ̄(1) = log 2`: with all parameters equal to one,
-- `∑_{l ≤ x} p_l H_l^{(1,3,3)} ~ log 2 · x³ log x / 6`.
example : (fun x : ℕ => ∑ l ∈ Icc 1 x,
      (Nat.nth (fun t => Squarefree t ∧ t.primeFactors.card = 1) (l - 1) : ℝ) *
        signedIteratedPartialSum true (alternatingGeneralizedHarmonic 1) 3 l) ~[atTop]
    fun x : ℕ => Real.log 2 * (x : ℝ) ^ 3 * Real.log x / 6 := by
  have h := (sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeIII_isEquivalent
    (α := 1) (m := 1) (k := 1) (p := 1) (y := 1) (q := 2) le_rfl le_rfl le_rfl
    (by norm_num)).1
  refine (h.congr_left (Eventually.of_forall fun x => ?_)).congr_right
    (Eventually.of_forall fun x => ?_)
  · simp
  · norm_num

-- Restricting the same sum to `p_l ≤ x` divides its asymptotic by `(log x) ^ 3`:
-- `∑_{l ≤ x, p_l ≤ x} p_l H_l^{(1,3,3)} ~ log 2 · x³ / (6 (log x)²)`.
example : (fun x : ℕ => ∑ l ∈ (Icc 1 x).filter
      (fun l => Nat.nth (fun t => Squarefree t ∧ t.primeFactors.card = 1) (l - 1) ≤ x),
      (Nat.nth (fun t => Squarefree t ∧ t.primeFactors.card = 1) (l - 1) : ℝ) *
        signedIteratedPartialSum true (alternatingGeneralizedHarmonic 1) 3 l) ~[atTop]
    fun x : ℕ => Real.log 2 * (x : ℝ) ^ 3 / (6 * Real.log x ^ 2) := by
  have h := (sum_squarefreeKPrime_pow_mul_alternatingHyperharmonic_typeIII_isEquivalent
    (α := 1) (m := 1) (k := 1) (p := 1) (y := 1) (q := 2) le_rfl le_rfl le_rfl
    (by norm_num)).2.1
  refine (h.congr_left (Eventually.of_forall fun x => ?_)).congr_right
    (Eventually.of_forall fun x => ?_)
  · simp
  · norm_num

-- At `s = 1`, the first three harmonic numbers are `1`, `3/2`, and `11/6`.
-- The signed order-two values at indices 2 and 3 are `-1/2` and `4/3`;
-- alternating once more gives `3/2` and `17/6` at order three.
example :
    signedIteratedPartialSum true (generalizedHarmonic 1) 2 2 = -1 / 2 ∧
    signedIteratedPartialSum true (generalizedHarmonic 1) 2 3 = 4 / 3 ∧
    signedIteratedPartialSum true (generalizedHarmonic 1) 3 2 = 3 / 2 ∧
    signedIteratedPartialSum true (generalizedHarmonic 1) 3 3 = 17 / 6 := by
  have h₁ : Icc 1 1 = ({1} : Finset ℕ) := by decide
  have h₂ : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have h₃ : Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  norm_num [signedIteratedPartialSum_succ, signedIteratedPartialSum_one, h₁, h₂, h₃,
    generalizedHarmonic_succ 1 0, generalizedHarmonic_succ 1 1, generalizedHarmonic_succ 1 2]

-- At `p = 2`, use the increments `1`, `1/4`, and `1/9` rather than `1/i`.
example :
    signedIteratedPartialSum true (generalizedHarmonic 2) 2 2 = -1 / 4 ∧
    signedIteratedPartialSum true (generalizedHarmonic 2) 2 3 = 10 / 9 ∧
    signedIteratedPartialSum true (generalizedHarmonic 2) 3 2 = 5 / 4 ∧
    signedIteratedPartialSum true (generalizedHarmonic 2) 3 3 = 85 / 36 := by
  have h₁ : Icc 1 1 = ({1} : Finset ℕ) := by decide
  have h₂ : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have h₃ : Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  norm_num [signedIteratedPartialSum_succ, signedIteratedPartialSum_one, h₁, h₂, h₃,
    generalizedHarmonic_succ 2 0, generalizedHarmonic_succ 2 1, generalizedHarmonic_succ 2 2]

-- Client: at `p = 2` and order two, the even subsequence has the negative zeta difference.
example : (fun n : ℕ => signedIteratedPartialSum true (generalizedHarmonic 2) 2 (2 * n)) ~[atTop]
    fun _ : ℕ => -(((∑' i : ℕ, 1 / (i : ℝ) ^ 2) - alternatingZeta 2) / 2) := by
  simpa using (alternatingHyperharmonic_typeI_isEquivalent (y := 1) (p := 2)
    (by decide) (by decide)).2.2.2.1

-- For prime weights and orders one, squaring the ordinary harmonic number makes the
-- restricted sum's denominator exponent -1, leaving a log in the numerator.
example :
    let p := fun l : ℕ => Nat.nth (fun t => Squarefree t ∧ t.primeFactors.card = 1) (l - 1)
    let f := fun l : ℕ => (p l : ℝ) * generalizedHarmonic 2 l * (hyperharmonic 1 l : ℝ) ^ 2 *
      alternatingGeneralizedHarmonic 1 l
    let Z := (∑' i : ℕ, ((i : ℝ) ^ 2)⁻¹) * Real.log 2
    ((fun x : ℕ => ∑ l ∈ Icc 1 x, f l) ~[atTop]
      fun x : ℕ => Z * Real.log x ^ 3 * (x : ℝ) ^ 2 / 2) ∧
    ((fun x : ℕ => ∑ l ∈ (Icc 1 x).filter (fun l => p l ≤ x), f l) ~[atTop]
      fun x : ℕ => Z * (x : ℝ) ^ 2 * Real.log x / 2) := by
  intro p f Z
  have h := sum_squarefreeKPrime_pow_mul_hyperharmonic_products_isEquivalent
    (q₁ := 2) (q₂ := 1) (α := 1) (β := 1) (m := 1) (k := 1) (s := 1) (n := 2)
    (r₁ := 1) (r₂ := 1) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (by decide) le_rfl le_rfl
  norm_num [signedIteratedPartialSum_one, alternatingZeta_one, Nat.factorial] at h
  refine ⟨h.1, h.2.congr_right (Eventually.of_forall fun x => ?_)⟩
  simp only [Z, div_eq_mul_inv, mul_inv, inv_inv]
  ring
