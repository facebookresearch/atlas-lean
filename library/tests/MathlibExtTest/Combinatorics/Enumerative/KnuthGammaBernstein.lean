/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.Nat.Choose.Cast
import MathlibExt.Combinatorics.Enumerative.KnuthGammaBernstein
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Exact regressions for Adegoke's Bernstein and alternating identities -/

open Finset MetaMathlibExt
open Complex (Gamma I)

private lemma gammaBinom_at_zero (u : ℂ) (hu : -1 < u.re) : gammaBinom u 0 = 1 := by
  have h : Gamma (u + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [← inv_inv (gammaBinom u 0), inv_gammaBinom, inv_div]
  simp [Complex.Gamma_one, h]

-- Direct small-argument Gamma calculation, independent of the proof's moment recurrences.
private lemma leftWeights_at_one :
    (1 / (2 : ℂ)) * gammaBinom 3 (3 / 2) * (gammaBinom 2 (1 / 2))⁻¹ = 1 ∧
    (1 / (4 : ℂ)) * gammaBinom 5 (5 / 2) * (gammaBinom 3 (1 / 2))⁻¹ = 4 / 3 := by
  have h₃ : Gamma (3 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num [Complex.div_ofNat_re])
  have h₅ : Gamma (5 / 2) = (3 / 2) * Gamma (3 / 2) := by
    rw [show (5 / 2 : ℂ) = 3 / 2 + 1 by ring, Complex.Gamma_add_one _ (by norm_num)]
  have h₇ : Gamma (7 / 2) = (5 / 2) * Gamma (5 / 2) := by
    rw [show (7 / 2 : ℂ) = 5 / 2 + 1 by ring, Complex.Gamma_add_one _ (by norm_num)]
  have h₄ : Gamma 4 = 6 := by norm_num [Nat.factorial]
  have h₆ : Gamma 6 = 120 := by norm_num [Nat.factorial]
  have h₂ : Gamma 3 = 2 := by simp
  rw [← inv_inv (gammaBinom 3 (3 / 2)), ← inv_inv (gammaBinom 5 (5 / 2))]
  simp only [inv_gammaBinom, inv_div]
  constructor
  all_goals
    norm_num [h₄, h₆, h₂, h₇, h₅, inv_div]
    field_simp [h₃]
    ring

private lemma gammaBinom_at_one (u : ℂ) (hu : 0 < u.re) : gammaBinom u 1 = u := by
  have h := Complex.Gamma_ne_zero_of_re_pos hu
  rw [← inv_inv (gammaBinom u 1), inv_gammaBinom, inv_div, sub_add_cancel,
    show (1 : ℂ) + 1 = (1 : ℕ) + 1 by norm_num,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_add_one u (fun hz ↦ by simp [hz] at hu)]
  simp [h]

-- Degree two includes the last even coefficient. A nonreal x distinguishes the powers.
example :
    (∑ k ∈ range (2 + 1),
      ((2 : ℕ).choose k : ℂ) / 2 ^ k * gammaBinom (2 * k + 1) ((2 * k + 1) / 2) *
        (gammaBinom (k + 1) (1 / 2))⁻¹ * (1 - I) ^ k * I ^ (2 - k)) = 1 - 2 * I / 3 := by
  have h := knuth_poly_gammaBinom_mul_pow 2 1 (by norm_num) I
  rw [Complex.ofReal_one] at h
  rw [h]
  norm_num [Finset.sum_range_succ, gammaBinom_at_zero (1 / 2) (by norm_num [Complex.div_ofNat_re]),
    gammaBinom_at_one (3 / 2) (by norm_num [Complex.div_ofNat_re])]
  linear_combination (1 / 3 : ℂ) * Complex.I_sq

-- Check the same degree-two left side without using the main theorem or its helpers.
example : I ^ 2 + 2 * (1 - I) * I *
      (1 / (2 : ℂ) * gammaBinom 3 (3 / 2) * (gammaBinom 2 (1 / 2))⁻¹) +
      (1 - I) ^ 2 * (1 / (4 : ℂ) * gammaBinom 5 (5 / 2) * (gammaBinom 3 (1 / 2))⁻¹) =
    1 - 2 * I / 3 := by
  rw [leftWeights_at_one.1, leftWeights_at_one.2]
  linear_combination (1 / 3 : ℂ) * Complex.I_sq

-- Odd degree at x = 0: only the top Bernstein term remains, with two even terms on the right.
example :
    (1 / (8 : ℂ)) * gammaBinom 7 (7 / 2) * (gammaBinom 4 (1 / 2))⁻¹ = 2 := by
  have h := knuth_poly_gammaBinom_mul_pow 3 1 (by norm_num) 0
  norm_num [Finset.sum_range_succ, gammaBinom_at_zero (1 / 2) (by norm_num [Complex.div_ofNat_re]),
    gammaBinom_at_one (3 / 2) (by norm_num [Complex.div_ofNat_re])] at h
  exact h

-- Degree zero also works in the negative portion of the parameter domain.
example (x : ℂ) :
    gammaBinom (-(1 / 2)) (-(1 / 4)) * (gammaBinom (-(1 / 2)) (-(1 / 4)))⁻¹ = 1 := by
  have h := knuth_poly_gammaBinom_mul_pow 0 (-1 / 2) (by norm_num) x
  norm_num [Finset.sum_range_succ, gammaBinom_at_zero (-(1 / 4)) (by norm_num [Complex.div_ofNat_re])]
    at h
  exact h

-- At v = 0 the weights are ordinary binomial coefficients.
private noncomputable def alternatingLhs (n : ℕ) (x : ℂ) : ℂ :=
  ∑ k ∈ range (n + 1),
    (-1) ^ (n - k) * (n.choose k : ℂ) / 2 ^ k * gammaBinom (2 * k) ((2 * k) / 2) *
      (gammaBinom k 0)⁻¹ * (1 - x) ^ (n - k)

-- Compute the degree-two alternating sum independently at x = 0. The last even term survives.
example : alternatingLhs 2 0 = 1 / 2 := by
  norm_num [alternatingLhs, Finset.sum_range_succ, gammaBinom, Nat.factorial]

example : alternatingLhs 2 0 = 1 / 2 := by
  have h := knuth_poly_gammaBinom_one_sub_pow 2 0 (by norm_num) 0
  simp only [Complex.ofReal_zero, add_zero, zero_div] at h
  rw [alternatingLhs, h]
  norm_num [Finset.sum_range_succ, gammaBinom, Nat.factorial]

-- At x = -1 the odd-degree result is x^3 + 3x/2; the alternating sum is -8 + 12 - 9 + 5/2.
example : alternatingLhs 3 (-1) = -(5 / 2) := by
  norm_num [alternatingLhs, Finset.sum_range_succ, gammaBinom, Nat.factorial]

example : alternatingLhs 3 (-1) = -(5 / 2) := by
  have h := knuth_poly_gammaBinom_one_sub_pow 3 0 (by norm_num) (-1)
  simp only [Complex.ofReal_zero, add_zero, zero_div] at h
  rw [alternatingLhs, h]
  norm_num [Finset.sum_range_succ, gammaBinom, Nat.factorial]

-- Dropping the sign would give 8 + 12 + 9 + 5/2, not the odd-degree value.
example :
    (∑ k ∈ range (3 + 1),
      ((3 : ℕ).choose k : ℂ) / 2 ^ k * gammaBinom (2 * k) ((2 * k) / 2) *
        (gammaBinom k 0)⁻¹ * (1 - (-1 : ℂ)) ^ (3 - k)) ≠ -(5 / 2) := by
  norm_num [Finset.sum_range_succ, gammaBinom, Nat.factorial]

section WeightedAlternating

-- At n = 2 and v = 0 the signed terms are 4, -4 and 3/2.
example :
    (∑ k ∈ range (2 + 1), (-1 : ℂ) ^ k * ((2 : ℕ).choose k : ℂ) * 2 ^ 2 / 2 ^ (2 * k) *
        gammaBinom (2 * k + (0 : ℝ)) ((2 * k + (0 : ℝ)) / 2) *
        (gammaBinom (k + (0 : ℝ)) ((0 : ℝ) / 2))⁻¹) = 3 / 2 := by
  have h₀ : gammaBinom 0 0 = 1 := by simpa using gammaBinom_natCast 0 0
  have h₁ : gammaBinom 1 0 = 1 := by simpa using gammaBinom_natCast 1 0
  have h₂ : gammaBinom 2 0 = 1 := by simpa using gammaBinom_natCast 2 0
  have h₂₁ : gammaBinom 2 1 = 2 := by simpa using gammaBinom_natCast 2 1
  have h₄₂ : gammaBinom 4 2 = 6 := by
    have h := gammaBinom_natCast 4 2
    rw [Nat.cast_choose ℂ (by decide : (2 : ℕ) ≤ 4)] at h
    norm_num [Nat.factorial] at h
    exact h
  norm_num [sum_range_succ, Nat.choose, h₀, h₁, h₂, h₂₁, h₄₂]

-- On the even side the terms are 1 and 1/2.
example :
    (∑ k ∈ range (2 / 2 + 1), ((2 : ℕ).choose (2 * k) : ℂ) / 2 ^ (2 * k) *
      ((2 * k).choose k : ℂ) * (gammaBinom ((2 * k + (0 : ℝ)) / 2) k)⁻¹) = 3 / 2 := by
  have h₀ : gammaBinom 0 0 = 1 := by simpa using gammaBinom_natCast 0 0
  have h₁ : gammaBinom 1 1 = 1 := by simpa using gammaBinom_natCast 1 1
  norm_num [sum_range_succ, Nat.choose, h₀, h₁]

-- The two sums have just their constant terms at n = 0.
example : gammaBinom 0 0 * (gammaBinom 0 0)⁻¹ = 1 ∧ (gammaBinom 0 0)⁻¹ = 1 := by
  have h₀ : gammaBinom 0 0 = 1 := by simpa using gammaBinom_natCast 0 0
  simp [h₀]

example := sum_neg_one_pow_choose_two_pow_gammaBinom 2 0 (by norm_num)

end WeightedAlternating

private noncomputable def evenSumLhs (n : ℕ) (v : ℝ) : ℂ :=
  ∑ k ∈ range (n / 2 + 1),
    (n.choose (2 * k) : ℂ) / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) *
      (gammaBinom ((2 * k + v) / 2) k)⁻¹

private noncomputable def evenSumRhs (n : ℕ) (v : ℝ) : ℂ :=
  1 / 2 ^ n * gammaBinom (2 * n + v) ((2 * n + v) / 2) * (gammaBinom (n + v) (v / 2))⁻¹

-- At degree two and v = 0 the two even summands are 1 and 1/2; the right side is 6/4.
example : evenSumLhs 2 0 = 3 / 2 ∧ evenSumRhs 2 0 = 3 / 2 := by
  have h : gammaBinom 4 2 = 6 := by
    rw [← inv_inv (gammaBinom 4 2), inv_gammaBinom, inv_div]
    norm_num [Nat.factorial]
  constructor
  · norm_num [evenSumLhs, Finset.sum_range_succ, inv_gammaBinom, Nat.factorial]
  · norm_num [evenSumRhs, inv_gammaBinom, Nat.factorial, h]

example : evenSumLhs 2 0 = evenSumRhs 2 0 :=
  sum_choose_two_mul_inv_gammaBinom 2 0 (by norm_num)

private noncomputable def alternatingAtZero (g : ℕ → ℂ) (r : ℕ) : ℂ :=
  ∑ k ∈ Icc 0 r, g k * (-1) ^ k / 2 ^ k * gammaBinom (2 * k) (2 * k / 2) *
    (gammaBinom k 0)⁻¹

private noncomputable def evenAtZero (s n : ℕ) : ℂ :=
  ∑ k ∈ Icc ((s + 1) / 2) (n / 2),
    (1 : ℂ) / 2 ^ (2 * k) * ((2 * k).choose k : ℂ) * (gammaBinom (2 * k / 2) 0)⁻¹

-- In degree one, 1+t has weights 1 and −1 on the alternating side and no even exponent.
example : alternatingAtZero (fun _ ↦ 1) 1 = 0 ∧ evenAtZero 1 1 = 0 := by
  have hl : Icc 0 1 = ({0, 1} : Finset ℕ) := by decide
  have hr : Icc ((1 + 1) / 2) (1 / 2) = (∅ : Finset ℕ) := by decide
  have h₀ := gammaBinom_at_zero 0 (by norm_num)
  have h₁ := gammaBinom_at_zero 1 (by norm_num)
  have h₂ := gammaBinom_at_one 2 (by norm_num)
  constructor
  · rw [alternatingAtZero, hl, sum_insert (by decide), sum_singleton]
    norm_num [h₀, h₁, h₂]
  · simp only [evenAtZero, hr, sum_empty]

-- In degree two, (1+t)^2 gives weights 1, −2, and 3/2, while only exponent 2 survives.
example : alternatingAtZero (fun k ↦ ((2 : ℕ).choose k : ℂ)) 2 = 1 / 2 ∧
    evenAtZero 2 2 = 1 / 2 := by
  have hl : Icc 0 2 = ({0, 1, 2} : Finset ℕ) := by decide
  have hr : Icc ((2 + 1) / 2) (2 / 2) = ({1} : Finset ℕ) := by decide
  have h₀ := gammaBinom_at_zero 0 (by norm_num)
  have h₁ := gammaBinom_at_zero 1 (by norm_num)
  have h₂ := gammaBinom_at_one 2 (by norm_num)
  have h₃ := gammaBinom_at_zero 2 (by norm_num)
  have h₄ : gammaBinom 4 2 = 6 := by
    rw [← inv_inv (gammaBinom 4 2), inv_gammaBinom, inv_div]
    norm_num [Nat.factorial]
  constructor
  · rw [alternatingAtZero, hl, sum_insert (by decide), sum_insert (by decide), sum_singleton]
    norm_num [h₀, h₁, h₂, h₃, h₄]
  · rw [evenAtZero, hr, sum_singleton]
    norm_num [h₁]

example : alternatingAtZero (fun k ↦ ((2 : ℕ).choose k : ℂ)) 2 = evenAtZero 2 2 := by
  have hp (t : ℂ) : (∑ k ∈ Icc 2 2, (1 : ℂ) * (1 + t) ^ k) =
      ∑ k ∈ Icc 0 2, ((2 : ℕ).choose k : ℂ) * t ^ k := by
    rw [show Icc 2 2 = ({2} : Finset ℕ) by decide,
      show Icc 0 2 = ({0, 1, 2} : Finset ℕ) by decide,
      sum_singleton, sum_insert (by decide), sum_insert (by decide), sum_singleton]
    norm_num
    ring
  simpa only [alternatingAtZero, evenAtZero, Complex.ofReal_zero, add_zero, zero_div] using
    sum_neg_one_pow_gammaBinom_of_poly_identity 2 2 0 2 (fun _ ↦ 1)
      (fun k ↦ ((2 : ℕ).choose k : ℂ)) hp 0 (by norm_num)

private noncomputable def shiftedKnuthSum (m n : ℕ) (v : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1),
    (-1 : ℂ) ^ k * (n.choose k : ℂ) / 2 ^ (k + m) *
      gammaBinom (2 * k + 2 * m + v) ((2 * k + 2 * m + v) / 2) *
      (gammaBinom (k + m + v) (v / 2))⁻¹

-- With n = 0 the even branch includes both endpoints k = 0 and k = 1.
example : shiftedKnuthSum 2 0 0 = 3 / 2 := by
  unfold shiftedKnuthSum
  rw [knuth_old_sum_gammaBinom_shift 2 0 0 (by norm_num), ite_eq_left (by decide : Even (0 : ℕ))]
  norm_num [sum_range_succ, gammaBinom, Nat.choose, Nat.factorial]

-- With m = 0 and n odd the surviving interval is empty, even when v is nonzero.
example (v : ℝ) (hv : -1 < v) : shiftedKnuthSum 0 1 v = 0 := by
  unfold shiftedKnuthSum
  rw [knuth_old_sum_gammaBinom_shift 0 1 v hv, ite_eq_right (by decide : ¬ Even (1 : ℕ)),
    show Icc 1 (((0 : ℕ) + 1) / 2) = ∅ by decide, sum_empty, neg_zero]

-- The global minus sign is visible already in the first nonempty odd branch.
example : shiftedKnuthSum 1 1 0 = -(1 / 2) := by
  unfold shiftedKnuthSum
  rw [knuth_old_sum_gammaBinom_shift 1 1 0 (by norm_num), ite_eq_right (by decide : ¬ Even (1 : ℕ)),
    show Icc 1 (((1 : ℕ) + 1) / 2) = {1} by decide, sum_singleton]
  norm_num [gammaBinom, Nat.factorial]

-- The two retained odd indices are 1 and 3, giving degrees 4 and 6.
example : shiftedKnuthSum 3 3 0 = -(23 / 16) := by
  unfold shiftedKnuthSum
  rw [knuth_old_sum_gammaBinom_shift 3 3 0 (by norm_num), ite_eq_right (by decide : ¬ Even (3 : ℕ)),
    show Icc 1 (((3 : ℕ) + 1) / 2) = {1, 2} by decide]
  norm_num [gammaBinom, Nat.choose, Nat.factorial]

-- A nonzero parameter changes both weights in the even branch.
example : shiftedKnuthSum 2 2 2 = 3 / 8 := by
  unfold shiftedKnuthSum
  rw [knuth_old_sum_gammaBinom_shift 2 2 2 (by norm_num), ite_eq_left (by decide : Even (2 : ℕ))]
  norm_num [sum_range_succ, gammaBinom, Nat.choose, Nat.factorial]

private noncomputable def oddGammaBinomialRhs (n : ℕ) (v : ℝ) : ℂ :=
  1 / 2 * gammaBinom (2 * n + v + 2) ((2 * n + v + 2) / 2) *
      (gammaBinom (n + v + 1) (v / 2))⁻¹ -
    gammaBinom (2 * n + v) ((2 * n + v) / 2) * (gammaBinom (n + v) (v / 2))⁻¹

-- The two terms at n = 3, v = 2, are 6 and 1. Both nontrivial denominators matter.
example : oddGammaBinomialRhs 3 2 = 7 := by
  rw [oddGammaBinomialRhs, ← sum_choose_two_mul_sub_one_inv_gammaBinom 3 2 (by norm_num),
    show Icc 1 (((3 : ℕ) + 1) / 2) = ({1, 2} : Finset ℕ) by decide,
    sum_insert (by decide), sum_singleton]
  norm_num [gammaBinom, Nat.choose, Nat.factorial]

-- At n = 0 the right-hand terms cancel for every admissible parameter.
example (v : ℝ) (hv : -1 < v) : oddGammaBinomialRhs 0 v = 0 := by
  rw [oddGammaBinomialRhs, ← sum_choose_two_mul_sub_one_inv_gammaBinom 0 v hv,
    show Icc 1 (((0 : ℕ) + 1) / 2) = (∅ : Finset ℕ) by decide, sum_empty]

private noncomputable def knuthOldSum (n : ℕ) (v : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1),
    (-1 : ℂ) ^ k * (n.choose k : ℂ) / 2 ^ k *
      gammaBinom (2 * k + v) ((2 * k + v) / 2) * (gammaBinom (k + v) (v / 2))⁻¹

-- The constant moment, odd cancellation, and the first two nonconstant even moments.
example : knuthOldSum 0 0 = 1 := by
  rw [knuthOldSum, knuth_old_sum_gammaBinom 0 0 (by norm_num), ite_eq_left (by decide : Even 0)]
  norm_num [inv_gammaBinom]

example : knuthOldSum 3 0 = 0 := by
  rw [knuthOldSum, knuth_old_sum_gammaBinom 3 0 (by norm_num), ite_eq_right (by decide : ¬ Even 3)]

example : knuthOldSum 2 0 = 1 / 2 := by
  rw [knuthOldSum, knuth_old_sum_gammaBinom 2 0 (by norm_num), ite_eq_left (by decide : Even 2)]
  norm_num [inv_gammaBinom, Nat.factorial]

example : knuthOldSum 4 0 = 3 / 8 := by
  rw [knuthOldSum, knuth_old_sum_gammaBinom 4 0 (by norm_num), ite_eq_left (by decide : Even 4)]
  norm_num [inv_gammaBinom, Nat.factorial, show (4 : ℕ).choose 2 = 6 by decide]

-- A nonintegral negative parameter changes the even moment and remains in the stated domain.
example : knuthOldSum 2 (-1 / 2) = 2 / 3 := by
  have hcomp : (gammaBinom (3 / 4) (-(1 / 4)))⁻¹ = (gammaBinom (3 / 4) 1)⁻¹ := by
    rw [inv_gammaBinom, inv_gammaBinom,
      show (3 / 4 : ℂ) - -(1 / 4) = 1 by norm_num,
      show (3 / 4 : ℂ) - 1 = -(1 / 4) by norm_num, mul_comm]
  have hparam : ((↑(-1 / 2 : ℝ)) : ℂ) = -(1 / 2) := by push_cast; ring
  rw [knuthOldSum, knuth_old_sum_gammaBinom 2 (-1 / 2) (by norm_num),
    ite_eq_left (by decide : Even 2), hparam,
    show (((2 : ℕ) : ℂ) + -(1 / 2)) / 2 = 3 / 4 by norm_num,
    show (-(1 / 2) : ℂ) / 2 = -(1 / 4) by norm_num, hcomp,
    gammaBinom_at_one (3 / 4) (by norm_num [Complex.div_ofNat_re])]
  norm_num [show (2 : ℕ).choose (2 / 2) = 2 by decide]

private noncomputable def evenGammaBinomialLhs (n : ℕ) (v : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1),
    ((2 * n).choose (2 * k) : ℂ) * ((2 * (n - k)).choose (n - k) : ℂ) *
      gammaBinom (2 * k + v) ((2 * k + v) / 2) *
      (gammaBinom ((2 * n + v) / 2) ((n : ℂ) - k))⁻¹

-- Both even indices are present at n = 2. Changing v changes the two weights.
example : evenGammaBinomialLhs 2 0 = 24 := by
  rw [evenGammaBinomialLhs, sum_choose_two_mul_gammaBinom_even 2 0 (by norm_num)]
  norm_num [sum_range_succ, gammaBinom, Nat.choose, Nat.factorial]

example : evenGammaBinomialLhs 2 2 = 48 := by
  rw [evenGammaBinomialLhs, sum_choose_two_mul_gammaBinom_even 2 2 (by norm_num)]
  norm_num [sum_range_succ, gammaBinom, Nat.choose, Nat.factorial]

-- Degree zero retains the term at k = 0 even for the negative parameters.
example (v : ℝ) (hv : -1 < v) : evenGammaBinomialLhs 0 v = gammaBinom v (v / 2) := by
  have hz : -1 < (((v : ℂ) / 2).re) := by
    rw [Complex.div_ofNat_re, Complex.ofReal_re]
    linarith
  rw [evenGammaBinomialLhs, sum_choose_two_mul_gammaBinom_even 0 v hv]
  norm_num [sum_range_succ, gammaBinom_at_zero (v / 2) hz]

-- Whole-angle integrability holds even at singular negative sine exponents > -1.
example : IntervalIntegrable
    (fun x : ℝ ↦ (Real.cos x : ℂ) ^ 2 * (Real.sin x : ℂ) ^ (-1 / 2 : ℂ))
    MeasureTheory.volume 0 Real.pi :=
  intervalIntegrable_cos_pow_mul_sin_cpow 2 (-1 / 2) (by norm_num)
