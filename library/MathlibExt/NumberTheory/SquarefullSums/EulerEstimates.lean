/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquarefullSums.QuadraticEuler
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bounds for the two finite Euler products

At exponent 3/2 the product is bounded independently of the field.
At exponent 1, retain just the first-order contribution of split primes.
The contributions of order 1/q² are summable even with exponent 3/2
in place of 2.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open Finset NumberField

/-- A positive absolute constant bounding products of the factors
1 + 2 q^(-3/2) over finite sets of positive integers. -/
def correction : ℝ := Real.exp (∑' n : ℕ, 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)))

/-- Positivity of the exponential correction by `Real.exp_pos`. -/
theorem correction_pos : 0 < correction := Real.exp_pos _

/-- The product over any finite set of naturals, with the real power convention
at zero, is bounded by `correction` using `Real.add_one_le_exp`. -/
theorem prod_correction_le (s : Finset ℕ) :
    ∏ q ∈ s, (1 + 2 * (q : ℝ) ^ (-(3 / 2 : ℝ))) ≤ correction := by
  have hsum : Summable fun n : ℕ => 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).mul_left 2
  refine le_trans ?_ (Real.exp_le_exp.mpr (hsum.sum_le_tsum s (fun _ _ => by positivity)))
  rw [Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro q _
  rw [add_comm]
  exact Real.add_one_le_exp _

/-- Split primes at most T for the radicand −p, excluding 2 and p. -/
def splitPrimes (p T : ℕ) := (Nat.primesLE T).filter (Split p)

/-- The finite product of 1 + 1/(2q) over split primes q at most T. -/
def splitMass (p T : ℕ) : ℝ := ∏ q ∈ splitPrimes p T, (1 + 1 / (2 * (q : ℝ)))

private theorem inv_bound {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ 1 + 2 * x := by
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

private theorem split_bound {x : ℝ} (hx : 2 ≤ x) :
    (1 - x⁻¹)⁻¹ ≤ (1 + 1 / (2 * x)) ^ 2 * (1 + 2 / x ^ 2) := by
  have h : 0 < x := by linarith
  have h' : 0 < x - 1 := by linarith
  rw [show 1 - x⁻¹ = (x - 1) / x by field_simp, inv_div]
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg x)]

private theorem local_bound (p q : ℕ) (hq : q.Prime) :
    (1 - (localNorm p q : ℝ)⁻¹)⁻¹ ≤
      (if q = 2 then 2 else 1) * (if q = p then 2 else 1) *
      (if Split p q then 1 + 1 / (2 * (q : ℝ)) else 1) ^ 2 *
      (1 + 2 * (q : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have h : 2 ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hpos : 0 < (q : ℝ) := by linarith
  have hpow : 2 / (q : ℝ) ^ 2 ≤ 2 * (q : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_two, ← Real.rpow_neg hpos.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by norm_num)
  by_cases hs : Split p q
  · simp only [localNorm, hs, true_or, ite_true, ite_eq_right hs.2.1, ite_eq_right hs.2.2.1,
      one_mul]
    exact (split_bound h).trans (by gcongr)
  have hi : (1 - (q : ℝ)⁻¹)⁻¹ ≤ 2 := by
    have hh : (q : ℝ)⁻¹ ≤ 1 / 2 := by rw [← one_div]; gcongr
    linarith [inv_bound (by positivity) hh]
  have hc : (0 : ℝ) ≤ 2 * (q : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
  rw [ite_eq_right hs, one_pow, mul_one]
  by_cases h2 : q = 2
  · rw [localNorm, ite_eq_left (Or.inr (Or.inl h2)), ite_eq_left h2]
    split <;> linarith
  by_cases hp : q = p
  · rw [localNorm, ite_eq_left (Or.inr (Or.inr hp)), ite_eq_right h2, ite_eq_left hp]
    linarith
  simp only [localNorm, hs, h2, hp, false_or, ite_false, one_mul, Nat.cast_pow]
  have hh : ((q : ℝ) ^ 2)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  exact (inv_bound (by positivity) hh).trans (by rw [← div_eq_mul_inv]; gcongr)

namespace Imaginary

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)

include E

/-- For a quadratic field `E` of discriminant −4p with p prime, the sum of
norms to the power −3/2 over any finite set of nonzero ideals of norm ≤ T
has a bound independent of both p and T. -/
theorem sum_three_halves_le (T : ℕ) (s : Finset (Ideal (𝓞 K)))
    (hs : ∀ I ∈ s, I ≠ 0 ∧ Ideal.absNorm I ≤ T) :
    ∑ I ∈ s, (Ideal.absNorm I : ℝ) ^ (-(3 / 2 : ℝ)) ≤ correction ^ 2 := by
  refine (E.euler_bound (by norm_num : (0 : ℝ) < 3 / 2) T s hs).trans ?_
  rw [prod_pow]
  have hb (q) (hq : q ∈ Nat.primesLE T) : (localNorm p q : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      (q : ℝ) ^ (-(3 / 2 : ℝ)) ∧ (q : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
    have ht : 2 ≤ (q : ℝ) := by exact_mod_cast Nat.two_le_of_mem_primesLE hq
    refine ⟨Real.rpow_le_rpow_of_nonpos (by linarith) (by exact_mod_cast le_localNorm p q)
      (by norm_num), ?_⟩
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (q : ℝ))
      (by norm_num : -(3 / 2 : ℝ) ≤ -1)).trans ?_
    rw [Real.rpow_neg_one, ← one_div]
    gcongr
  have h0 (q) (hq : q ∈ Nat.primesLE T) :
      0 ≤ (1 - (localNorm p q : ℝ) ^ (-(3 / 2 : ℝ)))⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr ((hb q hq).1.trans ((hb q hq).2.trans (by norm_num))))
  apply pow_le_pow_left₀ (prod_nonneg h0) _ 2
  refine le_trans (prod_le_prod₀ h0 ?_) (prod_correction_le _)
  intro q hq
  obtain ⟨h₁, h₂⟩ := hb q hq
  exact (inv_bound (by positivity) (h₁.trans h₂)).trans (by gcongr)

/-- For a quadratic field `E` of discriminant −4p with p prime, the sum of
reciprocal norms over a finite set of nonzero ideals of norm ≤ T is bounded
by an absolute constant times the fourth power of the split-prime product. -/
theorem sum_reciprocal_le (T : ℕ) (s : Finset (Ideal (𝓞 K)))
    (hs : ∀ I ∈ s, I ≠ 0 ∧ Ideal.absNorm I ≤ T) :
    ∑ I ∈ s, (Ideal.absNorm I : ℝ)⁻¹ ≤
      16 * correction ^ 2 * splitMass p T ^ 4 := by
  have h := E.euler_bound (r := 1) zero_lt_one T s hs
  simp only [Real.rpow_neg_one, prod_pow] at h
  apply h.trans
  let u := Nat.primesLE T
  have h0 (q) (hq : q ∈ u) : 0 ≤ (1 - (localNorm p q : ℝ)⁻¹)⁻¹ := by
    have hn : 1 ≤ (localNorm p q : ℝ) := by
      exact_mod_cast (Nat.one_lt_of_mem_primesLE hq).le.trans (le_localNorm p q)
    exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ hn))
  have hl := prod_le_prod₀ h0 (fun q hq => local_bound p q (Nat.prime_of_mem_primesLE hq))
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_pow,
    ← prod_filter (Split p)] at hl
  have hd (a : ℕ) : (∏ q ∈ u, if q = a then (2 : ℝ) else 1) ≤ 2 := by
    rw [prod_ite_eq' u a (fun _ => (2 : ℝ))]
    split <;> norm_num
  have he : (∏ q ∈ u, (1 - (localNorm p q : ℝ)⁻¹)⁻¹) ≤
      2 * 2 * splitMass p T ^ 2 * correction := by
    refine hl.trans (mul_le_mul ?_ (prod_correction_le u) (by positivity) (by positivity))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hd 2) (hd p) (prod_nonneg fun _ _ => by split <;> norm_num) (by norm_num))
      (sq_nonneg _)
  exact (pow_le_pow_left₀ (prod_nonneg h0) he 2).trans_eq (by ring)

end Imaginary

end MathlibExt.NumberTheory.SquarefullSums
