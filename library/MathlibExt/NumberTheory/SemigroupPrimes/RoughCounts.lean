/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.Periods
public import MathlibExt.NumberTheory.SemigroupPrimes.LocalDensity

/-!
# Upper bounds in residue classes and intervals

For `r ≥ 2`, the upper bounds for integers rough at `⌊exp r⌋₊` allow a rounding
error of `exp (4 * r)` per endpoint, also when counting in a single residue class
modulo a positive integer.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes

open Finset Real

variable {q : ℕ} [NeZero q] {r : ℝ}

/-- The positive integers at most `N` with no prime factor at most `⌊exp r⌋₊`. -/
def sifted (r : ℝ) (N : ℕ) := (Ioc 0 N).filter (fun n : ℕ => n.IsRough ⌊exp r⌋₊)

/-- Membership in the sifted set means lying in `(0,N]` and being rough at `⌊exp r⌋₊`. -/
theorem mem_sifted {n N : ℕ} : n ∈ sifted r N ↔ (0 < n ∧ n ≤ N) ∧ n.IsRough ⌊exp r⌋₊ := by
  rw [sifted, mem_filter, mem_Ioc]

/-- The elements of the finite set `s` in the residue class `a` modulo a positive integer `q`. -/
def fiber (s : Finset ℕ) (a : ZMod q) := s.filter fun n : ℕ => (n : ZMod q) = a

omit [NeZero q] in
/-- For a positive modulus, inclusion of finite sets implies inclusion of their subsets in each
fixed residue class. -/
theorem fiber_mono {s t : Finset ℕ} (h : s ⊆ t) (a : ZMod q) : fiber s a ⊆ fiber t a :=
  filter_subset_filter _ h

/-- For positive `q`, each class modulo `q` contains at most `N / q + 1` integers in `(0,N]`. -/
theorem fiber_card (N : ℕ) (a : ZMod q) :
    ((fiber (Ioc 0 N) a).card : ℝ) ≤ (N : ℝ) / q + 1 := by
  have h := (abs_le.mp (class_discrepancy a N (Nat.coprime_one_left _) (by decide))).2
  simp only [one_dvd, ↓reduceIte, Nat.cast_one, div_one, ← sum_filter,
    sum_const, nsmul_eq_mul, mul_one] at h
  unfold fiber; linarith

private theorem class_term (t : Finset ℕ) (ht : ∀ p ∈ t, Nat.Prime p)
    (N : ℕ) (a : ZMod q) :
    |(∑ n ∈ fiber (Ioc 0 N) a, ∏ p ∈ t, -omitFactors q (hit n) p) -
      (N : ℝ) / q * ∏ p ∈ t, -omitFactors q recip p| ≤ 1 := by
  simp_rw [prod_omitFactors t ht, prod_hit t ht, prod_recip]
  by_cases h : (∏ p ∈ t, p).Coprime q
  · have he := class_discrepancy a N h (prod_pos fun p hp => (ht p hp).pos)
    have hs : |(-1 : ℝ) ^ t.card| = 1 := by simp
    have hb := mul_le_mul_of_nonneg_left he (abs_nonneg ((-1 : ℝ) ^ t.card))
    rw [← abs_mul, mul_one, hs] at hb
    refine le_trans (le_of_eq ?_) hb
    rw [mul_sub, mul_sum]
    congr 1
    rw [fiber, sum_filter]
    congr 1
    · refine sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    · rw [ite_eq_left h]; ring
  · simp [h]

private theorem class_error (hr : 0 ≤ r) (N : ℕ) (a : ZMod q) :
    |(∑ n ∈ fiber (Ioc 0 N) a, upper (blocks r) 0 (omitFactors q (hit n))) -
        (N : ℝ) / q * upper (blocks r) 0 (omitFactors q recip)| ≤ exp (4 * r) := by
  have he (x : ℕ → ℝ) := blockTerm_expansion (blocks r) 0 (blocks_disjoint hr) none x
  simp only [blockTerm] at he
  simp_rw [he]
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun t ht =>
    class_term _ (fun _ hp => selected_prime 0 ht hp) N a).trans ?_)
  simp only [sum_const, nsmul_eq_mul, mul_one]
  simpa using expansion_card 0 hr none

/-- The factor `majorant massConstant * exp massConstant` in the upper bounds for sifted counts.
-/
def countConstant := majorant massConstant * exp massConstant

/-- The constant multiplying the main term in the sifted count bounds is positive. -/
theorem countConstant_pos : 0 < countConstant := by unfold countConstant majorant; positivity

private theorem class_model (hr : 2 ≤ r) (q : ℕ) [NeZero q] :
    upper (blocks r) 0 (omitFactors q recip) / q ≤
      countConstant / r * penalty q := by
  have hr' : 0 < r := by linarith
  calc
    _ ≤ majorant massConstant * density (primes r) (omitFactors q recip) / q :=
      div_le_div_of_nonneg_right (upper_model hr'.le 0 q) (by positivity)
    _ ≤ majorant massConstant * (exp massConstant / r * penalty q) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((omitted_density r (NeZero.ne q)).trans
        (mul_le_mul_of_nonneg_right (density_primes r hr) (penalty_nonneg _)))
          (exp_pos _).le
    _ = _ := by unfold countConstant; ring

/-- For `2 ≤ r` and any positive modulus `q`, this bounds the number of positive
integers at most `N` in a given residue class having no prime divisor at most `exp r`. -/
theorem sifted_class (hr : 2 ≤ r) (N : ℕ) (a : ZMod q) :
    ((fiber (sifted r N) a).card : ℝ) ≤
      N * (countConstant / r * penalty q) + exp (4 * r) := by
  have hr' : 0 ≤ r := by linarith
  have hc := sum_le_sum (s := fiber (Ioc 0 N) a) fun n _ => rough_le_upper hr' q 0 n
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, fiber, filter_comm] at hc
  refine hc.trans (le_trans (sub_le_iff_le_add'.mp (abs_le.mp (class_error hr' N a)).2) ?_)
  apply add_le_add_left
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (class_model hr q) (by positivity)

private theorem interval_error (hr : 0 ≤ r) (N : ℕ) :
    |(∑ n ∈ Ioc 0 N, upper (blocks r) 0 (omitFactors 1 (hit n))) -
        N * upper (blocks r) 0 (omitFactors 1 recip)| ≤ exp (4 * r) := by
  simpa [fiber, ZMod.natCast_eq_zero_iff] using class_error hr N (0 : ZMod 1)

/-- For `2 ≤ r` and `A ≤ B`, the count in `(A,B]` of numbers with no prime
divisor at most `exp r` has an upper bound depending only on `r` and `B - A`. -/
theorem sifted_interval (hr : 2 ≤ r) {A B : ℕ} (h : A ≤ B) :
    (((Ioc A B).filter (fun n : ℕ => n.IsRough ⌊exp r⌋₊)).card : ℝ) ≤
      ((B : ℝ) - A) * (countConstant / r) + 2 * exp (4 * r) := by
  have hr' : 0 ≤ r := by linarith
  have hc := sum_le_sum (s := Ioc A B) fun n _ => rough_le_upper hr' 1 0 n
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hc
  have hu := (abs_le.mp (interval_error hr' B)).2
  rw [← sum_Ioc_consecutive _ (Nat.zero_le _) h] at hu
  have hl := (abs_le.mp (interval_error hr' A)).1
  have hm := class_model hr 1
  simp [penalty] at hm
  have hab : 0 ≤ (B : ℝ) - A := sub_nonneg.mpr (by exact_mod_cast h)
  linarith only [hc, hl, hu, mul_le_mul_of_nonneg_left hm hab]

/-- For `r ≥ 2`, the number of positive integers at most `N` rough at `⌊exp r⌋₊` is at most
`N * (countConstant / r) + exp (4 * r)`. -/
theorem sifted_card (hr : 2 ≤ r) (N : ℕ) :
    ((sifted r N).card : ℝ) ≤ N * (countConstant / r) + exp (4 * r) := by
  simpa [fiber, ZMod.natCast_eq_zero_iff, penalty] using sifted_class hr N (0 : ZMod 1)

end MetaMathlibExt.SemigroupPrimes
