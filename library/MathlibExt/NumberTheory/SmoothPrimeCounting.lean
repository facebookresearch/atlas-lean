/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.Order.Field.GeomSum
import MathlibExt.NumberTheory.DivisorApproximantPrimeCounting
import MathlibExt.NumberTheory.PrimeCountingFromDivisors

/-!
# Prime counting from the smooth divisor count

For every natural number $n \ge 2$, the smooth prime count differs from the number of primes
at most $n$ by less than $0.7129749140934$.

## References

- [Carlos M. Alberto and Mavacala N. Saidi, *A New Asymptotic Formula for π(n) with the
  Divisor Counting Function* (Theorem 2)][albertoSaidi2026].
-/

namespace MetaMathlibExt

open Finset

private noncomputable def weight (k j : ℕ) : ℝ :=
  Real.exp (-((Real.pi / 2) ^ 2 * k * j ^ 3 * Real.sin (k * Real.pi / j) ^ 2))

private noncomputable def smoothCount (k : ℕ) : ℝ := ∑ j ∈ Icc 1 k, weight k j

-- The excess in the smooth count comes entirely from nondivisors.
private theorem smoothCount_sub_card (k : ℕ) :
    smoothCount k - k.divisors.card = ∑ j ∈ (Icc 1 k).filter (fun j => ¬ j ∣ k), weight k j := by
  have hdiv : ∑ j ∈ k.divisors, weight k j = k.divisors.card := by
    calc
      _ = ∑ _j ∈ k.divisors, (1 : ℝ) := by
        apply sum_congr rfl
        intro j hj
        obtain ⟨d, hd⟩ := Nat.dvd_of_mem_divisors hj
        have hj₀ : (j : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hj).ne'
        have harg : (k : ℝ) * Real.pi / j = d * Real.pi := by
          rw [hd, Nat.cast_mul]
          field_simp
        simp [weight, harg, Real.sin_nat_mul_pi]
      _ = _ := by simp
  have split := sum_filter_add_sum_filter_not (Icc 1 k) (· ∣ k) (f := weight k)
  rw [show (Icc 1 k).filter (· ∣ k) = k.divisors by rw [Nat.divisors, Ico_add_one_right_eq_Icc],
    hdiv] at split
  exact sub_eq_of_eq_add (by simpa only [smoothCount, add_comm] using split.symm)

-- Off the divisors the published sine bound gives geometric decay in j.
private theorem weight_le_of_not_dvd {k j : ℕ} (hj : j ∈ Icc 1 k) (hnd : ¬ j ∣ k) :
    weight k j ≤ Real.exp (-k) ^ j := by
  have h := abs_exp_approx_sub_dvd_indicator_le (fun i _ => (Real.pi / 2) ^ 2 * (i : ℝ) ^ 2)
    (fun i m hi _ h => one_le_pi_div_two_sq_mul_sq_mul_sin_sq i m hi h)
    j k (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  simp only [hnd, ↓reduceIte, sub_zero, abs_of_pos (Real.exp_pos _)] at h
  unfold weight
  rw [← Real.exp_nat_mul]
  convert h using 1 <;> congr 1 <;> ring

private theorem sum_geometric_from_two_le (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ∑ j ∈ Icc 2 n, Real.exp (-a) ^ j ≤ Real.exp (-a) / (Real.exp a - 1) := by
  rw [← Ico_add_one_right_eq_Icc]
  refine (geom_sum_Ico_le_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).trans_eq ?_
  rw [Real.exp_neg]
  field_simp

-- Since 1 always divides k, the nondivisor tail starts at j = 2, not j = 1.
private theorem smoothCount_error {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ smoothCount k - k.divisors.card ∧
      k * (smoothCount k - k.divisors.card) ≤ Real.exp (-k) := by
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [smoothCount_sub_card]
  have hnonneg : 0 ≤ ∑ j ∈ (Icc 1 k).filter (fun j => ¬ j ∣ k), weight k j :=
    sum_nonneg fun _ _ => (Real.exp_pos _).le
  refine ⟨hnonneg, ?_⟩
  have hsum : ∑ j ∈ (Icc 1 k).filter (fun j => ¬ j ∣ k), weight k j ≤
      Real.exp (-k) / (Real.exp k - 1) := calc
    _ ≤ ∑ j ∈ (Icc 1 k).filter (fun j => ¬ j ∣ k), Real.exp (-k) ^ j :=
      sum_le_sum fun _ hj => weight_le_of_not_dvd (mem_filter.mp hj).1 (mem_filter.mp hj).2
    _ ≤ ∑ j ∈ Icc 2 k, Real.exp (-k) ^ j := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro j hj
      obtain ⟨hj, hnd⟩ := mem_filter.mp hj
      obtain ⟨hj₁, hjk⟩ := mem_Icc.mp hj
      have hne : j ≠ 1 := fun h => hnd (h ▸ one_dvd k)
      exact mem_Icc.mpr ⟨by omega, hjk⟩
    _ ≤ _ := sum_geometric_from_two_le k hk₀ k
  have hkexp : (k : ℝ) ≤ Real.exp k - 1 := by linarith only [Real.add_one_le_exp k]
  calc
    _ ≤ (Real.exp k - 1) * (Real.exp (-k) / (Real.exp k - 1)) :=
      mul_le_mul hkexp hsum hnonneg (hk₀.le.trans hkexp)
    _ = _ := by field_simp [(hk₀.trans_le hkexp).ne']

-- Only primes can contribute a deficit, and at a prime the exact divisor count is two.
private theorem primeCounting_sub_smooth_le (n : ℕ) :
    (Nat.primeCounting n : ℝ) - ∑ k ∈ Icc 2 n, Real.exp (-(k * (smoothCount k - 2))) ≤ 1 / 2 := by
  have hπ : (Nat.primeCounting n : ℝ) = ∑ k ∈ Icc 2 n, (if k.Prime then 1 else 0 : ℝ) := by
    rw [sum_boole, ← Nat.primesLE_eq_filter_Icc_two]
    simp
  rw [hπ, ← sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Icc 2 n, Real.exp (-(k : ℝ)) := by
      apply sum_le_sum
      intro k hk
      by_cases hp : k.Prime
      · simp only [hp, ↓reduceIte]
        have h := (smoothCount_error (mem_Icc.mp hk).1).2
        have hcard : k.divisors.card = 2 := by simp [hp.divisors, Ne.symm hp.ne_one]
        rw [hcard, Nat.cast_ofNat] at h
        linarith only [h, Real.one_sub_le_exp_neg (k * (smoothCount k - 2))]
      · simp only [hp, ↓reduceIte, zero_sub]
        exact (neg_nonpos.mpr (Real.exp_pos _).le).trans (Real.exp_pos _).le
    _ = ∑ k ∈ Icc 2 n, Real.exp (-1) ^ k := by simp [← Real.exp_nat_mul]
    _ ≤ Real.exp (-1) / (Real.exp 1 - 1) := sum_geometric_from_two_le 1 zero_lt_one n
    _ ≤ 1 / 2 := by
      have he : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
      rw [Real.exp_neg]
      field_simp [show 0 < Real.exp 1 - 1 by linarith]
      nlinarith only [he, sq_nonneg (Real.exp 1 - 2)]

/-- **Prime-counting function from the smooth divisor count.** For a natural number $k$ let
$$\tilde\tau(k) = \sum_{j=1}^{k} \exp\left(-(\pi/2)^2 k j^3 \sin^2\frac{k\pi}{j}\right),$$
and for $n \ge 2$ let $\tilde\pi(n) = \sum_{k=2}^{n} e^{-k(\tilde\tau(k) - 2)}$. Then for every
natural number $n \ge 2$, $|\tilde\pi(n) - \pi(n)| < 0.7129749140934$, where $\pi(n)$ is the
number of primes at most $n$.

The constant is $0.684 + 1/(e^3(e - 1))$ truncated to thirteen decimal places, the sum of the
two one-sided bounds, as the two-sided bound requires.

Source: Carlos M. Alberto and Mavacala N. Saidi, *A New Asymptotic Formula for π(n) with the
Divisor Counting Function*, INTEGERS 26 (2026), Article A46, Theorem 2
(`integers-2026-A46-thm-2`). -/
public theorem primeCountingApprox_abs_sub_lt (n : ℕ) (hn : 2 ≤ n) :
    let τ' : ℕ → ℝ := fun k => ∑ j ∈ Icc 1 k,
      Real.exp (-((Real.pi / 2) ^ 2 * k * j ^ 3 * Real.sin (k * Real.pi / j) ^ 2))
    |∑ k ∈ Icc 2 n, Real.exp (-(k * (τ' k - 2))) - Nat.primeCounting n| < 0.7129749140934 := by
  change |∑ k ∈ Icc 2 n, Real.exp (-(k * (smoothCount k - 2))) - Nat.primeCounting n| < _
  refine abs_lt.mpr ⟨by linarith only [primeCounting_sub_smooth_le n], ?_⟩
  calc
    _ ≤ ∑ k ∈ Icc 2 n, Real.exp (-(k * ((k.divisors.card : ℝ) - 2))) - Nat.primeCounting n := by
      apply sub_le_sub_right
      apply sum_le_sum
      intro k hk
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (sub_nonneg.mp (smoothCount_error (mem_Icc.mp hk).1).1) 2) k.cast_nonneg)
    _ < 1 / (Real.exp 3 * (Real.exp 1 - 1)) := primeCountingApprox_sub_lt n hn
    _ < _ := by
      have h₁ : 1 ≤ Real.exp 1 - 1 := by linarith only [Real.add_one_le_exp 1]
      have h₃ : 4 ≤ Real.exp 3 := by linarith only [Real.add_one_le_exp 3]
      have hd := mul_le_mul h₃ h₁ zero_le_one (Real.exp_pos 3).le
      rw [div_lt_iff₀ (by linarith only [hd])]
      linarith only [hd]

end MetaMathlibExt
