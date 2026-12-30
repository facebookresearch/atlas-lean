/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.SieveWeights
public import Mathlib.Analysis.Real.Sqrt
import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeDensityHurwitzNormValuationsIn
import MathlibExt.NumberTheory.ErdosKacTruncation
import Mathlib.Tactic.FieldSimp

/-!
# Cost of removing tests at primes dividing the modulus

For a positive modulus `q`, omitting tests at prime divisors of `q` increases the
product of complements of prime reciprocals by a factor of at most two per omitted
prime. Dividing this bound on the factor by `q` gives `penalty q`, with
`q * penalty q ^ 2` tending to zero as `q` grows.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes

open Finset Real Filter Topology

/-- Two to the number of distinct prime factors of `q`, divided by `q` in the reals, with value
zero at zero. -/
def penalty (q : ℕ) : ℝ := 2 ^ q.primeFactors.card / (q : ℝ)

/-- The penalty is nonnegative for every natural modulus, including zero. -/
theorem penalty_nonneg (q : ℕ) : 0 ≤ penalty q := by unfold penalty; positivity

/-- Apply `Nat.threshold_pow_card_large_primeFactors` at 16 for a positive integer
and allow up to 16 smaller prime factors. -/
private theorem pow_card_bound {q : ℕ} (hq : q ≠ 0) :
    (16 : ℝ) ^ q.primeFactors.card ≤ 16 ^ 16 * q := by
  have hl := Nat.threshold_pow_card_large_primeFactors hq.bot_lt (show (0 : ℝ) ≤ 16 by norm_num)
  have hc : (q.primeFactors.filter (fun p : ℕ => ¬16 ≤ (p : ℝ))).card ≤ 16 := by
    refine le_trans (card_le_card (t := range 16) ?_) (card_range _).le
    intro p hp
    exact mem_range.mpr (by exact_mod_cast lt_of_not_ge (mem_filter.mp hp).2)
  rw [← card_filter_add_card_filter_not (s := q.primeFactors) (fun p : ℕ => 16 ≤ (p : ℝ)),
    pow_add, mul_comm]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hc) hl (by positivity) (by positivity)

/-- As the natural modulus `q` tends to infinity, `q * penalty q ^ 2` tends to zero. -/
theorem tendsto_penalty_sq : Tendsto (fun q : ℕ => (q : ℝ) * penalty q ^ 2) atTop (𝓝 0) := by
  have ht : Tendsto (fun q : ℕ => Real.sqrt (16 ^ 16 / (q : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_natCast_atTop_atTop.const_div_atTop (16 ^ 16 : ℝ)).sqrt
  refine squeeze_zero' (Eventually.of_forall fun q => by positivity) ?_ ht
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [← Real.sqrt_sq (show 0 ≤ (q : ℝ) * penalty q ^ 2 by positivity)]
  apply sqrt_le_sqrt
  have h := pow_card_bound hq.ne'
  rw [show (16 : ℝ) ^ q.primeFactors.card =
      ((2 : ℝ) ^ q.primeFactors.card) ^ 4 by rw [← pow_mul, mul_comm, pow_mul]; norm_num] at h
  unfold penalty
  field_simp
  rwa [mul_comm (q : ℝ)]

/-- The penalty tends to zero as the natural modulus tends to infinity. -/
theorem tendsto_penalty : Tendsto penalty atTop (𝓝 0) := by
  refine squeeze_zero penalty_nonneg ?_ tendsto_penalty_sq
  intro q
  by_cases h : q = 0
  · simp [h, penalty]
  have he : (1 : ℝ) ≤ q * penalty q := by
    rw [penalty, mul_div_cancel₀ _ (by exact_mod_cast h : (q : ℝ) ≠ 0)]
    exact one_le_pow₀ (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_right he (penalty_nonneg q)]

variable {r : ℝ} {q : ℕ}

private theorem density_pos (r : ℝ) : 0 < density (primes r) recip :=
  prod_pos fun _ hp => sub_pos.mpr ((recip_bounds (mem_primes.mp hp).2).2.trans_lt (by norm_num))

/-- For a positive modulus `q`, omit the primes dividing `q` from the product of `1 - 1/p` over
primes up to `exp r`. The resulting product divided by `q` is at most the original product times
`penalty q`. -/
theorem omitted_density (r : ℝ) (hq : q ≠ 0) :
    density (primes r) (omitFactors q recip) / q ≤ density (primes r) recip * penalty q := by
  rw [penalty, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hc : ((primes r).filter (· ∣ q)).card ≤ q.primeFactors.card :=
    card_le_card fun p hp => Nat.mem_primeFactors.mpr
      ⟨(mem_primes.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2, hq⟩
  calc
    _ ≤ ∏ p ∈ primes r, (1 - recip p) * (if p ∣ q then 2 else 1) := by
      have hx (p) (hp : p ∈ primes r) : recip p ≤ 1 / 2 :=
        (recip_bounds (mem_primes.mp hp).2).2
      refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_) <;>
        unfold omitFactors <;> split <;> linarith [hx p hp]
    _ ≤ _ := by
      rw [prod_mul_distrib, ← prod_filter, prod_const]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hc) (density_pos r).le

/-- The product of the negated reciprocals on `t` if `q` divides the product of the elements of
`t`, and zero otherwise. -/
def coefficient (q : ℕ) (t : Finset ℕ) : ℝ :=
  if q ∣ ∏ p ∈ t, p then ∏ p ∈ t, -recip p else 0

/-- For modulus one the coefficient of any finite set is the product of its negated reciprocals.
-/
theorem coefficient_one (t : Finset ℕ) : coefficient 1 t = ∏ p ∈ t, -recip p :=
  ite_eq_left (one_dvd _)

private theorem coefficient_eq (hq : q ∣ ∏ p ∈ primes r, p) (hq' : Squarefree q) :
    ∑ t ∈ (primes r).powerset, coefficient q t =
      ∏ p ∈ primes r, (-recip p + if p ∣ q then 0 else 1) := by
  have hs (p) (hp : p ∈ primes r) := (mem_primes.mp hp).2
  have hsub := Nat.primeFactors_mono hq (prod_pos fun p hp => (hs p hp).pos).ne'
  rw [Nat.primeFactors_prod hs] at hsub
  rw [prod_add]
  refine sum_congr rfl fun t ht => ?_
  have ht' (p) (hp : p ∈ t) := hs p (mem_powerset.mp ht hp)
  have hd : q ∣ ∏ p ∈ t, p ↔ q.primeFactors ⊆ t := by
    have h := Nat.prod_primeFactors_dvd_iff (n := q)
      (show (∏ p ∈ t, p) ≠ 0 from (prod_pos fun p hp => (ht' p hp).pos).ne')
    rwa [Nat.primeFactors_prod ht', Nat.prod_primeFactors_of_squarefree hq'] at h
  unfold coefficient
  split
  · next h =>
      have he : (∏ p ∈ primes r \ t, (if p ∣ q then (0 : ℝ) else 1)) = 1 := by
        refine prod_eq_one fun p hp => ite_eq_right fun hpq => ?_
        exact (mem_sdiff.mp hp).2 (hd.mp h (Nat.mem_primeFactors.mpr
          ⟨hs p (mem_sdiff.mp hp).1, hpq, hq'.ne_zero⟩))
      rw [he, mul_one]
  · next h =>
      obtain ⟨p, hp, hn⟩ := not_subset.mp (mt hd.mpr h)
      rw [prod_eq_zero (f := fun p => if p ∣ q then (0 : ℝ) else 1)
        (mem_sdiff.mpr ⟨hsub hp, hn⟩)
        (ite_eq_left (Nat.mem_primeFactors.mp hp).2.1), mul_zero]

/-- For a positive modulus `q`, selecting all multiples of `q` in the full
inclusion-exclusion sum costs at most `penalty q` times the product
of the local densities at the primes up to `exp r`. -/
theorem full_coefficient_bound (r : ℝ) (hq : q ≠ 0) :
    |∑ t ∈ (primes r).powerset, coefficient q t| ≤ density (primes r) recip * penalty q := by
  by_cases hd : q ∣ ∏ p ∈ primes r, p
  · have hs (p) (hp : p ∈ primes r) := (mem_primes.mp hp).2
    have hf := Nat.squarefree_prod_primeFactors (∏ p ∈ primes r, p)
    rw [Nat.primeFactors_prod hs] at hf
    have hsq := hf.squarefree_of_dvd hd
    rw [coefficient_eq hd hsq]
    have hpf : (primes r).filter (· ∣ q) = q.primeFactors := by
      have hsub := Nat.primeFactors_mono hd (prod_pos fun p hp => (hs p hp).pos).ne'
      rw [Nat.primeFactors_prod hs] at hsub
      exact Subset.antisymm (fun p hp => Nat.mem_primeFactors.mpr
        ⟨hs p (mem_filter.mp hp).1, (mem_filter.mp hp).2, hq⟩)
        fun p hp => mem_filter.mpr ⟨hsub hp, (Nat.mem_primeFactors.mp hp).2.1⟩
    refine le_trans (le_of_eq ?_) (omitted_density r hq)
    have he : (q : ℝ) = ∏ p ∈ primes r, if p ∣ q then (p : ℝ) else 1 := by
      rw [← prod_filter, hpf, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    conv_rhs => arg 2; rw [he]
    rw [Finset.abs_prod, density, ← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    by_cases h : p ∣ q
    · simp [h, omitFactors, recip]
    · have h' : recip p ≤ 1 / 2 := (recip_bounds (hs p hp)).2
      simp only [h, ↓reduceIte, omitFactors, div_one, abs_of_nonneg (by linarith :
        0 ≤ -recip p + 1)]
      ring
  · have he (t : Finset ℕ) (ht : t ∈ (primes r).powerset) : coefficient q t = 0 :=
      ite_eq_right fun h => hd (h.trans (prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp ht)))
    rw [sum_eq_zero he, abs_zero]
    exact mul_nonneg (density_pos _).le (penalty_nonneg _)

end MetaMathlibExt.SemigroupPrimes
