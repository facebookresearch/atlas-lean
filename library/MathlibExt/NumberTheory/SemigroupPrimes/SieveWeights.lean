/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.PrimeBlocks
public import MathlibExt.NumberTheory.RoughNumbers
import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeDensityHurwitzNormValuationsIn
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Divisibility tests and upper weights

We evaluate the block polynomials on divisibility indicators, or on their local
means. In a residue class modulo `q` we can omit all tests at primes dividing
`q` for an upper bound, keeping the divisor expansion coprime to the modulus.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes

open Finset Real

variable {r : ℝ} {n : ℕ}

/-- If `n > 1` has no prime factor at most `⌊exp r⌋₊`, then `n > exp r`. -/
theorem rough_lt (h : n.IsRough ⌊exp r⌋₊) (hn : 1 < n) : exp r < n := by
  have h' := h.lt_of_prime_dvd (Nat.minFac_prime hn.ne') (Nat.minFac_dvd n)
  exact (Nat.floor_lt (exp_pos _).le).mp (h'.trans_le (Nat.le_of_dvd h.pos (Nat.minFac_dvd n)))

/-- A prime up to `exp r` cannot divide a number rough up to `⌊exp r⌋₊`,
by `Nat.IsRough.lt_of_prime_dvd`. -/
private theorem not_dvd (h : n.IsRough ⌊exp r⌋₊) {p : ℕ} (hp : p ∈ primes r) : ¬p ∣ n :=
  fun hd => (Nat.mem_primesLE.mp hp).1.not_gt (h.lt_of_prime_dvd (mem_primes.mp hp).2 hd)

/-- The real indicator of the condition that `p` divides `n`. -/
def hit (n p : ℕ) : ℝ := if p ∣ n then 1 else 0

/-- Set the weight at every divisor of `q` to zero and leave all other weights unchanged. -/
def omitFactors (q : ℕ) (x : ℕ → ℝ) (p : ℕ) := if p ∣ q then 0 else x p

private theorem hit_mem (n p : ℕ) : hit n p ∈ Set.Icc (0 : ℝ) 1 := by
  unfold hit; split <;> simp

/-- For positive `n`, the product of complements of the divisibility indicators over primes up to
`exp r` is one if `n` is rough at this cutoff and zero otherwise. -/
theorem density_hit (r : ℝ) (hn : 0 < n) :
    density (primes r) (hit n) = if n.IsRough ⌊exp r⌋₊ then 1 else 0 := by
  split
  · next h => exact prod_eq_one fun p hp => by simp [hit, not_dvd h hp]
  · next h =>
      replace h := mt Nat.isRough_iff.mpr h
      simp only [hn.ne', ne_eq, not_false_eq_true, true_and] at h
      push Not at h
      obtain ⟨p, hp, hd, hle⟩ := h
      exact prod_eq_zero (Nat.mem_primesLE.mpr ⟨hle, hp⟩) (by simp [hit, hd])

/-- For `r ≥ 0`, the roughness indicator at `⌊exp r⌋₊` is at most the upper polynomial at any
truncation parameter `K`, even after omitting primes dividing `q`. -/
theorem rough_le_upper (hr : 0 ≤ r) (q K n : ℕ) :
    (if n.IsRough ⌊exp r⌋₊ then (1 : ℝ) else 0) ≤
      upper (blocks r) K (omitFactors q (hit n)) := by
  have hm (p) : omitFactors q (hit n) p ∈ Set.Icc (0 : ℝ) 1 := by
    unfold omitFactors; split
    · simp
    · exact hit_mem n p
  have h := (sandwich (blocks r) K (blocks_disjoint hr) (fun _ p _ => hm p)).1
  rw [blocks_union hr] at h
  refine le_trans ?_ h
  split
  · next he =>
      exact le_of_eq (prod_eq_one fun p hp => by simp [omitFactors, hit, not_dvd he hp]).symm
  · exact density_nonneg fun p _ => (hm p).2

/-- For `r ≥ 0` and positive `n`, the absolute difference between the upper polynomial at the
divisibility indicators for `n` and the roughness indicator at `⌊exp r⌋₊` is bounded by the
remainder at the same indicators and parameter `K`. -/
theorem upper_gap (hr : 0 ≤ r) (K : ℕ) (hn : 0 < n) :
    |upper (blocks r) K (hit n) - (if n.IsRough ⌊exp r⌋₊ then 1 else 0)| ≤
      remainder (blocks r) K (hit n) := by
  have h := sandwich (blocks r) K (blocks_disjoint hr) (fun _ p _ => hit_mem n p)
  rw [blocks_union hr, density_hit r hn] at h
  rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
  exact h.2

/-- For a finite set `t` of primes, the product of their negated divisibility indicators at `n` is
`(-1)^t.card` if their product divides `n`, and zero otherwise. -/
theorem prod_hit (t : Finset ℕ) (ht : ∀ p ∈ t, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ t, -hit n p) = if (∏ p ∈ t, p) ∣ n then (-1 : ℝ) ^ t.card else 0 := by
  split
  · next h =>
      rw [← prod_const]
      exact prod_congr rfl fun p hp => by
        simp [hit, (dvd_prod_of_mem (fun p => p) hp).trans h]
  · next h =>
      have h' : ¬∀ p ∈ t, p ∣ n := fun he => h (prod_primes_dvd n
        (fun p hp => (ht p hp).prime) he)
      push Not at h'
      obtain ⟨p, hp, hn⟩ := h'
      exact prod_eq_zero hp (by simp [hit, hn])

/-- Over a finite set `t` of natural numbers, the product of the negated reciprocals is
`(-1)^t.card` divided by the product of the numbers, with division by zero giving zero. -/
theorem prod_recip (t : Finset ℕ) :
    (∏ p ∈ t, -recip p) = (-1 : ℝ) ^ t.card / ↑(∏ p ∈ t, p) := by
  simp only [recip, ← neg_div, prod_div_distrib, Nat.cast_prod, prod_const]

/-- For a finite set of primes, omitting divisors of `q` preserves the product of negated weights
if the product of the primes is coprime to `q`, and gives zero otherwise. -/
theorem prod_omitFactors (t : Finset ℕ) (ht : ∀ p ∈ t, Nat.Prime p) (q : ℕ)
    (x : ℕ → ℝ) : (∏ p ∈ t, -omitFactors q x p) =
      if (∏ p ∈ t, p).Coprime q then ∏ p ∈ t, -x p else 0 := by
  split
  · next h =>
      exact prod_congr rfl fun p hp => by
        simp [omitFactors, (ht p hp).coprime_iff_not_dvd.mp
          (Nat.coprime_prod_left_iff.mp h p hp)]
  · next h =>
      replace h := mt Nat.coprime_prod_left_iff.mpr h
      push Not at h
      obtain ⟨p, hp, hn⟩ := h
      have he := not_not.mp (mt (ht p hp).coprime_iff_not_dvd.mpr hn)
      exact prod_eq_zero hp (by simp [omitFactors, he])

/-- For `r ≥ 0`, with reciprocal weights set to zero at divisors of `q`, the upper polynomial at
any `K` is at most `majorant massConstant` times the product of complements over primes up to
`exp r` with those weights. -/
theorem upper_model (hr : 0 ≤ r) (K q : ℕ) :
    upper (blocks r) K (omitFactors q recip) ≤
      majorant massConstant * density (primes r) (omitFactors q recip) := by
  have hm (i) (p) (hp : p ∈ blocks r i) :
      omitFactors q recip p ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    unfold omitFactors; split
    · simp
    · exact recip_bounds (block_prime i hp)
  have hc (i) : ∑ p ∈ blocks r i, omitFactors q recip p ≤ massConstant := by
    refine le_trans (sum_le_sum fun p hp => ?_) (block_mass hr i)
    unfold omitFactors; split
    · exact (recip_bounds (block_prime i hp)).1
    · exact le_rfl
  simpa only [blocks_union hr] using (model_bounds _ K (blocks_disjoint hr) hm hc).1

/-- For `r ≥ 0` and reciprocal weights, the remainder at `K` is at most
`loss massConstant * (1/4)^K` times the product of complements over primes up to `exp r`. -/
theorem remainder_model (hr : 0 ≤ r) (K : ℕ) :
    remainder (blocks r) K recip ≤
      loss massConstant * (1 / 4) ^ K * density (primes r) recip := by
  simpa only [blocks_union hr] using (model_bounds _ K (x := recip) (blocks_disjoint hr)
    (fun i _ hp => recip_bounds (block_prime i hp)) (block_mass hr)).2

end MetaMathlibExt.SemigroupPrimes
