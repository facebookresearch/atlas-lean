/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.PrimePowerEnvelope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Prime.Int

/-!
# Finite logarithmic sums for powers of a prime

Group the von Mangoldt terms by their underlying primes. For a base `p ≥ 2`
the first `a` terms of the logarithmic series dominate the logarithm of the
geometric sum of reciprocal powers through exponent `a`, with a gap
bounded by twice the next power of `1/p`.
-/

namespace MetaMathlibExt.Robin

/-- First `a` terms of the power series for `-log(1-1/p)` when `p ≥ 2`. -/
@[expose] public noncomputable def primePrefix (p a : ℕ) : ℝ :=
  ∑ j ∈ Finset.range a, ((p : ℝ)⁻¹) ^ (j + 1) / (j + 1 : ℝ)

/-- Difference `log(1-p^(-a-1)) - log(1-1/p)`. For prime `p` this is the
logarithm of the divisor sum of `p^a` divided by `p^a`, with the ratio taken
before the logarithm. -/
@[expose] public noncomputable def primeGain (p a : ℕ) : ℝ :=
  Real.log (1 - ((p : ℝ)⁻¹) ^ (a + 1)) - Real.log (1 - (p : ℝ)⁻¹)

/-- For a base at least two the reciprocal is positive and at most one half. -/
public theorem prime_reciprocal {p : ℕ} (hp : 2 ≤ p) :
    0 < (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ ≤ 1 / 2 := by
  have h : 2 ≤ (p : ℝ) := by exact_mod_cast hp
  rw [one_div]
  exact ⟨by positivity, (inv_le_inv₀ (by positivity) (by norm_num)).mpr h⟩

/-- At any base `p ≥ 2` the finite prefix is bounded by the sum of the logarithmic series. -/
public theorem primePrefix_le {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    primePrefix p a ≤ -Real.log (1 - (p : ℝ)⁻¹) := by
  obtain ⟨h, h'⟩ := prime_reciprocal hp
  exact sum_le_hasSum _ (fun _ _ => by positivity)
    (Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos h]; linarith))

/-- For a base at least two and a nonempty prefix, the logarithmic series
remainder is bounded by half the corresponding geometric tail. -/
public theorem primePrefix_tail {p a : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) :
    -Real.log (1 - (p : ℝ)⁻¹) - primePrefix p a ≤
      ((p : ℝ)⁻¹) ^ (a + 1) * (1 - (p : ℝ)⁻¹)⁻¹ / 2 := by
  obtain ⟨h, h'⟩ := prime_reciprocal hp
  have ht : (p : ℝ)⁻¹ < 1 := by linarith
  have hs := (hasSum_nat_add_iff' a).mpr
    (Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_pos h]))
  have hg := ((hasSum_geometric_of_lt_one h.le ht).mul_left
    (((p : ℝ)⁻¹) ^ (a + 1))).div_const 2
  refine hasSum_le (fun j => ?_) hs hg
  · rw [← pow_add, show j + a + 1 = a + 1 + j by omega]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by exact_mod_cast (show 2 ≤ j + a + 1 by omega))

/-- For `p ≥ 2` the prefix of length `a` dominates the logarithm of
`1 + 1/p + ⋯ + 1/p^a`, with gap at most `2/p^(a+1)`. -/
public theorem primePrefix_gap {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    0 ≤ primePrefix p a - primeGain p a ∧
      primePrefix p a - primeGain p a ≤ 2 * ((p : ℝ)⁻¹) ^ (a + 1) := by
  obtain ⟨h, h'⟩ := prime_reciprocal hp
  set z := ((p : ℝ)⁻¹) ^ (a + 1)
  have hl : 0 < z := by unfold z; positivity
  have hu : z ≤ 1 / 2 :=
    (pow_le_of_le_one h.le (by linarith : (p : ℝ)⁻¹ ≤ 1)
      (Nat.succ_ne_zero a)).trans h'
  have hz : 0 < 1 - z := by linarith
  unfold primeGain
  constructor
  · by_cases ha : a = 0
    · simp [ha, primePrefix]
    have ht := primePrefix_tail hp (show 1 ≤ a by omega)
    have hi : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    linarith [mul_le_mul_of_nonneg_left hi hl.le, Real.log_le_sub_one_of_pos hz]
  · have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
    rw [Real.log_inv] at hi
    have hi' : (1 - z)⁻¹ ≤ 1 + 2 * z := by
      rw [← one_div, div_le_iff₀ hz]
      nlinarith
    linarith [primePrefix_le hp a]

/-- Grouping the prime-power sum by base prime gives the prefix ending at the
largest exponent with `p^a ≤ x` for each prime `p ≤ x`. -/
public theorem primePowerSum_eq (x : ℝ) :
    primePowerSum x = ∑ p ∈ Nat.primesLE ⌊x⌋₊, primePrefix p (Nat.log p ⌊x⌋₊) := by
  let N := ⌊x⌋₊
  let f := fun n : ℕ => ArithmeticFunction.vonMangoldt n * price n
  have he : primePowerSum x = ∑ n ∈ Finset.Ioc 0 N with IsPrimePow n, f n := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hn' => ?_
    have hnp : ¬IsPrimePow n := fun h => hn' (Finset.mem_filter.mpr ⟨hn, h⟩)
    simp [f, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp]
  let g := fun a : (Σ _ : ℕ, ℕ) => ((a.1 : ℝ)⁻¹) ^ (a.2 + 1) / (a.2 + 1 : ℝ)
  rw [he]
  symm
  change (∑ p ∈ Nat.primesLE N, ∑ j ∈ Finset.range (Nat.log p N), g ⟨p, j⟩) = _
  rw [← Finset.sum_sigma]
  refine Finset.sum_bij (fun a _ => a.1 ^ (a.2 + 1)) ?_ ?_ ?_ ?_
  · rintro ⟨p, j⟩ h
    obtain ⟨hp, hj⟩ := Finset.mem_sigma.mp h
    obtain ⟨hpN, hp⟩ : p ≤ N ∧ p.Prime := Nat.mem_primesLE.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨pow_pos hp.pos _,
      Nat.pow_le_of_le_log (Nat.ne_of_gt (hp.pos.trans_le hpN)) (Finset.mem_range.mp hj)⟩,
      (isPrimePow_nat_iff _).mpr ⟨p, j + 1, hp, Nat.succ_pos _, rfl⟩⟩
  · rintro ⟨p, i⟩ hi ⟨q, j⟩ hj h
    have hp : p.Prime := Nat.prime_of_mem_primesLE (Finset.mem_sigma.mp hi).1
    have hq : q.Prime := Nat.prime_of_mem_primesLE (Finset.mem_sigma.mp hj).1
    obtain ⟨rfl, h'⟩ := Nat.Prime.pow_inj' hp hq (Nat.succ_ne_zero i) (Nat.succ_ne_zero j) h
    rw [Nat.succ.inj h']
  · intro n hn
    obtain ⟨hn, hpow⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn0, hnN⟩ := Finset.mem_Ioc.mp hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpow
    have hpN := (Nat.le_of_dvd hn0 (dvd_pow_self p hk.ne')).trans hnN
    refine ⟨⟨p, k - 1⟩, Finset.mem_sigma.mpr ⟨Nat.mem_primesLE.mpr ⟨hpN, hp⟩,
      Finset.mem_range.mpr ?_⟩, by dsimp; rw [Nat.sub_add_cancel hk]⟩
    have := Nat.le_log_of_pow_le hp.one_lt hnN
    change k - 1 < Nat.log p N
    omega
  · rintro ⟨p, j⟩ h
    have hp : p.Prime := Nat.prime_of_mem_primesLE (Finset.mem_sigma.mp h).1
    have hl := Real.log_pos (show 1 < (p : ℝ) by exact_mod_cast hp.one_lt)
    dsimp only [f, g, price]
    rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero j),
      ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow, inv_pow]
    push_cast
    field_simp

end MetaMathlibExt.Robin
