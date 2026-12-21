/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Probability.GeometricSumTail

/-!
# Tests for tail bounds of sums of geometric and exponential variables

* `n` independent geometric numbers of trials with success probability `p`:
  `P(∑ᵢ (Gᵢ + 1) ≥ λ n / p) ≤ exp (-n (λ - 1 - log λ))`.
* The coupon collector with `n` coupons, modelled as a sum of independent geometric waits: the
  `i`-th waiting time is geometric with success probability `(n - i) / n`, the mean of the total is
  `n H_n` with `H_n = ∑_{k ≤ n} 1 / k`, and `P(T ≥ λ n H_n) ≤ exp (-H_n (λ - 1 - log λ))`.
* `n` independent exponential variables of rate `r`:
  `P(∑ᵢ Yᵢ ≥ λ n / r) ≤ exp (-n (λ - 1 - log λ))`.
-/

open MeasureTheory ProbabilityTheory Real Cslib.Probability

namespace CSLibExtTest.Probability.GeometricSumTail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

-- Test section: `n` independent geometric numbers of trials with the same success probability.
example {n : ℕ} (G : Fin n → Ω → ℕ) (hG : ∀ i, Measurable (G i)) (hind : iIndepFun G μ)
    {p : unitInterval} (hp : p ≠ 0) (hlaw : ∀ i, μ.map (G i) = geometricMeasure p)
    {lam : ℝ} (hlam : 1 ≤ lam) :
    μ.real {ω | lam * (n / p) ≤ ∑ i, ((G i ω : ℝ) + 1)} ≤ exp (-(n * (lam - 1 - log lam))) := by
  have hp0 : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 fun h => hp (Subtype.ext h.symm)
  have h := (measureReal_sum_ge_le_exp_geometric_exponential (μ := μ) (ι := Fin n) hp0
    hlam).1 (p := fun _ => p) hind hG hlaw fun _ => le_rfl
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  convert h using 3
  · rw [div_eq_mul_inv]
  · field_simp

-- Test section: the coupon collector, as a sum of independent geometric waits. The mean
-- `∑ᵢ n / (n - i)` of the total waiting time is `n H_n`.
private theorem sum_inv_coupon (n : ℕ) :
    ∑ i : Fin n, (((n : ℝ) - i) / n)⁻¹ = n * ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (((n : ℝ) - i) / n)⁻¹) n,
    ← Finset.sum_range_reflect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < n := Finset.mem_range.mp hk
  have hc : ((n - 1 - k : ℕ) : ℝ) = n - 1 - k := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hc, show (n : ℝ) - (n - 1 - k) = k + 1 by ring, inv_div, div_eq_mul_inv]

example {n : ℕ} (hn : 0 < n) (G : Fin n → Ω → ℕ) (hG : ∀ i, Measurable (G i))
    (hind : iIndepFun G μ) (p : Fin n → unitInterval) (hp : ∀ i, (p i : ℝ) = (n - i) / n)
    (hlaw : ∀ i, μ.map (G i) = geometricMeasure (p i)) {lam : ℝ} (hlam : 1 ≤ lam) :
    μ.real {ω | lam * (n * ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹) ≤ ∑ i, ((G i ω : ℝ) + 1)} ≤
      exp (-((∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹) * (lam - 1 - log lam))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : ∀ i : Fin n, 1 / (n : ℝ) ≤ p i := fun i => by
    rw [hp i]
    gcongr
    have : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    linarith
  have h := (measureReal_sum_ge_le_exp_geometric_exponential (μ := μ) (one_div_pos.mpr hn')
    hlam).1 hind hG hlaw hq
  simp only [hp, sum_inv_coupon n] at h
  convert h using 3
  field_simp

-- Test section: `n` independent exponential variables with the same rate.
example {n : ℕ} (Y : Fin n → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    {r : ℝ} (hr : 0 < r) (hlaw : ∀ i, μ.map (Y i) = expMeasure r) {lam : ℝ} (hlam : 1 ≤ lam) :
    μ.real {ω | lam * (n / r) ≤ ∑ i, Y i ω} ≤ exp (-(n * (lam - 1 - log lam))) := by
  have h := (measureReal_sum_ge_le_exp_geometric_exponential (μ := μ) (ι := Fin n) hr
    hlam).2 (r := fun _ => r) hind hY hlaw fun _ => le_rfl
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  convert h using 3
  · rw [div_eq_mul_inv]
  · field_simp

end CSLibExtTest.Probability.GeometricSumTail
