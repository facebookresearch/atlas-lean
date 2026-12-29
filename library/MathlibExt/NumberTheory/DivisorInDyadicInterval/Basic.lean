/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Data.Set.Density
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import MathlibExt.Data.Finset.PeriodicCount
import MathlibExt.NumberTheory.ExactlyOneDivisorDensity
import MathlibExt.NumberTheory.DuffinSchaeffer.Overlap.Mertens

/-!
# Periodic divisor tests and logarithmic divisor intervals

The divisor tests defining `withDivisorIn n` are periodic. The length `L(a)` is the measure
of the union of the intervals `[log d − log 2, log d)` over divisors `d` of `a`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DivisorInDyadicIntervalErdosProblem446Wanted

open Asymptotics

/-- The integers with a divisor in `(n, 2n)`. -/
def withDivisorIn (n : ℕ) : Set ℕ :=
  {m | ∃ d ∈ Finset.Ioo n (2 * n), d ∣ m}

/-- Ford's exponent `α = 1 - (1 + log log 2) / log 2 = 0.086…`. -/
noncomputable def fordExponent : ℝ :=
  1 - (1 + Real.log (Real.log 2)) / Real.log 2

/-- Erdős Problem 446, first question (growth rate of `δ(n)`): the density `δ(n)` of the integers
with a divisor in `(n, 2n)` exists and `δ(n) ≍ (log n)^(-α) (log log n)^(-3/2)`. -/
def dyadicDivisorDensityGrowth : Prop :=
  ∃ δ : ℕ → ℝ, (∀ n, (withDivisorIn n).HasDensity (δ n)) ∧
    δ =Θ[Filter.atTop] fun n : ℕ =>
      1 / (Real.log n ^ fordExponent * Real.log (Real.log n) ^ (3 / 2 : ℝ))

end MathlibExt.NumberTheory.DivisorInDyadicIntervalErdosProblem446Wanted

end

namespace MathlibExt.NumberTheory.DivisorInDyadicInterval

open Finset Filter Asymptotics
open scoped Topology
open DivisorInDyadicIntervalErdosProblem446Wanted

/-- A common period of the divisor tests `d ∣ m` for `d ∈ (n, 2n)`. -/
@[expose] public def dyadicPeriod (n : ℕ) : ℕ := ∏ d ∈ Ioo n (2 * n), d

private theorem dyadicPeriod_pos (n : ℕ) : 0 < dyadicPeriod n :=
  prod_pos fun _ hd ↦ (Nat.zero_le n).trans_lt (mem_Ioo.mp hd).1

open scoped Classical in
/-- The density of `withDivisorIn n`, computed over one period. -/
@[expose] public noncomputable def dyadicDensity (n : ℕ) : ℝ :=
  (((range (dyadicPeriod n)).filter (· ∈ withDivisorIn n)).card : ℝ) / dyadicPeriod n

private theorem mem_withDivisorIn_mod (n m : ℕ) :
    m % dyadicPeriod n ∈ withDivisorIn n ↔ m ∈ withDivisorIn n := by
  have key : ∀ d ∈ Ioo n (2 * n), (d ∣ m % dyadicPeriod n ↔ d ∣ m) := fun d hd ↦
    (Nat.dvd_mod_iff (dvd_prod_of_mem _ hd))
  exact ⟨fun ⟨d, hd, h⟩ ↦ ⟨d, hd, (key d hd).1 h⟩, fun ⟨d, hd, h⟩ ↦ ⟨d, hd, (key d hd).2 h⟩⟩

/-- The integers with a divisor in `(n, 2n)` have natural density `dyadicDensity n`. -/
public theorem hasDensity_withDivisorIn (n : ℕ) :
    (withDivisorIn n).HasDensity (dyadicDensity n) := by
  classical
  rw [Set.hasDensity_nat_iff]
  have h : Tendsto (fun N : ℕ ↦
      (((range N).filter (fun x ↦ 0 < x ∧ x ∈ withDivisorIn n)).card : ℝ) / N) atTop
      (𝓝 (dyadicDensity n)) :=
    ExactlyOneDivisorDensity.tendsto_count_below_pos_div (P := (· ∈ withDivisorIn n))
      (dyadicPeriod_pos n) (mem_withDivisorIn_mod n)
  have herr := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have h' : Tendsto (fun N : ℕ ↦
      (((range N).filter (fun x ↦ 0 < x ∧ x ∈ withDivisorIn n)).card : ℝ) / N + 1 / N) atTop
      (𝓝 (dyadicDensity n)) := by
    simpa only [add_zero] using h.add herr
  have hcard (N : ℕ) : ((withDivisorIn n ∩ Set.Iio N).ncard : ℝ) =
      ((range N).filter (· ∈ withDivisorIn n)).card := by
    rw [← Set.ncard_coe_finset]
    congr 2
    ext x
    simp [and_comm]
  have hlo (N : ℕ) : (((range N).filter (fun x ↦ 0 < x ∧ x ∈ withDivisorIn n)).card : ℝ) ≤
      ((range N).filter (· ∈ withDivisorIn n)).card := by
    exact_mod_cast card_le_card fun x ↦ by simp only [mem_filter]; tauto
  have hhi (N : ℕ) : (((range N).filter (· ∈ withDivisorIn n)).card : ℝ) ≤
      ((range N).filter (fun x ↦ 0 < x ∧ x ∈ withDivisorIn n)).card + 1 := by
    have hs : (range N).filter (· ∈ withDivisorIn n) ⊆
        insert 0 ((range N).filter (fun x ↦ 0 < x ∧ x ∈ withDivisorIn n)) := by
      intro x hx
      simp only [mem_filter, mem_insert] at hx ⊢
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · exact Or.inl h0
      · exact Or.inr ⟨hx.1, h0, hx.2⟩
    exact_mod_cast (card_le_card hs).trans (card_insert_le _ _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h h' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    rw [hcard]
    exact div_le_div_of_nonneg_right (hlo N) (Nat.cast_nonneg N)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    rw [hcard, ← add_div]
    exact div_le_div_of_nonneg_right (hhi N) (Nat.cast_nonneg N)

open scoped Classical in
/-- The proportion of the integers in `[0, N)` with a divisor in `(n, 2n)` tends to
`dyadicDensity n`. -/
public theorem tendsto_card_withDivisorIn (n : ℕ) :
    Tendsto (fun N : ℕ ↦ (((range N).filter (· ∈ withDivisorIn n)).card : ℝ) / N) atTop
      (𝓝 (dyadicDensity n)) := by
  have h := hasDensity_withDivisorIn n
  rw [Set.hasDensity_nat_iff] at h
  refine h.congr fun N ↦ ?_
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 2
  ext x
  simp [and_comm]

/-- Ford's order of magnitude `(log n)^(-α) (log log n)^(-3/2)`. -/
@[expose] public noncomputable def fordBound (n : ℕ) : ℝ :=
  1 / (Real.log n ^ fordExponent * Real.log (Real.log n) ^ (3 / 2 : ℝ))

/-- Ford's order of magnitude is positive for `n ≥ 16`, where `log log n > 0`. -/
public theorem fordBound_pos {n : ℕ} (hn : 16 ≤ n) : 0 < fordBound n := by
  have h1 : 1 < Real.log n := by
    have h16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact lt_of_lt_of_le (lt_trans Real.exp_one_lt_three (by norm_num)) h16
  have h2 : 0 < Real.log (Real.log n) := Real.log_pos h1
  unfold fordBound
  exact div_pos one_pos
    (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos h2 _))

/-- The density `dyadicDensity n` is nonnegative. -/
public theorem dyadicDensity_nonneg (n : ℕ) : 0 ≤ dyadicDensity n := by
  unfold dyadicDensity
  positivity

/-! ### Ford's set `ℒ(a)` and its measure `L(a)` -/

/-- Ford's set `ℒ(a)` for a positive integer `a`: the real numbers `σ` such that `a` has a divisor
`d` with `σ < log d ≤ σ + log 2`, i.e. a divisor in `(e^σ, 2e^σ]`. For `a = 0` the set is empty. -/
@[expose] public noncomputable def fordSet (a : ℕ) : Set ℝ :=
  ⋃ d ∈ a.divisors, Set.Ico (Real.log d - Real.log 2) (Real.log d)

/-- Ford's `L(a)`: the Lebesgue measure of `ℒ(a)`. -/
@[expose] public noncomputable def fordMeasure (a : ℕ) : ℝ :=
  (MeasureTheory.volume (fordSet a)).toReal

/-- `ℒ(a)` lies in the interval `[-log 2, log a)`. -/
public theorem fordSet_subset (a : ℕ) :
    fordSet a ⊆ Set.Ico (-Real.log 2) (Real.log a) := by
  intro σ hσ
  simp only [fordSet, Set.mem_iUnion, Set.mem_Ico] at hσ
  obtain ⟨d, hd, h1, h2⟩ := hσ
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have hda : (d : ℝ) ≤ a := by exact_mod_cast Nat.divisor_le hd
  have hl0 : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hla : Real.log d ≤ Real.log a := Real.log_le_log (by linarith) hda
  exact ⟨by linarith, by linarith⟩

/-- `ℒ(a)` has finite Lebesgue measure. -/
public theorem volume_fordSet_lt_top (a : ℕ) : MeasureTheory.volume (fordSet a) < ⊤ := by
  refine lt_of_le_of_lt (MeasureTheory.measure_biUnion_finset_le _ _) ?_
  refine ENNReal.sum_lt_top.mpr fun d _ ↦ ?_
  simp

/-- `L(a)` is nonnegative. -/
public theorem fordMeasure_nonneg (a : ℕ) : 0 ≤ fordMeasure a := ENNReal.toReal_nonneg

/-- `L(a) ≤ τ(a) log 2`, since `ℒ(a)` is a union of `τ(a)` intervals of length `log 2`. -/
public theorem fordMeasure_le_card_mul_log_two (a : ℕ) :
    fordMeasure a ≤ a.divisors.card * Real.log 2 := by
  have h := MeasureTheory.measure_biUnion_finset_le (μ := MeasureTheory.volume) a.divisors
    (fun d ↦ Set.Ico (Real.log d - Real.log 2) (Real.log d))
  simp only [Real.volume_Ico, sub_sub_cancel] at h
  rw [Finset.sum_const, nsmul_eq_mul] at h
  have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
  unfold fordMeasure fordSet
  calc (MeasureTheory.volume _).toReal ≤ ((a.divisors.card : ENNReal) *
        ENNReal.ofReal (Real.log 2)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) h
    _ = a.divisors.card * Real.log 2 := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h2]; simp

/-- `L(a) ≤ log a + log 2` for `a ≠ 0`. -/
public theorem fordMeasure_le_log {a : ℕ} (ha : a ≠ 0) :
    fordMeasure a ≤ Real.log a + Real.log 2 := by
  have h := MeasureTheory.measure_mono (μ := MeasureTheory.volume) (fordSet_subset a)
  rw [Real.volume_Ico] at h
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha
  have h0 : 0 ≤ Real.log a := Real.log_nonneg h1
  unfold fordMeasure
  calc (MeasureTheory.volume (fordSet a)).toReal ≤
        (ENNReal.ofReal (Real.log a - -Real.log 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = Real.log a + Real.log 2 := by
        rw [ENNReal.toReal_ofReal (by linarith [Real.log_nonneg (one_le_two (α := ℝ))])]; ring

/-! ### Smooth parts -/

/- Every `m ≠ 0` is a product `a * r` of a `p`-smooth `a` and an `r` with no prime factor below
`p`. -/
private theorem exists_smooth_mul_rough (p m : ℕ) (hm : m ≠ 0) :
    ∃ a r : ℕ, m = a * r ∧ a ∈ Nat.smoothNumbers p ∧ ∀ q, q.Prime → q ∣ r → p ≤ q := by
  classical
  set f := m.factorization.filter (· < p) with hf
  set g := m.factorization.filter (fun q ↦ ¬ q < p) with hg
  have hfp : ∀ q ∈ f.support, q.Prime := fun q hq ↦ by
    rw [hf, Finsupp.support_filter, Finset.mem_filter] at hq
    exact Nat.prime_of_mem_primeFactors hq.1
  have hgp : ∀ q ∈ g.support, q.Prime := fun q hq ↦ by
    rw [hg, Finsupp.support_filter, Finset.mem_filter] at hq
    exact Nat.prime_of_mem_primeFactors hq.1
  have hf0 : f.prod (· ^ ·) ≠ 0 := by
    rw [Finsupp.prod]; exact Finset.prod_ne_zero_iff.mpr fun q hq ↦ pow_ne_zero _ (hfp q hq).ne_zero
  have hg0 : g.prod (· ^ ·) ≠ 0 := by
    rw [Finsupp.prod]; exact Finset.prod_ne_zero_iff.mpr fun q hq ↦ pow_ne_zero _ (hgp q hq).ne_zero
  refine ⟨f.prod (· ^ ·), g.prod (· ^ ·), ?_, ?_, ?_⟩
  · rw [hf, hg, Finsupp.prod_filter_mul_prod_filter_not, Nat.prod_factorization_pow_eq_self hm]
  · rw [Nat.mem_smoothNumbers']
    intro q hq hqd
    have h1 := hq.factorization_pos_of_dvd hf0 hqd
    rw [Nat.factorization_prod_pow_eq_self hfp] at h1
    have h2 : q ∈ f.support := Finsupp.mem_support_iff.mpr h1.ne'
    rw [hf, Finsupp.support_filter, Finset.mem_filter] at h2
    exact h2.2
  · intro q hq hqd
    have h1 := hq.factorization_pos_of_dvd hg0 hqd
    rw [Nat.factorization_prod_pow_eq_self hgp] at h1
    have h2 : q ∈ g.support := Finsupp.mem_support_iff.mpr h1.ne'
    rw [hg, Finsupp.support_filter, Finset.mem_filter] at h2
    exact not_lt.mp h2.2

/-- A `p`-smooth divisor of `a * r`, where `r` has no prime factor below `p`, divides `a`. -/
public theorem dvd_of_smooth_dvd_mul {p a r d : ℕ} (hd : d ∈ Nat.smoothNumbers p)
    (hr : ∀ q, q.Prime → q ∣ r → p ≤ q) (h : d ∣ a * r) : d ∣ a := by
  refine (Nat.Coprime.dvd_of_dvd_mul_right ?_ h)
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.Coprime]
  refine Nat.coprime_of_dvd fun q hq hqd hqr ↦ ?_
  exact absurd (hr q hq hqr) (not_le.mpr ((Nat.mem_smoothNumbers'.mp hd) q hq hqd))

/-! ### The weights `∏_{q < t} (1 - 1/q)` and the exact formula over smooth parts -/

/-- `∏_{q < t} (1 - 1/q)` over the primes `q < t`. -/
@[expose] public noncomputable def primeProdBelow (t : ℕ) : ℝ :=
  ∏ q ∈ Nat.primesBelow t, (1 - (q : ℝ)⁻¹)

/-- The product of the primes below `p`. -/
@[expose] public def primorialBelow (p : ℕ) : ℕ := ∏ q ∈ Nat.primesBelow p, q

/-- The product of the primes below `p` is positive. This is a corollary of Mathlib's
`primorial_pos`: by `Nat.primesBelow_eq_primesLE_sub_one` and `primorial_eq_prod_primesLE`, the
product is the primorial of `p - 1`. -/
public theorem primorialBelow_pos (p : ℕ) : 0 < primorialBelow p := by
  rw [primorialBelow, Nat.primesBelow_eq_primesLE_sub_one, ← primorial_eq_prod_primesLE]
  exact primorial_pos (p - 1)

/-- `r` is coprime to the product of the primes below `p` exactly when it has no prime factor
below `p`. This is a corollary of Mathlib's `Nat.coprime_prod_left_iff`, with
`Nat.mem_primesBelow` and `Nat.Prime.coprime_iff_not_dvd` for the single primes. -/
public theorem coprime_primorialBelow_iff {p r : ℕ} :
    Nat.Coprime (primorialBelow p) r ↔ ∀ q, q.Prime → q ∣ r → p ≤ q := by
  rw [primorialBelow, Nat.coprime_prod_left_iff]
  refine forall_congr' fun q ↦ ?_
  rw [Nat.mem_primesBelow, and_comm, and_imp]
  refine forall_congr' fun hq ↦ ?_
  rw [hq.coprime_iff_not_dvd, ← not_lt, imp_not_comm]

private theorem card_coprime_le (P X : ℕ) (hP : 0 < P) :
    (((range X).filter (Nat.Coprime P)).card : ℝ) ≤ X * ((P.totient : ℝ) / P) + P.totient := by
  have hX : X ≤ (X / P + 1) * P := by
    have := Nat.lt_div_mul_add (a := X) hP
    rw [add_mul, one_mul]; omega
  have h1 : ((range X).filter (Nat.Coprime P)).card ≤
      ((range ((X / P + 1) * P)).filter (Nat.Coprime P)).card :=
    card_le_card (filter_subset_filter _ (range_subset_range.mpr hX))
  rw [Finset.card_filter_periodic P (X / P + 1) hP _ (fun x ↦ by
    rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm P (x % P), ← Nat.gcd_rec])] at h1
  have h2 : ((range P).filter (Nat.Coprime P)).card = P.totient := rfl
  rw [h2] at h1
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have h3 : ((X / P : ℕ) : ℝ) ≤ (X : ℝ) / P := Nat.cast_div_le
  have h4 : (((range X).filter (Nat.Coprime P)).card : ℝ) ≤ ((X / P : ℕ) + 1) * P.totient := by
    exact_mod_cast h1
  calc _ ≤ ((X / P : ℕ) + 1) * (P.totient : ℝ) := h4
    _ ≤ ((X : ℝ) / P + 1) * P.totient := by gcongr
    _ = X * ((P.totient : ℝ) / P) + P.totient := by ring

/-- Euler's totient of the product `P` of the primes below `p` is `P ∏ (1 - 1/q)`, the product over
the same primes `q`. -/
public theorem totient_primorialBelow (p : ℕ) :
    ((primorialBelow p).totient : ℝ) = primorialBelow p * primeProdBelow p := by
  have h := Nat.totient_eq_mul_prod_factors (primorialBelow p)
  have hf : (primorialBelow p).primeFactors = Nat.primesBelow p :=
    Nat.primeFactors_prod fun _ hq ↦ Nat.prime_of_mem_primesBelow hq
  rw [hf] at h
  unfold primeProdBelow
  have h' := congrArg (fun x : ℚ ↦ (x : ℝ)) h
  push_cast at h'
  exact h'

/-- The product `∏ (1 - 1/q)` over the primes `q < p` is positive. -/
public theorem primeProdBelow_pos (p : ℕ) : 0 < primeProdBelow p :=
  Finset.prod_pos fun q hq ↦ by
    have : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primesBelow hq).two_le
    have : (q : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith

/-- The product `∏ (1 - 1/q)` over the primes `q < p` is at most `1`. -/
public theorem primeProdBelow_le_one (p : ℕ) : primeProdBelow p ≤ 1 := by
  refine Finset.prod_le_one₀ (fun q hq ↦ ?_) (fun q hq ↦ ?_)
  · have : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primesBelow hq).two_le
    have : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  · have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
    linarith

/- `n ↦ 1/n` as a multiplicative map. -/
private noncomputable def invHom : ℕ →* ℝ :=
  invMonoidHom.comp (Nat.castRingHom ℝ).toMonoidHom

/-- The sum of `1/a` over the `p`-smooth `a` is `∏ (1 - 1/q)⁻¹`, the product over the primes
`q < p`. -/
public theorem hasSum_inv_smoothNumbers (p : ℕ) :
    HasSum (fun a : Nat.smoothNumbers p ↦ ((a : ℕ) : ℝ)⁻¹) (primeProdBelow p)⁻¹ := by
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := invHom) (fun {q} hq ↦ by
      change ‖((q : ℕ) : ℝ)⁻¹‖ < 1
      rw [norm_inv, Real.norm_natCast]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)) p).2
  unfold primeProdBelow
  rw [← Finset.prod_inv_distrib]
  exact h

/-- The reciprocals of the `p`-smooth numbers are summable. -/
public theorem summable_inv_smoothNumbers (p : ℕ) :
    Summable (fun a : Nat.smoothNumbers p ↦ ((a : ℕ) : ℝ)⁻¹) :=
  (hasSum_inv_smoothNumbers p).summable

open scoped Classical in
/- Counting `0 < m < N` of the form `a p^j r` with `a` a `p`-smooth number satisfying `C` and `r`
free of primes below `p`: at most `N p^{-j} ∏_{q<p}(1-1/q) ∑_{a, C a} 1/a` plus an error bounded
by the number of `p`-smooth `a ≤ N`. -/
private theorem card_smooth_mul_le (p j N : ℕ) (hp : p.Prime) (C : ℕ → Prop) :
    (((range N).filter (fun m ↦ 0 < m ∧ ∃ a r, m = a * p ^ j * r ∧ a ∈ Nat.smoothNumbers p ∧
        C a ∧ Nat.Coprime (primorialBelow p) r)).card : ℝ) ≤
      N * (((p : ℝ) ^ j)⁻¹ * primeProdBelow p *
        ∑' a : Nat.smoothNumbers p, if C a then ((a : ℕ) : ℝ)⁻¹ else 0) +
      (1 + (primorialBelow p).totient) * (Nat.smoothNumbersUpTo N p).card := by
  set P := primorialBelow p with hPdef
  set W := primeProdBelow p with hWdef
  set F := (Nat.smoothNumbersUpTo N p).filter C with hF
  set g : ℕ → Finset ℕ := fun a ↦
    ((range (N / (a * p ^ j) + 1)).filter (Nat.Coprime P)).image (fun r ↦ a * p ^ j * r) with hg
  have hp0 : p ^ j ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hsub : (range N).filter (fun m ↦ 0 < m ∧ ∃ a r, m = a * p ^ j * r ∧
      a ∈ Nat.smoothNumbers p ∧ C a ∧ Nat.Coprime P r) ⊆ F.biUnion g := by
    intro m hm
    simp only [mem_filter, mem_range] at hm
    obtain ⟨hmN, hm0, a, r, rfl, ha, hCa, hr⟩ := hm
    have ha0 : a ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers ha
    have hr0 : r ≠ 0 := by rintro rfl; simp at hm0
    rw [mem_biUnion]
    refine ⟨a, ?_, ?_⟩
    · rw [hF, mem_filter, Nat.mem_smoothNumbersUpTo]
      refine ⟨⟨?_, ha⟩, hCa⟩
      have : a ≤ a * p ^ j * r :=
        Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hr0) |>.trans' (Nat.le_mul_of_pos_right _
          (Nat.pos_of_ne_zero hp0))
      omega
    · rw [hg, mem_image]
      refine ⟨r, ?_, rfl⟩
      rw [mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le
        (Nat.pos_of_ne_zero (mul_ne_zero ha0 hp0))]
      exact ⟨by rw [mul_comm]; omega, hr⟩
  have hP0 : (primorialBelow p : ℝ) ≠ 0 := by exact_mod_cast (primorialBelow_pos p).ne'
  have hW : ((P.totient : ℝ) / P) = W := by
    rw [hPdef, totient_primorialBelow, hWdef]; field_simp
  have hW1 : W ≤ 1 := primeProdBelow_le_one p
  have hW0 : 0 ≤ W := (primeProdBelow_pos p).le
  have hga (a : ℕ) (ha : a ∈ F) :
      ((g a).card : ℝ) ≤ N * (((p : ℝ) ^ j)⁻¹ * W * ((a : ℝ))⁻¹) + (1 + P.totient) := by
    have ha0 : a ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers
      (Nat.mem_smoothNumbersUpTo.mp (mem_filter.mp ha).1).2
    have h1 : ((g a).card : ℝ) ≤ (((range (N / (a * p ^ j) + 1)).filter (Nat.Coprime P)).card) := by
      exact_mod_cast card_image_le
    have h2 := card_coprime_le P (N / (a * p ^ j) + 1) (primorialBelow_pos p)
    rw [hW] at h2
    have h3 : ((N / (a * p ^ j) : ℕ) : ℝ) ≤ (N : ℝ) / (a * p ^ j) := by
      have := Nat.cast_div_le (α := ℝ) (m := N) (n := a * p ^ j)
      push_cast at this
      exact this
    have hap : (0 : ℝ) < a * p ^ j := by
      have : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha0
      have : (0 : ℝ) < (p : ℝ) ^ j := by exact_mod_cast Nat.pos_of_ne_zero hp0
      positivity
    have h4 : (((N / (a * p ^ j) + 1 : ℕ)) : ℝ) * W ≤
        N * (((p : ℝ) ^ j)⁻¹ * W * (a : ℝ)⁻¹) + 1 := by
      push_cast
      calc ((N / (a * p ^ j) : ℕ) + 1 : ℝ) * W ≤ ((N : ℝ) / (a * p ^ j) + 1) * W := by gcongr
        _ = N * (((p : ℝ) ^ j)⁻¹ * W * (a : ℝ)⁻¹) + W := by field_simp
        _ ≤ _ := by linarith
    linarith
  have hsum : ∑ a ∈ F, (a : ℝ)⁻¹ ≤
      ∑' a : Nat.smoothNumbers p, if C a then ((a : ℕ) : ℝ)⁻¹ else 0 := by
    have hsm : Summable (fun a : Nat.smoothNumbers p ↦
        if C a then ((a : ℕ) : ℝ)⁻¹ else 0) :=
      (summable_inv_smoothNumbers p).of_nonneg_of_le (fun a ↦ by split_ifs <;> positivity)
        (fun a ↦ by split_ifs <;> simp)
    have hF' : ∑ a ∈ F, (a : ℝ)⁻¹ = ∑ a ∈ F.subtype (· ∈ Nat.smoothNumbers p),
        if C a then ((a : ℕ) : ℝ)⁻¹ else 0 := by
      have hsub' := Finset.sum_subtype_eq_sum_filter (s := F) (p := (· ∈ Nat.smoothNumbers p))
        (f := fun x : ℕ ↦ if C x then (x : ℝ)⁻¹ else 0)
      rw [hsub']
      have hff : F.filter (· ∈ Nat.smoothNumbers p) = F := by
        refine Finset.filter_true_of_mem fun a ha ↦ ?_
        exact (Nat.mem_smoothNumbersUpTo.mp (mem_filter.mp ha).1).2
      rw [hff]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [ite_eq_left (mem_filter.mp ha).2]
    rw [hF']
    exact hsm.sum_le_tsum _ (fun a _ ↦ by split_ifs <;> positivity)
  have hFcard : (F.card : ℝ) ≤ (Nat.smoothNumbersUpTo N p).card := by
    exact_mod_cast card_le_card (filter_subset _ _)
  calc _ ≤ ((F.biUnion g).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ a ∈ F, ((g a).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ a ∈ F, (N * (((p : ℝ) ^ j)⁻¹ * W * ((a : ℝ))⁻¹) + (1 + P.totient)) :=
        sum_le_sum hga
    _ = N * (((p : ℝ) ^ j)⁻¹ * W * ∑ a ∈ F, (a : ℝ)⁻¹) + F.card * (1 + P.totient) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum, mul_sum]
    _ ≤ _ := by
        have hpj : (0 : ℝ) ≤ ((p : ℝ) ^ j)⁻¹ := by positivity
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        have hT : (0 : ℝ) ≤ 1 + P.totient := by positivity
        have h1 : N * (((p : ℝ) ^ j)⁻¹ * W * ∑ a ∈ F, (a : ℝ)⁻¹) ≤
            N * (((p : ℝ) ^ j)⁻¹ * W *
              ∑' a : Nat.smoothNumbers p, if C a then ((a : ℕ) : ℝ)⁻¹ else 0) := by
          gcongr
        have h2 : (F.card : ℝ) * (1 + P.totient) ≤
            (1 + P.totient) * (Nat.smoothNumbersUpTo N p).card := by
          rw [mul_comm]; gcongr
        linarith

/- If `m ≠ 0` has a divisor `d ∈ (n, 2n)`, let `p` be the largest prime factor of `d`,
`j = v_p(d)` and `a` the `p`-smooth part of `m`: then `m = a p^j r` with `r` free of primes
below `p`, and `log n - j log p ∈ ℒ(a)`. -/
private theorem exists_pivot_of_mem_withDivisorIn {n m : ℕ} (hm : m ∈ withDivisorIn n)
    (hm0 : m ≠ 0) :
    ∃ p ∈ Nat.primesBelow (2 * n), ∃ j ∈ Finset.Icc 1 (Nat.log p (2 * n)), ∃ a r,
      m = a * p ^ j * r ∧ a ∈ Nat.smoothNumbers p ∧
      Real.log n - j * Real.log p ∈ fordSet a ∧ Nat.Coprime (primorialBelow p) r := by
  obtain ⟨d, hd, hdm⟩ := hm
  rw [Finset.mem_Ioo] at hd
  have hd1 : 1 < d := by omega
  have hd0 : d ≠ 0 := by omega
  set p := d.primeFactors.max' (Nat.nonempty_primeFactors.mpr hd1) with hpdef
  have hpmem : p ∈ d.primeFactors := Finset.max'_mem _ _
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
  have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hpmem
  set j := d.factorization p with hjdef
  have hj1 : 1 ≤ j := hp.factorization_pos_of_dvd hd0 hpd
  set d' := d / p ^ j with hd'def
  have hdd' : d = p ^ j * d' := (Nat.mul_div_cancel' (Nat.ordProj_dvd d p)).symm
  have hd'0 : d' ≠ 0 := by rintro h; rw [h, mul_zero] at hdd'; exact hd0 hdd'
  have hd'smooth : d' ∈ Nat.smoothNumbers p := by
    rw [Nat.mem_smoothNumbers']
    intro q hq hqd'
    have hqd : q ∣ d := hdd' ▸ Dvd.dvd.mul_left hqd' _
    have hqle : q ≤ p := Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hq, hqd, hd0⟩)
    have hqne : q ≠ p := by
      rintro rfl
      exact (Nat.not_dvd_ordCompl hp hd0) hqd'
    omega
  have hpd_le : p ≤ d := Nat.le_of_dvd (by omega) hpd
  have hpjd : p ^ j ≤ d := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd d p)
  obtain ⟨a, r0, hm_eq, ha, hr0⟩ := exists_smooth_mul_rough p m hm0
  have ha0 : a ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers ha
  have hpja : Nat.Coprime (p ^ j) a := by
    refine Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun hpa ↦ ?_)
    exact lt_irrefl p ((Nat.mem_smoothNumbers'.mp ha) p hp hpa)
  have hpjm : p ^ j ∣ m := (Nat.ordProj_dvd d p).trans hdm
  have hpjr0 : p ^ j ∣ r0 := hpja.dvd_of_dvd_mul_left (hm_eq ▸ hpjm)
  obtain ⟨r, hr⟩ := hpjr0
  refine ⟨p, Nat.mem_primesBelow.mpr ⟨by omega, hp⟩, j,
    Finset.mem_Icc.mpr ⟨hj1, Nat.le_log_of_pow_le hp.one_lt (by omega)⟩, a, r, ?_, ha, ?_, ?_⟩
  · rw [hm_eq, hr, mul_assoc]
  · have hd'm : d' ∣ m := (Dvd.intro_left _ hdd'.symm).trans hdm
    have hd'a : d' ∣ a := dvd_of_smooth_dvd_mul hd'smooth hr0 (hm_eq ▸ hd'm)
    simp only [fordSet, Set.mem_iUnion, Set.mem_Ico]
    refine ⟨d', Nat.mem_divisors.mpr ⟨hd'a, ha0⟩, ?_, ?_⟩
    · have hpos : (0 : ℝ) < (p : ℝ) ^ j * d' := by
        have : (0 : ℝ) < d' := by exact_mod_cast Nat.pos_of_ne_zero hd'0
        have : (0 : ℝ) < (p : ℝ) ^ j := by exact_mod_cast pow_pos hp.pos j
        positivity
      have h2n : ((p : ℝ) ^ j * d') ≤ 2 * n := by
        have : p ^ j * d' ≤ 2 * n := by omega
        exact_mod_cast this
      have hlog := Real.log_le_log hpos h2n
      rw [Real.log_mul (by exact_mod_cast (pow_pos hp.pos j).ne') (by exact_mod_cast hd'0),
        Real.log_pow, Real.log_mul (by norm_num) (by
          have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          linarith)] at hlog
      linarith
    · have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hlt : (n : ℝ) < (p : ℝ) ^ j * d' := by
        have : n < p ^ j * d' := by omega
        exact_mod_cast this
      have hlog := Real.log_lt_log hpos hlt
      rw [Real.log_mul (by exact_mod_cast (pow_pos hp.pos j).ne') (by exact_mod_cast hd'0),
        Real.log_pow] at hlog
      linarith
  · rw [coprime_primorialBelow_iff]
    intro q hq hqr
    exact hr0 q hq (hr ▸ Dvd.dvd.mul_left hqr _)

private theorem tendsto_smoothNumbersUpTo_div (p : ℕ) :
    Tendsto (fun N : ℕ ↦ ((Nat.smoothNumbersUpTo N p).card : ℝ) / N) atTop (𝓝 0) := by
  set K : ℝ := 2 ^ (Nat.primesBelow p).card
  have hsq : Tendsto (fun N : ℕ ↦ K * (Real.sqrt N)⁻¹) atTop (𝓝 0) := by
    have := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa using this.const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq
    (Eventually.of_forall fun N ↦ by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ((Nat.smoothNumbersUpTo N p).card : ℝ) ≤ K * Real.sqrt N := by
    have := Nat.smoothNumbersUpTo_card_le N p
    have h2 : ((Nat.smoothNumbersUpTo N p).card : ℝ) ≤ K * (Nat.sqrt N : ℝ) := by
      have h3 : ((Nat.smoothNumbersUpTo N p).card : ℝ) ≤
          ((2 ^ (Nat.primesBelow p).card * N.sqrt : ℕ) : ℝ) := by exact_mod_cast this
      simpa [K] using h3
    exact h2.trans (by gcongr; exact Real.nat_sqrt_le_real_sqrt)
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN'
  rw [div_le_iff₀ hN']
  calc _ ≤ K * Real.sqrt N := h1
    _ = K * (Real.sqrt N)⁻¹ * N := by
        rw [mul_assoc]; congr 1
        rw [eq_inv_mul_iff_mul_eq₀ hs.ne', Real.mul_self_sqrt hN'.le]

open scoped Classical in
/-- **Union bound over the largest prime of the divisor.** The density of the integers with a
divisor in `(n, 2n)` is at most the sum, over the primes `p < 2n`, the `j ≥ 1` with `p^j ≤ 2n` and
the `p`-smooth `a` with `log n - j log p ∈ ℒ(a)`, of `p^{-j} a^{-1} ∏ (1 - 1/q)`, the product over
the primes `q < p`. Indeed, let `m ≠ 0` have a divisor `d ∈ (n, 2n)`, let `p` be the largest prime
factor of `d`, `j = v_p(d)` and `a` the `p`-smooth part of `m`; then `p^j ∣ m` and
`log n - j log p ∈ ℒ(a)`. -/
public theorem dyadicDensity_le_sum (n : ℕ) :
    dyadicDensity n ≤ ∑ p ∈ Nat.primesBelow (2 * n), ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * n)),
      ((p : ℝ) ^ j)⁻¹ * primeProdBelow p *
        ∑' a : Nat.smoothNumbers p,
          if Real.log n - j * Real.log p ∈ fordSet a then ((a : ℕ) : ℝ)⁻¹ else 0 := by
  classical
  set S := Nat.primesBelow (2 * n) with hS
  set J : ℕ → Finset ℕ := fun p ↦ Finset.Icc 1 (Nat.log p (2 * n)) with hJ
  set C : ℕ → ℕ → ℕ → Prop := fun p j a ↦ Real.log n - j * Real.log p ∈ fordSet a with hC
  set T : ℕ → ℕ → ℕ → Finset ℕ := fun p j N ↦ (range N).filter (fun m ↦ 0 < m ∧ ∃ a r,
    m = a * p ^ j * r ∧ a ∈ Nat.smoothNumbers p ∧ C p j a ∧
      Nat.Coprime (primorialBelow p) r) with hT
  set A : ℕ → ℕ → ℝ := fun p j ↦ ((p : ℝ) ^ j)⁻¹ * primeProdBelow p *
    ∑' a : Nat.smoothNumbers p, if C p j a then ((a : ℕ) : ℝ)⁻¹ else 0 with hA
  set B : ℕ → ℝ := fun p ↦ 1 + ((primorialBelow p).totient : ℝ) with hB
  have hcount (N : ℕ) : (((range N).filter (· ∈ withDivisorIn n)).card : ℝ) ≤
      1 + ∑ p ∈ S, ∑ j ∈ J p, ((T p j N).card : ℝ) := by
    have hsub : (range N).filter (· ∈ withDivisorIn n) ⊆
        insert 0 (S.biUnion fun p ↦ (J p).biUnion fun j ↦ T p j N) := by
      intro m hm
      rw [mem_filter, mem_range] at hm
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · exact mem_insert.mpr (Or.inl h0)
      · obtain ⟨p, hp, j, hj, a, r, h1, h2, h3, h4⟩ :=
          exists_pivot_of_mem_withDivisorIn hm.2 h0.ne'
        refine mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨p, hp, mem_biUnion.mpr ⟨j, hj, ?_⟩⟩))
        rw [hT, mem_filter, mem_range]
        exact ⟨hm.1, h0, a, r, h1, h2, h3, h4⟩
    have h1 := card_le_card hsub
    have h2 := card_insert_le 0 (S.biUnion fun p ↦ (J p).biUnion fun j ↦ T p j N)
    have h3 : (S.biUnion fun p ↦ (J p).biUnion fun j ↦ T p j N).card ≤
        ∑ p ∈ S, ∑ j ∈ J p, (T p j N).card :=
      card_biUnion_le.trans (sum_le_sum fun p _ ↦ card_biUnion_le)
    have h4 : (((range N).filter (· ∈ withDivisorIn n)).card : ℕ) ≤
        1 + ∑ p ∈ S, ∑ j ∈ J p, (T p j N).card := by omega
    exact_mod_cast h4
  have hTb (N : ℕ) (p : ℕ) (hp : p ∈ S) (j : ℕ) : ((T p j N).card : ℝ) ≤
      N * A p j + B p * (Nat.smoothNumbersUpTo N p).card :=
    card_smooth_mul_le p j N (Nat.prime_of_mem_primesBelow hp) (C p j)
  have hupper : ∀ᶠ N : ℕ in atTop, (((range N).filter (· ∈ withDivisorIn n)).card : ℝ) / N ≤
      ∑ p ∈ S, ∑ j ∈ J p, A p j + (1 / N + ∑ p ∈ S, ∑ j ∈ J p,
        B p * (((Nat.smoothNumbersUpTo N p).card : ℝ) / N)) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hN']
    have h := hcount N
    have h' : ∑ p ∈ S, ∑ j ∈ J p, ((T p j N).card : ℝ) ≤
        ∑ p ∈ S, ∑ j ∈ J p, (N * A p j + B p * (Nat.smoothNumbersUpTo N p).card) :=
      sum_le_sum fun p hp ↦ sum_le_sum fun j _ ↦ hTb N p hp j
    have e : (∑ p ∈ S, ∑ j ∈ J p, A p j + (1 / N + ∑ p ∈ S, ∑ j ∈ J p,
        B p * (((Nat.smoothNumbersUpTo N p).card : ℝ) / N))) * N =
        1 + ∑ p ∈ S, ∑ j ∈ J p, (N * A p j + B p * (Nat.smoothNumbersUpTo N p).card) := by
      simp only [add_mul, sum_mul, sum_add_distrib]
      field_simp
      simp only [mul_comm (N : ℝ)]
      ring
    rw [e]
    linarith
  have herr : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ) + ∑ p ∈ S, ∑ j ∈ J p,
      B p * (((Nat.smoothNumbersUpTo N p).card : ℝ) / N)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = 0 + ∑ p ∈ S, ∑ j ∈ J p, B p * 0 := by simp
    rw [h0]
    refine (tendsto_const_div_atTop_nhds_zero_nat 1).add ?_
    exact tendsto_finsetSum _ fun p _ ↦ tendsto_finsetSum _ fun j _ ↦
      (tendsto_smoothNumbersUpTo_div p).const_mul _
  have hlim := (tendsto_const_nhds (x := ∑ p ∈ S, ∑ j ∈ J p, A p j)).add herr
  rw [add_zero] at hlim
  exact le_of_tendsto_of_tendsto (tendsto_card_withDivisorIn n) hlim hupper

/-- `L(ab) ≤ τ(b) L(a)`: every divisor of `ab` is `d e` with `d ∣ a`, `e ∣ b`. -/
public theorem fordMeasure_mul_le (a b : ℕ) :
    fordMeasure (a * b) ≤ b.divisors.card * fordMeasure a := by
  have hsub : fordSet (a * b) ⊆
      ⋃ e ∈ b.divisors, (fun x : ℝ ↦ x + (-Real.log e)) ⁻¹' fordSet a := by
    intro σ hσ
    simp only [fordSet, Set.mem_iUnion, Set.mem_Ico] at hσ
    obtain ⟨d, hd, h1, h2⟩ := hσ
    have hab : a * b ≠ 0 := (Nat.mem_divisors.mp hd).2
    obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := dvd_mul.mp (Nat.dvd_of_mem_divisors hd)
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab
    have hd10 : (d₁ : ℝ) ≠ 0 := by exact_mod_cast ne_zero_of_dvd_ne_zero ha0 hd₁
    have hd20 : (d₂ : ℝ) ≠ 0 := by exact_mod_cast ne_zero_of_dvd_ne_zero hb0 hd₂
    push_cast at h1 h2
    rw [Real.log_mul hd10 hd20] at h1 h2
    simp only [Set.mem_iUnion, Set.mem_preimage, fordSet, Set.mem_Ico]
    exact ⟨d₂, Nat.mem_divisors.mpr ⟨hd₂, hb0⟩, d₁, Nat.mem_divisors.mpr ⟨hd₁, ha0⟩,
      by linarith, by linarith⟩
  have hfin : ∀ e ∈ b.divisors,
      MeasureTheory.volume ((fun x : ℝ ↦ x + (-Real.log e)) ⁻¹' fordSet a) ≠ ⊤ := by
    intro e _
    rw [MeasureTheory.measure_preimage_add_right]
    exact (volume_fordSet_lt_top a).ne
  calc fordMeasure (a * b) ≤ (MeasureTheory.volume
        (⋃ e ∈ b.divisors, (fun x : ℝ ↦ x + (-Real.log e)) ⁻¹' fordSet a)).toReal :=
        ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_biUnion_finset_le _ _)
          (ENNReal.sum_lt_top.mpr fun e he ↦ lt_top_iff_ne_top.mpr (hfin e he))))
          (MeasureTheory.measure_mono hsub)
    _ ≤ (∑ e ∈ b.divisors, MeasureTheory.volume
          ((fun x : ℝ ↦ x + (-Real.log e)) ⁻¹' fordSet a)).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin)
          (MeasureTheory.measure_biUnion_finset_le _ _)
    _ = ∑ e ∈ b.divisors, fordMeasure a := by
        rw [ENNReal.toReal_sum hfin]
        refine sum_congr rfl fun e _ ↦ ?_
        rw [MeasureTheory.measure_preimage_add_right]; rfl
    _ = b.divisors.card * fordMeasure a := by rw [sum_const, nsmul_eq_mul]

/-- `∑_{a t-smooth} L(a) a^{ε-1}` converges for `ε < 1`. -/
public theorem summable_fordMeasure_rpow (t : ℕ) {ε : ℝ} (hε : ε < 1) :
    Summable (fun a : Nat.smoothNumbers t ↦ fordMeasure a * ((a : ℕ) : ℝ) ^ (ε - 1)) := by
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := fun a : ℕ ↦ ((a.divisors.card : ℝ) * (a : ℝ) ^ (ε - 1))) (by simp) (fun {m n} hmn ↦ by
      rw [Nat.Coprime.card_divisors_mul hmn]
      push_cast
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      ring) (fun {p} hp ↦ by
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      set r := (p : ℝ) ^ (ε - 1) with hr
      have hr0 : 0 ≤ r := by positivity
      have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
      have hrn : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
      have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hrn).add
        (summable_geometric_of_norm_lt_one hrn)
      refine (h1.congr fun k ↦ ?_)
      rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      rw [Real.norm_of_nonneg (by positivity)]
      push_cast
      have hp0 : (0 : ℝ) ≤ p := by positivity
      have key : ((p : ℝ) ^ k) ^ (ε - 1) = r ^ k := by
        rw [hr, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp0,
          ← Real.rpow_mul hp0, mul_comm]
      rw [key]
      simp only [pow_one]
      ring) t).1
  refine (h.of_norm.mul_left (Real.log 2)).of_nonneg_of_le (fun a ↦ ?_) (fun a ↦ ?_)
  · exact mul_nonneg (fordMeasure_nonneg a) (by positivity)
  · have := fordMeasure_le_card_mul_log_two a
    calc fordMeasure a * ((a : ℕ) : ℝ) ^ (ε - 1) ≤
        ((a : ℕ).divisors.card * Real.log 2) * ((a : ℕ) : ℝ) ^ (ε - 1) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = Real.log 2 * (((a : ℕ).divisors.card : ℝ) * ((a : ℕ) : ℝ) ^ (ε - 1)) := by ring

/-- For `p ≥ 2`, the product `∏ (1 - 1/q)` over the primes `q < p` is at most `1/log p`: its
reciprocal is `∑_{a p-smooth} 1/a ≥ ∑_{1≤k<p} 1/k`. -/
public theorem primeProdBelow_le_inv_log {p : ℕ} (hp : 2 ≤ p) :
    primeProdBelow p ≤ 1 / Real.log p := by
  have hW := primeProdBelow_pos p
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have hsum : ∑ k ∈ (Finset.Icc 1 (p - 1)).subtype (· ∈ Nat.smoothNumbers p),
      ((k : ℕ) : ℝ)⁻¹ ≤ (primeProdBelow p)⁻¹ :=
    sum_le_hasSum _ (fun _ _ ↦ by positivity) (hasSum_inv_smoothNumbers p)
  have hsub' := Finset.sum_subtype_eq_sum_filter (s := Finset.Icc 1 (p - 1))
    (p := (· ∈ Nat.smoothNumbers p)) (f := fun k : ℕ ↦ (k : ℝ)⁻¹)
  have hfil : (Finset.Icc 1 (p - 1)).filter (· ∈ Nat.smoothNumbers p) = Finset.Icc 1 (p - 1) := by
    refine Finset.filter_true_of_mem fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    exact Nat.mem_smoothNumbers_of_lt (by omega) (by omega)
  rw [hsub', hfil] at hsum
  have hharm := log_add_one_le_harmonic (p - 1)
  rw [harmonic_eq_sum_Icc] at hharm
  push_cast at hharm
  have hp1 : ((p - 1 : ℕ) : ℝ) + 1 = p := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hp1] at hharm
  rw [le_div_iff₀ hlogp, mul_comm, ← le_div_iff₀ hW, one_div]
  linarith

/-- There is a constant `C ≥ 1` such that, for every `p ≥ 2`, the product `∏ (1 - 1/q)` over the
primes `q < p` is at least `1/(C log p)` (Mertens). -/
public theorem primeProdBelow_ge : ∃ C : ℝ, 1 ≤ C ∧ ∀ p : ℕ, 2 ≤ p →
    1 / (C * Real.log p) ≤ primeProdBelow p := by
  obtain ⟨C₀, hC₀, h⟩ :=
    MathlibExt.NumberTheory.DuffinSchaeffer.prod_primesLE_div_sub_one_le_mul_log
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨max C₀ (1 / Real.log 2) + 1, by
    have : 0 ≤ max C₀ (1 / Real.log 2) := le_max_of_le_right (by positivity)
    linarith, fun p hp ↦ ?_⟩
  set C := max C₀ (1 / Real.log 2) + 1 with hC
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have hW := primeProdBelow_pos p
  have hprod : primeProdBelow p * ∏ q ∈ Nat.primesBelow p, ((q : ℝ) / ((q : ℝ) - 1)) = 1 := by
    rw [primeProdBelow, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun q hq ↦ ?_
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primesBelow hq).two_le
    have : (q : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rcases eq_or_lt_of_le hp with h2 | h2
  · subst h2
    have : primeProdBelow 2 = 1 := by simp [primeProdBelow, Nat.primesBelow_two]
    rw [this, div_le_one (by positivity)]
    have : 1 / Real.log 2 ≤ max C₀ (1 / Real.log 2) := le_max_right _ _
    rw [div_le_iff₀ hl2] at this
    push_cast
    nlinarith
  · have hP := h (p - 1) (by omega)
    rw [← Nat.primesBelow_eq_primesLE_sub_one] at hP
    have hlp1 : Real.log ((p - 1 : ℕ) : ℝ) ≤ Real.log p :=
      Real.log_le_log (by exact_mod_cast (show 0 < p - 1 by omega))
        (by exact_mod_cast (by omega : p - 1 ≤ p))
    have hprodpos : 0 < ∏ q ∈ Nat.primesBelow p, ((q : ℝ) / ((q : ℝ) - 1)) := by
      refine Finset.prod_pos fun q hq ↦ ?_
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primesBelow hq).two_le
      exact div_pos (by linarith) (by linarith)
    have hW' : primeProdBelow p = 1 / ∏ q ∈ Nat.primesBelow p, ((q : ℝ) / ((q : ℝ) - 1)) := by
      rw [eq_div_iff hprodpos.ne']; exact hprod
    rw [hW', div_le_div_iff₀ (by positivity) hprodpos, one_mul, one_mul]
    have : C₀ ≤ C := by rw [hC]; linarith [le_max_left C₀ (1 / Real.log 2)]
    calc _ ≤ C₀ * Real.log ((p - 1 : ℕ) : ℝ) := hP
      _ ≤ C * Real.log p := by
          apply mul_le_mul this hlp1 (Real.log_natCast_nonneg _) (by linarith)

end MathlibExt.NumberTheory.DivisorInDyadicInterval
