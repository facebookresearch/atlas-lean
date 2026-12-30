/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.DistinctProductGrowth
public import MathlibExt.NumberTheory.CrootUnitFractions.PrimeIntervalMass
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The small prime factors of the squarefree denominator family

At small-prime cutoff `x`, the large primes are chosen on the scale `y = x^u`, where
`u = ⌊log log x⌋ + 1`. The final denominator scale is `N = (y²)^140`. This choice keeps
products of about `log log N` small primes below `y²`.
-/

open Filter Finset Real Topology

namespace MathlibExt.NumberTheory.CrootUnitFractions

/-- Exponent taking the small-prime cutoff to the scale of the large prime bands. -/
@[expose] public noncomputable def smallPrimeExponent (x : ℕ) : ℕ := ⌊log (log x)⌋₊ + 1

/-- Number of small prime factors after reserving seven places for large primes. -/
@[expose] public noncomputable def smallPrimeDegree (x : ℕ) : ℕ :=
  ⌊log (log x) + log (280 * (smallPrimeExponent x : ℝ))⌋₊ - 7

/-- With base `y = x^u`, scale `N = (y²)^140`, and `x > 1`, the expression defining the
small-prime degree uses exactly `log log N`. -/
public theorem loglog_denominator_scale {x : ℕ} (hx : 1 < x) :
    log (log ((((x ^ smallPrimeExponent x) ^ 2) ^ 140 : ℕ) : ℝ)) =
      log (log x) + log (280 * (smallPrimeExponent x : ℝ)) := by
  have hlog : 0 < log (x : ℝ) := log_pos (by exact_mod_cast hx)
  have hu : 0 < (smallPrimeExponent x : ℝ) := by
    exact_mod_cast Nat.succ_pos _
  simp only [Nat.cast_pow, log_pow, Nat.cast_ofNat]
  rw [show 140 * (2 * ((smallPrimeExponent x : ℝ) * log x)) =
    log x * (280 * (smallPrimeExponent x : ℝ)) by ring, log_mul hlog.ne' (by positivity)]

private theorem core_degree_bounds {x : ℕ} (hL : 0 ≤ log (log x)) :
    ⌊log (log x)⌋₊ - 7 ≤ smallPrimeDegree x ∧ (smallPrimeDegree x : ℝ) ≤
      log (log x) + (log (log x) + 1) / 100 + log 28000 := by
  let u := smallPrimeExponent x
  have hu : 1 ≤ (u : ℝ) := by exact_mod_cast Nat.le_add_left 1 ⌊log (log x)⌋₊
  have hu' : (u : ℝ) ≤ log (log x) + 1 := by
    simpa only [u, smallPrimeExponent, Nat.cast_add, Nat.cast_one] using
      add_le_add (Nat.floor_le hL) (le_refl (1 : ℝ))
  have hlog := log_nonneg (by linarith : 1 ≤ 280 * (u : ℝ))
  have hlin : log (280 * (u : ℝ)) ≤ u / 100 + log 28000 := by
    rw [show 280 * (u : ℝ) = 28000 * (u / 100 : ℝ) by ring, log_mul (by norm_num) (by positivity)]
    linarith [log_le_sub_one_of_pos (show 0 < (u : ℝ) / 100 by positivity)]
  unfold smallPrimeDegree
  refine ⟨Nat.sub_le_sub_right (Nat.floor_mono (le_add_of_nonneg_right hlog)) _, ?_⟩
  have hfloor := Nat.floor_le (add_nonneg hL hlog)
  have hsub := Nat.sub_le ⌊log (log x) + log (280 * (u : ℝ))⌋₊ 7
  exact (Nat.cast_le.mpr hsub).trans (hfloor.trans (by linarith))

open MetaMathlibExt.calzado_sum_inv_totient_fifth_to_half_tendsto in
/-- For every fixed minimum degree, eventually the required number `r` of small factors is
at least that minimum, is at most twice the scale exponent, and the reciprocal sum over all
choices of `r` distinct primes in `(16,x]` is at least `(3/2)^r`. -/
public theorem eventually_small_prime_core (K : ℕ) : ∀ᶠ x : ℕ in atTop,
    K ≤ smallPrimeDegree x ∧ smallPrimeDegree x ≤ 2 * smallPrimeExponent x ∧
    (3 / 2 : ℝ) ^ smallPrimeDegree x ≤
      ∑ s ∈ (x.primesLE \ Nat.primesLE 16).powersetCard (smallPrimeDegree x),
        ∏ p ∈ s, (p : ℝ)⁻¹ := by
  obtain ⟨C, hC⟩ := exists_tendsto_sum_prime_recip_sub_loglog
  let M := ∑ p ∈ Nat.primesLE 16, (p : ℝ)⁻¹
  have hL : Tendsto (fun x : ℕ ↦ log (log x)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 16, hL.eventually_ge_atTop ((max K 10 + 7 : ℕ) : ℝ),
    hL.eventually_ge_atTop (100 * (|C| + |M| + |log 28000| + 2)),
    hC.eventually_const_lt (show C - 1 < C by linarith)] with x hx hlarge hconst hrec
  have hL₀ : 0 ≤ log (log x) := (Nat.cast_nonneg _).trans hlarge
  obtain ⟨hlo, hhi⟩ := core_degree_bounds hL₀
  have hmin : max K 10 ≤ smallPrimeDegree x := by
    have hfl := Nat.le_floor hlarge
    omega
  have hu : log (log x) < (smallPrimeExponent x : ℝ) := by
    simpa only [smallPrimeExponent, Nat.cast_add, Nat.cast_one] using
      Nat.lt_floor_add_one (log (log x))
  have ha := le_abs_self (log 28000)
  have hM := le_abs_self M
  have hC' := neg_le_abs C
  refine ⟨(le_max_left _ _).trans hmin, ?_, ?_⟩
  · exact_mod_cast (show (smallPrimeDegree x : ℝ) ≤ 2 * (smallPrimeExponent x : ℝ) by
      linarith [abs_nonneg C, abs_nonneg M])
  · apply geom_le_sum_distinct_products ((le_max_right _ _).trans hmin)
    · intro p hp
      obtain ⟨hin, hout⟩ := mem_sdiff.mp hp
      have hp' := Nat.prime_of_mem_primesLE hin
      have h16 : 16 ≤ p := le_of_not_ge fun h ↦ hout (Nat.mem_primesLE.mpr ⟨h, hp'⟩)
      exact ⟨by positivity, by
        rw [← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h16)⟩
    · rw [sum_sdiff_eq_sub (Nat.primesLE_mono hx)]
      change 9 * (smallPrimeDegree x : ℝ) / 10 ≤ (∑ p ∈ x.primesLE, (p : ℝ)⁻¹) - M
      simp only [one_div] at hrec
      linarith [abs_nonneg C, abs_nonneg M, abs_nonneg (log 28000)]

end MathlibExt.NumberTheory.CrootUnitFractions
