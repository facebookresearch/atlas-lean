/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OneModDivisorDensity.FiniteSupercritical
import MathlibExt.NumberTheory.OneModDivisorDensity.Mertens
import MathlibExt.NumberTheory.OneModDivisorDensity.CutoffScales
import Mathlib.Tactic.Linarith

/-!
# Reciprocal mass on two separated prime scales

At cutoffs $\exp(m^\gamma)$ and $\exp(m^\beta)$ with $0<\gamma<\beta$, the intervening primes
have reciprocal mass $(\beta-\gamma)\log m+O(1)$. Removing divisors of the modulus from the
lower range costs at most $O(1+\log\log m)$.
-/

namespace MathlibExt.NumberTheory.OneModDivisorDensity

open Finset Real Filter
open scoped Topology

private theorem prime_mass_bounds {C : ℝ}
    (hC : ∀ N : ℕ, 2 ≤ N → |(∑ p ∈ N.primesLE, (p : ℝ)⁻¹) - log (log N)| ≤ C)
    {X : ℝ} (hX : 2 ≤ X) :
    log (log X) - log 2 - C ≤ (∑ p ∈ (⌊X⌋₊).primesLE, (p : ℝ)⁻¹) ∧
      (∑ p ∈ (⌊X⌋₊).primesLE, (p : ℝ)⁻¹) ≤ log (log X) + C := by
  have hx : 0 < X := by linarith
  have hn : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
  have hn' : (1 : ℝ) < ⌊X⌋₊ := by exact_mod_cast hn
  have hlo := log_le_log (log_pos hn') (log_le_log (zero_lt_one.trans hn') (Nat.floor_le hx.le))
  have hpow : X ≤ (⌊X⌋₊ : ℝ) ^ 2 := by
    have hx' := Nat.lt_floor_add_one X
    have h2 : (2 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast hn
    nlinarith [sq_nonneg ((⌊X⌋₊ : ℝ) - 2)]
  have h := log_le_log hx hpow
  rw [log_pow] at h
  have h' := log_le_log (log_pos (by linarith : 1 < X)) h
  rw [log_mul (by norm_num) (log_pos hn').ne'] at h'
  have hb := abs_le.mp (hC _ hn)
  norm_num only [Nat.cast_ofNat] at h'
  constructor <;> linarith [hb.1, hb.2]

private theorem reduced_loss_le {m : ℕ} (hm : 0 < m) (Y : ℝ) :
    (∑ p ∈ (⌊Y⌋₊).primesLE, (p : ℝ)⁻¹) ≤ (∑ p ∈ reducedPrimes m Y, (p : ℝ)⁻¹) +
      ∑ p ∈ m.primesLE, (p : ℝ)⁻¹ := by
  let s := (⌊Y⌋₊).primesLE
  let a := reducedPrimes m Y
  have ha : a ⊆ s := filter_subset ..
  have hi : s \ a ⊆ m.primesLE := by
    intro p hp
    obtain ⟨h, hn⟩ := mem_sdiff.mp hp
    have hpr := Nat.prime_of_mem_primesLE h
    have hdiv : p ∣ m := by
      by_contra h'
      exact hn (mem_filter.mpr ⟨h, hpr.coprime_iff_not_dvd.mpr h'⟩)
    exact Nat.mem_primesLE.mpr ⟨Nat.le_of_dvd hm hdiv, hpr⟩
  have he := Finset.sum_sdiff ha (f := fun p : ℕ ↦ (p : ℝ)⁻¹)
  have hu : (∑ p ∈ s \ a, (p : ℝ)⁻¹) ≤ ∑ p ∈ m.primesLE, (p : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hi (fun p _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg p))
  linarith

/-- **Masses of the small and top primes.** If $0<g<\gamma<\beta$, set
$Y=\exp(m^\gamma)$ and $Z=\exp(m^\beta)$. Eventually the primes up to $Y$ coprime to $m$
have reciprocal sum between $g\log m$ and $2\gamma\log m$, and the primes in $(Y,Z]$ have
reciprocal sum at least $(\beta-\gamma)\log m/2$. -/
public theorem eventually_prime_masses {g γ β : ℝ} (hg : 0 < g) (hgγ : g < γ) (hγβ : γ < β) :
    ∀ᶠ m : ℕ in atTop, let Y := exp ((m : ℝ) ^ γ); let Z := exp ((m : ℝ) ^ β)
      let μ := ∑ p ∈ reducedPrimes m Y, (p : ℝ)⁻¹
      let ν := ∑ p ∈ intervalPrimes Y Z, (p : ℝ)⁻¹
      g * log m ≤ μ ∧ μ ≤ 2 * γ * log m ∧ (β - γ) / 2 * log m ≤ ν := by
  obtain ⟨C, hC⟩ := prime_reciprocal_sum_bounded_error
  have hγ := hg.trans hgγ
  have hsmall : Tendsto (fun m : ℕ ↦ (log (log m) + (log 2 + 2 * C)) / log m) atTop (𝓝 0) := by
    have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_growth
    have h3 := (tendsto_const_nhds (x := log 2 + 2 * C)).div_atTop log_growth
    simpa only [add_div, Function.comp_def, id_eq, add_zero] using h1.add h3
  filter_upwards [eventually_ge_atTop (2 : ℕ), log_growth.eventually_ge_atTop (C / γ),
    log_growth.eventually_ge_atTop ((log 2 + 2 * C) / ((β - γ) / 2)),
    hsmall.eventually_lt_const (sub_pos.mpr hgγ)] with m hm hu hv hw
  let Y := exp ((m : ℝ) ^ γ)
  let Z := exp ((m : ℝ) ^ β)
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
  have hm0 := zero_lt_one.trans hm1
  have hY : 2 ≤ Y := (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ exp 1).trans
    (exp_le_exp.mpr (one_le_rpow hm1.le hγ.le))
  have hYZ : Y ≤ Z := exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hm1.le hγβ.le)
  have hy := prime_mass_bounds hC hY
  have hz := prime_mass_bounds hC (hY.trans hYZ)
  have heY : log (log Y) = γ * log m := by simp only [Y, log_exp, log_rpow hm0]
  have heZ : log (log Z) = β * log m := by simp only [Z, log_exp, log_rpow hm0]
  rw [heY] at hy
  rw [heZ] at hz
  have hbad := reduced_loss_le (show 0 < m by omega) Y
  have hupper := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ ↦ (p : ℝ)⁻¹)
    (filter_subset (·.Coprime m) (⌊Y⌋₊).primesLE) (fun _ _ _ ↦ by positivity)
  change (∑ p ∈ reducedPrimes m Y, _) ≤ _ at hupper
  have hinterval : intervalPrimes Y Z = (⌊Z⌋₊).primesLE \ (⌊Y⌋₊).primesLE := by
    ext p
    by_cases hp : p.Prime <;> simp [intervalPrimes, Finset.mem_sdiff, Nat.mem_primesLE, hp,
      and_comm]
  have he := Finset.sum_sdiff (Nat.primesLE_mono (Nat.floor_le_floor hYZ)) (f := fun p : ℕ ↦
    (p : ℝ)⁻¹)
  rw [← hinterval] at he
  have hl := log_pos hm1
  have hlow := (div_lt_iff₀ hl).mp hw
  have hU := (div_le_iff₀ hγ).mp hu
  have hV := (div_le_iff₀ (by linarith : 0 < (β - γ) / 2)).mp hv
  have hmm := (abs_le.mp (hC m hm)).2
  dsimp only
  change g * log m ≤ _ ∧ _ ≤ 2 * γ * log m ∧ _ ≤ ∑ p ∈ intervalPrimes Y Z, _
  constructor
  · linarith
  constructor <;> linarith

end MathlibExt.NumberTheory.OneModDivisorDensity
