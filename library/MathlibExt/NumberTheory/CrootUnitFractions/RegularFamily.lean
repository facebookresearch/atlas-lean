/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.WindowFiberMass
import MathlibExt.NumberTheory.CrootUnitFractions.PrimeOverlap
import MathlibExt.NumberTheory.CrootUnitFractions.Regularization
import Mathlib.Algebra.BigOperators.Field

/-!
# Extracting a regular admissible family with prescribed reciprocal mass

The prime thresholds have small total cost. Each deletion has cost at most `B^(-140)`,
so a family just below the target has the accuracy required in the interval argument.
-/

open Filter Finset Real Topology

namespace MathlibExt.NumberTheory.CrootUnitFractions

/-- For all sufficiently large scales `B`, an admissible family of mass at least `ν + 1/10`
with `ν ≥ 1/2` contains a regular subfamily with mass in `[ν - 1/B^140, ν)`. -/
public theorem eventually_exists_regular_admissible_subfamily : ∀ᶠ B : ℕ in atTop,
    ∀ (S : Finset ℕ) (ν : ℝ), (∀ n ∈ S, AdmissibleDenominator B n) → 1 / 2 ≤ ν →
      ν + 1 / 10 ≤ (∑ n ∈ S, (n : ℝ)⁻¹) → ∃ E ⊆ S, HasRegularFibers B E ∧
        ν - ((B : ℝ) ^ 140)⁻¹ ≤ (∑ n ∈ E, (n : ℝ)⁻¹) ∧ (∑ n ∈ E, (n : ℝ)⁻¹) < ν := by
  have hg : Tendsto (fun B : ℕ ↦ log (log B)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 4, hg.eventually_gt_atTop 0,
    eventually_total_prime_mass_lt (r := 28) (by decide) (by norm_num : (0 : ℝ) < 1)]
    with B hB hL hP
  intro S ν hS hν hm
  let P := (B ^ 28).primesLE
  let L := log (log (B : ℝ))
  let b (p : ℕ) := 1 / (100 * (p : ℝ) * L)
  let η := ((B : ℝ) ^ 140)⁻¹
  have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (∑ p ∈ P, b p) ≤ 1 / 50 := by
    have heq (p : ℕ) : b p = (p : ℝ)⁻¹ / (100 * L) := by
      dsimp [b]; simp only [div_eq_mul_inv, mul_inv]; ring
    simp_rw [heq]
    rw [← sum_div, div_le_iff₀ (show 0 < 100 * L by positivity)]
    change (∑ p ∈ (B ^ 28).primesLE, (p : ℝ)⁻¹) ≤ 1 / 50 * (100 * log (log B))
    linarith
  have hc : P.card ≤ B ^ 28 := by
    dsimp only [P]
    rw [Nat.primesLE_eq_filter_Ioc_zero]
    exact (card_filter_le ..).trans (by simp)
  have h2 : (P.card : ℝ) * η ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ (B : ℝ) ^ 112 := by
      exact_mod_cast hB.trans (Nat.le_self_pow (by decide : 112 ≠ 0) B)
    change _ * ((B : ℝ) ^ 140)⁻¹ ≤ _
    rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hb _) (by norm_num)]
    calc
      _ ≤ (B : ℝ) ^ 28 * 4 := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by norm_num)
      _ ≤ (B : ℝ) ^ 28 * B ^ 112 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by rw [← pow_add, one_mul]
  obtain ⟨E, hES, hlo, hup, hreg⟩ := exists_regular_subfamily_in_interval
    (S := S) (P := P) (w := fun n ↦ (n : ℝ)⁻¹) (b := b) (η := η) (ν := ν)
    (by dsimp [η]; positivity) (fun n hn ↦ ⟨by positivity, inv_anti₀ (pow_pos hb _)
      (by exact_mod_cast (hS n hn).2.1)⟩) (fun p _ ↦ by dsimp [b, L]; positivity)
    (by rw [sum_add_distrib, sum_const, nsmul_eq_mul]; linarith) (by linarith)
  refine ⟨E, hES, ?_, hlo, hup⟩
  intro q hq
  obtain ⟨n, hn, hpn⟩ := mem_biUnion.mp hq
  exact hreg q (familyPrimes_subset (fun n hn ↦ hS n (hES hn)) hq)
    ⟨n, hn, Nat.dvd_of_mem_primeFactors hpn⟩

end MathlibExt.NumberTheory.CrootUnitFractions
