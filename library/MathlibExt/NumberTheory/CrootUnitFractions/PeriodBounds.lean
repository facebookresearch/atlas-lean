/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.BlockExtraction
public import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.NumberTheory.Primorial

/-!
# Controlling the period of the generating product

The least common multiple of squarefree smooth denominators divides the corresponding
primorial. A core has mass at least one and denominators at least `B^140`, so the number
of all subsets greatly exceeds the period.
-/

open Finset

namespace MathlibExt.NumberTheory.CrootUnitFractions

/-- Any common integer multiple of a family of natural denominators is divisible by their
natural least common multiple, including when the common multiple is negative or zero. -/
public theorem lcm_dvd_integer {D : Finset ℕ} {w : ℤ} (hw : ∀ n ∈ D, (n : ℤ) ∣ w) :
    ((D.lcm id : ℕ) : ℤ) ∣ w := by
  apply Int.natAbs_dvd_natAbs.mp
  change D.lcm id ∣ w.natAbs
  exact lcm_dvd fun n hn ↦ by simpa using Int.natAbs_dvd_natAbs.mpr (hw n hn)

private theorem lcm_le_four_pow {B : ℕ} {D : Finset ℕ} (hD : ∀ n ∈ D, AdmissibleDenominator B n) :
    D.lcm id ≤ 4 ^ B ^ 28 := by
  have hdiv : D.lcm id ∣ primorial (B ^ 28) := by
    apply Finset.lcm_dvd
    intro n hn
    have hs := (hD n hn).1
    change n ∣ _
    rw [← Nat.prod_primeFactors_of_squarefree hs,
      Nat.prod_primeFactors_dvd_iff (primorial_ne_zero _), primeFactors_primorial]
    exact fun p hp ↦ Nat.mem_primesLE.mpr ⟨(hD n hn).2.2.2.1 p hp, Nat.prime_of_mem_primeFactors hp⟩
  exact (Nat.le_of_dvd (primorial_pos _) hdiv).trans (primorial_le_four_pow _)

/-- For an admissible interval core at `B ≥ 4`, its period `P` is positive, at least `B^140`,
at most `4^(B^28)`, and strictly less than half its number of subsets. -/
public theorem intervalCore_period_bounds {B : ℕ} {D : Finset ℕ} (hB : 4 ≤ B)
    (hD : ∀ n ∈ D, AdmissibleDenominator B n) (hc : IsIntervalCore B D) :
    0 < D.lcm id ∧ B ^ 140 ≤ D.lcm id ∧ D.lcm id ≤ 4 ^ B ^ 28 ∧ 2 * D.lcm id < 2 ^ D.card := by
  have hB₀ : 0 < B := by omega
  have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr hB₀
  have h4 : (4 : ℝ) ≤ (B : ℝ) ^ 140 := by
    exact_mod_cast hB.trans (Nat.le_self_pow (by decide : 140 ≠ 0) B)
  have hη : ((B : ℝ) ^ 140)⁻¹ ≤ 1 / 4 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  have hmass : 1 ≤ ∑ n ∈ D, (n : ℝ)⁻¹ := by linarith [hc.1]
  have hsum := D.sum_le_card_nsmul (fun n ↦ (n : ℝ)⁻¹) ((B : ℝ) ^ 140)⁻¹
    fun n hn ↦ inv_anti₀ (pow_pos hb _) (by exact_mod_cast (hD n hn).2.1)
  rw [nsmul_eq_mul, ← div_eq_mul_inv] at hsum
  have hcard : B ^ 140 ≤ D.card := by
    exact_mod_cast (one_le_div (pow_pos hb _)).mp (hmass.trans hsum)
  have hP : 0 < D.lcm id := Nat.pos_of_ne_zero <| lcm_ne_zero_iff.mpr fun n hn ↦ (hD n hn).1.ne_zero
  obtain ⟨n, hn⟩ := card_pos.mp ((pow_pos hB₀ 140).trans_le hcard)
  have hlow := (hD n hn).2.1.trans (Nat.le_of_dvd hP (dvd_lcm (f := id) hn))
  refine ⟨hP, hlow, lcm_le_four_pow hD, ?_⟩
  have hmul : 4 * B ^ 28 ≤ B ^ 140 := by
    rw [show B ^ 140 = B ^ 112 * B ^ 28 by rw [← pow_add]]
    exact Nat.mul_le_mul_right _ (hB.trans (Nat.le_self_pow (by decide) B))
  have hpo := pow_pos hB₀ 28
  calc
    _ ≤ 2 * (4 ^ B ^ 28) := Nat.mul_le_mul_left 2 (lcm_le_four_pow hD)
    _ = 2 ^ (2 * B ^ 28 + 1) := by rw [pow_succ' 2 (2 * B ^ 28), pow_mul 2 2 (B ^ 28)]; rfl
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

end MathlibExt.NumberTheory.CrootUnitFractions
