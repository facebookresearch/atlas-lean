/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.LargeFrequencies
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Large balanced frequencies of an interval core

The centered window lies strictly between consecutive multiples of the period. The
interval property therefore forces more than `B^111` missed denominators. The resulting
exponential saving dominates twice the period.
-/

open Finset Real

namespace MathlibExt.NumberTheory.CrootUnitFractions

private theorem exp_saving_le {B P : ℕ} (hB : 4 ≤ B) (hP : 0 < P) (hmax : P ≤ 4 ^ B ^ 28) :
    exp (-((B : ℝ) ^ 31 / 2)) ≤ 1 / (2 * P) := by
  have h2 := exp_one_gt_two.le
  have h4 : (4 : ℝ) ≤ exp 2 := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2 : ℝ)) h2 2
    rw [← exp_nat_mul] at h
    norm_num at h ⊢
    exact h
  have hp' : (P : ℝ) ≤ (4 : ℝ) ^ (B ^ 28) := by exact_mod_cast hmax
  have hb₀ : 0 < B := by omega
  have h28 : (1 : ℝ) ≤ (B : ℝ) ^ 28 := by exact_mod_cast Nat.one_le_pow 28 B hb₀
  have h8 : (8 : ℝ) ≤ (B : ℝ) ^ 3 := by
    exact_mod_cast (show 8 ≤ B ^ 3 from Nat.pow_le_pow_left (by omega : 2 ≤ B) 3)
  have hrate : 1 + (↑(B ^ 28 : ℕ) : ℝ) * 2 ≤ (B : ℝ) ^ 31 / 2 := by
    rw [Nat.cast_pow, show (B : ℝ) ^ 31 = B ^ 28 * B ^ 3 by ring]
    nlinarith [mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ (B : ℝ) ^ 28)]
  rw [exp_neg, one_div]
  apply inv_anti₀ (by positivity)
  calc
    _ ≤ exp 1 * exp 2 ^ (B ^ 28) :=
      mul_le_mul h2 (hp'.trans (pow_le_pow_left₀ (by norm_num) h4 _)) (by positivity) (exp_pos _).le
    _ = exp (1 + (↑(B ^ 28 : ℕ) : ℝ) * 2) := by rw [exp_add, exp_nat_mul]
    _ ≤ _ := exp_le_exp.mpr hrate

/-- For an admissible interval core at `B ≥ 4`, every integer frequency `h` in the range
`B^140 < 6*|h|`, `2*|h| ≤ P`, where `P` is the least common multiple of the core, has
exponential product of norm at most `2^|D|/(2P)`. -/
public theorem norm_exponentialProduct_le_large {B : ℕ} {D : Finset ℕ} {h : ℤ} (hB : 4 ≤ B)
    (hD : ∀ n ∈ D, AdmissibleDenominator B n) (hc : IsIntervalCore B D)
    (hl : B ^ 140 < 6 * h.natAbs) (hu : 2 * h.natAbs ≤ D.lcm id) :
    ‖exponentialProduct D h‖ ≤ 2 ^ D.card / (2 * (D.lcm id : ℕ) : ℝ) := by
  obtain ⟨hP, hLP, hUP, _⟩ := intervalCore_period_bounds hB hD hc
  have hB₀ : 0 < B := by omega
  have h3 : 3 * B ^ 105 ≤ B ^ 140 := by
    rw [show B ^ 140 = B ^ 35 * B ^ 105 by rw [← pow_add]]
    exact Nat.mul_le_mul_right _ ((by omega : 3 ≤ B).trans (Nat.le_self_pow (by decide) B))
  have hd := pow_pos hB₀ 105
  let W := centeredWindow h (B ^ 105)
  have hmiss : B ^ 111 ≤ (missed D W).card := by
    by_contra! hf
    obtain ⟨w, hw, hall⟩ := hc.2.2 W hf.le (fun _ hx _ hy ↦ centeredWindow_diameter hx hy)
    exact not_dvd_of_mem_centeredWindow hw (by omega) hu (by omega) (lcm_dvd_integer hall)
  have hnorm := norm_exponentialProduct_le_of_missed hB₀ hD hmiss
  exact hnorm.trans ((mul_le_mul_of_nonneg_left (exp_saving_le hB hP hUP) (by positivity)).trans_eq
    (mul_one_div ..))

end MathlibExt.NumberTheory.CrootUnitFractions
