/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PPML.PRandInt

open scoped ENNReal

namespace Cslib.Crypto.PPML.PRandInt

-- Both endpoint thresholds give one draw. The largest two-bit value occurs, but four cannot.
private theorem max_mem_support : 3 ∈ (idealSumLaw 1 0 2).support := by
  rw [idealSumLaw, PMF.iidTuple_uniformFintype, PMF.mem_support_map_iff]
  refine ⟨fun _ => 3, ?_, by decide⟩
  rw [PMF.mem_support_iff, PMF.uniformFintype_apply]
  simp

private theorem above_max_not_mem_support : 4 ∉ (idealSumLaw 1 1 2).support := by
  intro hs
  exact (by decide : ¬ (4 : ℤ) ≤ 1 * (2 ^ 2 - 1)) (idealSumLaw_bounds hs).2.1

-- Of the four equally likely pairs of bits, two sum to one.
private theorem two_bits_mass_one : idealSumLaw 2 1 1 1 = (2 : ℝ≥0∞)⁻¹ := by
  let pairs : Finset (Fin 2 → Fin 2) := {x | (1 : ℤ) = ∑ j, ((x j).val : ℤ)}
  have hcount : pairs.card = 2 := by decide
  rw [idealSumLaw, PMF.iidTuple_uniformFintype, PMF.map_apply, tsum_fintype]
  trans ∑ _x ∈ pairs, (Fintype.card (Fin 2 → Fin 2) : ℝ≥0∞)⁻¹
  · unfold pairs
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [PMF.uniformFintype_apply]
    congr 1
  rw [Finset.sum_const, nsmul_eq_mul, hcount, Fintype.card_pi_const, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow, pow_two, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

-- Three draws need two extra bits; the modulus need not be prime.
private theorem three_draws {s : ℤ} (hs : s ∈ (idealSumLaw 3 1 2).support) :
    s ≤ 9 ∧ s % 18 = s := by
  obtain ⟨_, hsum, _, hmod⟩ := idealSumLaw_bounds hs
  exact ⟨hsum, hmod 18 (by decide)⟩

end Cslib.Crypto.PPML.PRandInt
