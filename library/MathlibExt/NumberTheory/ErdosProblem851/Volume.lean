/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosProblem851.ShiftSieve
import MathlibExt.NumberTheory.GapCover.RandomResidues
import MathlibExt.NumberTheory.PrimeCounting.CalzadoShiftedPrimes
import Mathlib.Tactic

/-! # Size of the one-shift sieve density at a double-exponential cutoff -/

namespace MathlibExt.NumberTheory.Romanoff

open Finset Brun

private noncomputable def factor (p : ℕ) : ℝ := 1 - (p : ℝ)⁻¹

private theorem factor_pos {p : ℕ} (hp : p.Prime) : 0 < factor p :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))

private theorem factor_inv {p : ℕ} (hp : p.Prime) : (factor p)⁻¹ = (p : ℝ) / (p - 1 : ℝ) := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  unfold factor
  field_simp

/-- **Positivity of the sieve volume.** The finite product of $1-1/p$ over the sieve primes
is strictly positive, including when there are no such primes. -/
public theorem volume_pos (y J : ℕ) : 0 < volume y J := by
  simpa only [volume, GapCover.survival, one_div] using
    (GapCover.survival_bounds (S := sievePrimes y J) fun _ hp ↦
      (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).one_lt).1

private theorem log_cutoff (J : ℕ) : Real.log (cutoff J : ℝ) = (2 : ℝ) ^ J * Real.log 2 := by
  simp [cutoff, Real.log_pow]

/-- **Uniform lower volume bound.** Some absolute $c>0$ satisfies $c\le2^J V(y,J)$ for every
lower cutoff $y$ and every block index $J$. -/
public theorem exists_le_scaled_volume : ∃ c : ℝ, 0 < c ∧ ∀ y J : ℕ, c ≤ 2 ^ J * volume y J := by
  obtain ⟨C, hC, hM⟩ := DuffinSchaeffer.prod_primesLE_div_sub_one_le_mul_log
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(C * Real.log 2)⁻¹, by positivity, fun y J ↦ ?_⟩
  have hsub : sievePrimes y J ⊆ Nat.primesLE (cutoff J) := filter_subset ..
  have h : (volume y J)⁻¹ ≤ C * Real.log (cutoff J) := by
    change (∏ p ∈ sievePrimes y J, factor p)⁻¹ ≤ _
    rw [← prod_inv_distrib]
    refine (prod_le_prod_of_subset_of_one_le₀ hsub (fun p hp ↦ (inv_pos.mpr (factor_pos
      (Nat.prime_of_mem_primesLE (hsub hp)))).le) (fun p hp _ ↦ ?_)).trans ?_
    · apply one_le_inv₀ (factor_pos (Nat.prime_of_mem_primesLE hp)) |>.mpr
      dsimp [factor]; linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p)]
    · rw [prod_congr rfl (fun p hp ↦ factor_inv (Nat.prime_of_mem_primesLE hp))]
      exact hM _ (Nat.le_self_pow (by positivity) _)
  rw [log_cutoff, inv_le_iff_one_le_mul₀ (volume_pos _ _)] at h
  rw [inv_le_iff_one_le_mul₀ (mul_pos hC hl)]
  linarith

/-- **Upper volume bound for odd sieve primes.** Removing the prime two from the sieve gives
$2^J V(2,J)\le 2/\log 2$ for every $J$. -/
public theorem scaled_volume_two_le (J : ℕ) : 2 ^ J * volume 2 J ≤ 2 / Real.log 2 := by
  let Z := cutoff J
  have hz : 2 ≤ Z := Nat.le_self_pow (by positivity) 2
  have hsplit : Nat.primesLE Z = insert 2 (sievePrimes 2 J) := by
    ext p
    simp only [sievePrimes, mem_insert, mem_filter, Nat.mem_primesLE, Z]
    constructor
    · rintro ⟨hpZ, hpr⟩; have h := hpr.two_le; grind
    · rintro (rfl | ⟨h, _⟩)
      · exact ⟨hz, Nat.prime_two⟩
      · exact h
  have h := (Real.log_le_log (by positivity : 0 < (Z : ℝ)) (by linarith : (Z : ℝ) ≤ Z + 1)).trans
    (MetaMathlibExt.calzado_shifted_primes_sifted_multiple_le.harmonic_le_product Z)
  rw [hsplit, prod_insert (by simp [sievePrimes]), prod_inv_distrib] at h
  change Real.log (cutoff J : ℝ) ≤ (factor 2)⁻¹ * (volume 2 J)⁻¹ at h
  norm_num [factor] at h
  rw [log_cutoff, ← div_eq_mul_inv, le_div_iff₀ (volume_pos _ _)] at h
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr (by linarith)

end MathlibExt.NumberTheory.Romanoff
