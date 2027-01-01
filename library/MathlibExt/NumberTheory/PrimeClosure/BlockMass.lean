/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.RoughSandwich
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds
import MathlibExt.NumberTheory.SmoothNumbers.ReciprocalSumLowerBound
import Mathlib.Tactic

/-!
# Reciprocal mass of one sieve block

There is an absolute bound for the reciprocal sum on any finite set of primes in `(√Y,Y]` for
`Y ≥ 1`. For `Y ≥ 2` the finite Euler product over all primes through `Y` is at most
`C / log Y` for some absolute `C > 0`.
-/

open Finset Real

namespace MathlibExt.NumberTheory.PrimeClosure

private theorem local_bounds {p : ℕ} (hp : p.Prime) :
    0 < 1 - (p : ℝ)⁻¹ ∧ -2 * (p : ℝ)⁻¹ ≤ log (1 - (p : ℝ)⁻¹) := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have he : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) h
  have h₀ : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  refine ⟨h₀, le_trans ?_ (one_sub_inv_le_log_of_pos h₀)⟩
  have h₁ : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 1 + 2 * (p : ℝ)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ h₀]
    nlinarith
  linarith

/-- For a finite set `S` of primes, the product `∏ p ∈ S, (1 - 1/p)` is at most
one and at least the exponential of minus twice the sum of their reciprocals. -/
public theorem survival_bounds (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) :
    exp (-2 * ∑ p ∈ S, (p : ℝ)⁻¹) ≤ (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) ∧
      (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) ≤ 1 := by
  have hs : 0 < (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) := prod_pos fun p h => (local_bounds (hp p h)).1
  refine ⟨?_, ?_⟩
  · rw [← log_le_log_iff (exp_pos _) hs, log_exp, log_prod
      (fun p h => (local_bounds (hp p h)).1.ne'), mul_sum]
    exact sum_le_sum fun p h => (local_bounds (hp p h)).2
  · exact prod_le_one₀ (fun p h => (local_bounds (hp p h)).1.le)
      fun p _ => sub_le_self _ (by positivity)

/-- There is an absolute bound `C ≥ 1` for the reciprocal sum on every finite
set of primes contained in `(√Y,Y]` for any real `Y ≥ 1`, by
`Nat.sum_primesLE_sdiff_inv_le_log_div`. -/
public theorem prime_block_mass :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ √Y < (p : ℝ) ∧ (p : ℝ) ≤ Y) →
        ∑ p ∈ S, (p : ℝ)⁻¹ ≤ C := by
  refine ⟨16, by norm_num, fun Y hy S hs => ?_⟩
  rcases hy.eq_or_lt with rfl | hy'
  · have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
      (hs p hp).2.1.not_ge (by simpa using (hs p hp).2.2)
    simp [he]
  have hi : S ⊆ ⌊Y⌋₊.primesLE \ ⌊√Y⌋₊.primesLE := by
    intro p hp
    obtain ⟨hpp, hlo, hhi⟩ := hs p hp
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hhi, hpp⟩,
      fun hmem => (Nat.floor_lt (sqrt_nonneg _)).mpr hlo |>.not_ge (Nat.mem_primesLE.mp hmem).1⟩
  have hr : 1 < √Y := by nlinarith [sqrt_nonneg Y, sq_sqrt (by linarith : 0 ≤ Y)]
  refine (sum_le_sum_of_subset_of_nonneg hi (by intros; positivity)).trans
    ((Nat.sum_primesLE_sdiff_inv_le_log_div hr hy).trans ?_)
  rw [div_le_iff₀ (log_pos hr), log_sqrt (by linarith)]
  linarith

/-- There is an absolute `C > 0` such that for every real `Y ≥ 2` the product
of `1 - 1/p` over the primes `p ≤ Y` is at most `C / log Y`. Apply
`Nat.log_mul_prod_one_sub_inv_le_sum_inv_factoredNumbers` to `∅`. -/
public theorem survival_primesLE :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y →
      (∏ p ∈ ⌊Y⌋₊.primesLE, (1 - (p : ℝ)⁻¹)) ≤ C / log Y := by
  refine ⟨1, one_pos, fun Y hy => ?_⟩
  rw [le_div_iff₀ (log_pos (by linarith)), mul_comm]
  have hn : 1 ≤ ⌊Y⌋₊ := (Nat.one_le_floor_iff Y).mpr (by linarith)
  have hf : (Icc 1 ⌊Y⌋₊).filter (· ∈ Nat.factoredNumbers ∅) = {1} := by
    ext n
    simp [Nat.factoredNumbers_empty]
    grind
  have h :=
    Nat.log_mul_prod_one_sub_inv_le_sum_inv_factoredNumbers (by linarith : 0 ≤ Y) ∅
  rw [hf] at h
  simpa using h

end MathlibExt.NumberTheory.PrimeClosure
