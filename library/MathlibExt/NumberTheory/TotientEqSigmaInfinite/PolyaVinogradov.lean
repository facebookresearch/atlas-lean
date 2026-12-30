/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Module
import Mathlib.NumberTheory.LSeries.Nonvanishing
import MathlibExt.NumberTheory.LSeries.Burgess.Completion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pólya–Vinogradov bounds for ordinary and log-weighted sums at prime moduli
-/

namespace MathlibExt.NumberTheory.TotientEqSigmaInfinite

open Finset
open scoped Real

/-- Every nontrivial complex Dirichlet character modulo a prime is primitive. -/
public theorem isPrimitive_of_prime_of_ne_one {r : ℕ} (hr : r.Prime)
    {χ : DirichletCharacter ℂ r} (hχ : χ ≠ 1) : χ.IsPrimitive := by
  let : NeZero r := ⟨hr.ne_zero⟩
  rw [DirichletCharacter.isPrimitive_def]
  exact ((Nat.dvd_prime hr).mp χ.conductor_dvd_level).resolve_left
    (DirichletCharacter.eq_one_iff_conductor_eq_one.not.mp hχ)

/-- Pólya–Vinogradov for a prime modulus `r`: a nontrivial character `χ` modulo `r` has
`‖∑_{M ≤ n < M + N} χ(n)‖ ≤ √r (1 + log r)`. -/
public theorem polya_vinogradov_prime {r : ℕ} (hr : r.Prime) (χ : DirichletCharacter ℂ r)
    (hχ : χ ≠ 1) (M N : ℕ) :
    ‖∑ n ∈ Finset.Ico M (M + N), χ n‖ ≤ Real.sqrt r * (1 + Real.log r) := by
  let : NeZero r := ⟨hr.ne_zero⟩
  have hp := isPrimitive_of_prime_of_ne_one hr hχ
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simpa only [Nat.cast_add] using hp.norm_interval_le hχ (M : ZMod r) N

/-- Logarithmically weighted Pólya–Vinogradov for a prime modulus `r` and a nontrivial character
`χ` modulo `r`: `‖∑_{n ≤ N} χ(n) log n‖ ≤ 2 √r (1 + log r) log (N + 1)`. -/
public theorem polya_vinogradov_log {r : ℕ} (hr : r.Prime) (χ : DirichletCharacter ℂ r)
    (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.range (N + 1), χ n * (Real.log n : ℂ)‖ ≤
      2 * Real.sqrt r * (1 + Real.log r) * Real.log (N + 1) := by
  let B := Real.sqrt r * (1 + Real.log r)
  let S (k : ℕ) := ∑ n ∈ range k, χ n
  let L (k : ℕ) := Real.log k
  have hS (k : ℕ) : ‖S k‖ ≤ B := by
    simpa only [S, B, zero_add, ← range_eq_Ico] using polya_vinogradov_prime hr χ hχ 0 k
  have hL (k : ℕ) : L k ≤ L (k + 1) := by
    by_cases hk : k = 0
    · simp [hk, L]
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) (by simp)
  have hparts : (∑ n ∈ range (N + 1), χ n * (Real.log n : ℂ)) =
      S (N + 1) * (L N : ℂ) - ∑ k ∈ range N, S (k + 1) * ((L (k + 1) - L k : ℝ) : ℂ) := by
    simpa only [smul_eq_mul, Nat.add_sub_cancel, Complex.ofReal_sub, S, L] using
      sum_range_by_parts' (fun n => χ n) (fun n => (L n : ℂ)) (N + 1)
  rw [hparts]
  calc
    _ ≤ ‖S (N + 1) * (L N : ℂ)‖ +
        ‖∑ k ∈ range N, S (k + 1) * ((L (k + 1) - L k : ℝ) : ℂ)‖ := norm_sub_le ..
    _ ≤ B * L N + ∑ k ∈ range N, B * (L (k + 1) - L k) := by
      apply add_le_add
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg N)]
        exact mul_le_mul_of_nonneg_right (hS _) (Real.log_natCast_nonneg N)
      · apply norm_sum_le_of_le
        intro k _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hL k))]
        exact mul_le_mul_of_nonneg_right (hS _) (sub_nonneg.mpr (hL k))
    _ = 2 * B * L N := by
      rw [← mul_sum, sum_range_sub, show L 0 = 0 by simp [L]]
      ring
    _ ≤ 2 * B * L (N + 1) := mul_le_mul_of_nonneg_left (hL N) (by unfold B; positivity)
    _ = _ := by unfold B L; rw [Nat.cast_add, Nat.cast_one]; ring

end MathlibExt.NumberTheory.TotientEqSigmaInfinite
