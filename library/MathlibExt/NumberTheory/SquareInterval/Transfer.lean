/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquareInterval.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transfer from logarithmic prime mass to sieve density

Bounds on the logarithmic prime mass control the change in the density times a shifted mass
at each prime cutoff. This propagates two bounds from the cutoff `65536`.
-/

namespace Nat.SquareInterval

open Finset

private theorem prime_factor_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp')).2 hp')

/-- At a prime cutoff the density acquires the factor for the new prime. -/
public theorem density_succ_prime {n : ℕ} (hp : (n + 1).Prime) :
    density (n + 1) = density n * (1 - 1 / ((n + 1 : ℕ) : ℝ)) := by
  unfold density
  rw [primesLE_succ, ite_eq_left hp, prod_insert (notMem_primesLE n), mul_comm]

/-- The density is unchanged at a nonprime cutoff. -/
public theorem density_succ_not_prime {n : ℕ} (hp : ¬ (n + 1).Prime) :
    density (n + 1) = density n := by
  simp only [density, primesLE_succ, ite_eq_right hp]

/-- The sieve density is positive at every cutoff. -/
public theorem density_pos (n : ℕ) : 0 < density n := by
  unfold density
  exact prod_pos fun _ hp => prime_factor_pos (prime_of_mem_primesLE hp)

/-- At a prime cutoff the height is divided by the factor for the new prime. -/
public theorem height_succ_prime {n : ℕ} (hp : (n + 1).Prime) :
    height (n + 1) = height n / (1 - 1 / ((n + 1 : ℕ) : ℝ)) := by
  rw [height, height, density_succ_prime hp, div_mul_eq_div_div]

/-- The normalized reciprocal density is monotone in the cutoff. -/
public theorem height_mono : Monotone height := by
  intro m n hmn
  unfold height
  refine div_le_div_of_nonneg_left (by norm_num) (density_pos n) ?_
  unfold density
  exact prod_le_prod_of_subset_of_le_one₀ (primesLE_mono hmn)
    (fun _ hp => (prime_factor_pos (prime_of_mem_primesLE hp)).le)
    (fun _ _ _ => sub_le_self _ (by positivity))

/-- The normalized reciprocal density is positive at every cutoff. -/
public theorem height_pos (n : ℕ) : 0 < height n := by
  unfold height
  exact _root_.div_pos (by norm_num : (0 : ℝ) < 0.585) (density_pos n)

private theorem logMass_succ_prime {n : ℕ} (hp : (n + 1).Prime) :
    logMass (n + 1) = logMass n + Real.log ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) := by
  unfold logMass
  rw [primesLE_succ, ite_eq_left hp, sum_insert (notMem_primesLE n), add_comm]

private theorem logMass_succ_not_prime {n : ℕ} (hp : ¬ (n + 1).Prime) :
    logMass (n + 1) = logMass n := by
  simp only [logMass, primesLE_succ, ite_eq_right hp]

/-- The change in density times shifted mass when the cutoff includes a new prime. -/
private theorem density_logMass_succ_prime {n : ℕ} (hp : (n + 1).Prime) (c : ℝ) :
    density (n + 1) * (logMass (n + 1) + c) = density n * (logMass n + c) +
      density n / ((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - (logMass n + c)) := by
  have hp₀ : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp₁ : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hp.one_lt
  rw [density_succ_prime hp, logMass_succ_prime hp]
  field_simp [hp₀.ne', sub_ne_zero.mpr hp₁.ne']
  ring

/-- Suppose `log (n + 1) - 1 ≤ logMass n ≤ log n + 0.22` for `n ≥ 65536`.
At `n = 65536`, assume `density n * (logMass n + 1) ≤ 0.585` and
`0.518 ≤ density n * (logMass n - 0.22)`. Then `density n * log (n + 1)` lies in
`[0.518, 0.585]` for every `n ≥ 65536`. -/
public theorem density_log_of_mass
    (bounds : ∀ n : ℕ, 65536 ≤ n →
      Real.log (n + 1 : ℝ) - 1 ≤ logMass n ∧ logMass n ≤ Real.log n + 0.22)
    (anchor : density 65536 * (logMass 65536 + 1) ≤ 0.585 ∧
      0.518 ≤ density 65536 * (logMass 65536 - 0.22)) (n : ℕ) (hn : 65536 ≤ n) :
    0.518 ≤ density n * Real.log (n + 1 : ℝ) ∧ density n * Real.log (n + 1 : ℝ) ≤ 0.585 := by
  have log_le_succ {k : ℕ} (hk : 65536 ≤ k) : Real.log (k : ℝ) ≤ Real.log (k + 1 : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (le_add_of_nonneg_right zero_le_one)
  have invariant (k : ℕ) (hk : 65536 ≤ k) :
      density k * (logMass k + 1) ≤ 0.585 ∧ 0.518 ≤ density k * (logMass k - 0.22) := by
    induction k, hk using Nat.le_induction with
    | base => exact anchor
    | succ k hk ih =>
      by_cases hp : (k + 1).Prime
      · have hfactor : 0 ≤ density k / ((k + 1 : ℕ) : ℝ) :=
          div_nonneg (density_pos k).le (Nat.cast_nonneg _)
        obtain ⟨hmassLower, hmassUpper⟩ := bounds k hk
        have hupper : Real.log ((k + 1 : ℕ) : ℝ) - (logMass k + 1) ≤ 0 := by
          rw [Nat.cast_add, Nat.cast_one]
          linarith only [hmassLower]
        have hlower : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) - (logMass k + -0.22) := by
          rw [Nat.cast_add, Nat.cast_one]
          linarith only [hmassUpper, log_le_succ hk]
        constructor
        · rw [density_logMass_succ_prime hp 1]
          linarith only [ih.1, mul_nonpos_of_nonneg_of_nonpos hfactor hupper]
        · rw [sub_eq_add_neg, density_logMass_succ_prime hp (-0.22)]
          linarith only [ih.2, mul_nonneg hfactor hlower]
      · simpa only [density_succ_not_prime hp, logMass_succ_not_prime hp] using ih
  obtain ⟨hupper, hlower⟩ := invariant n hn
  obtain ⟨hmassLower, hmassUpper⟩ := bounds n hn
  have hd := (density_pos n).le
  constructor
  · refine hlower.trans (mul_le_mul_of_nonneg_left ?_ hd)
    linarith only [hmassUpper, log_le_succ hn]
  · refine (mul_le_mul_of_nonneg_left ?_ hd).trans hupper
    linarith only [hmassLower]

end Nat.SquareInterval
