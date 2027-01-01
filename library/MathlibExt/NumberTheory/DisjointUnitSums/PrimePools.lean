/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DisjointUnitSums.ReciprocalSubsets
import MathlibExt.NumberTheory.PrimeCounting.ChebyshevThetaLowerBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Primes outside a reserved set

For each fixed `C ≥ 0` the interval `(X/10, X]` contains at least
`C X^(9/10)` primes for all sufficiently large real `X`. For fixed `r`,
taking `C` equal to `cost r + 10` leaves at least `cost r · X^(9/10)` choices
after removing any set satisfying `Sparse`.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.DisjointUnitSums

open Finset Real Filter Chebyshev

/-- The primes at most `⌊X⌋₊` and strictly above `⌊X / 10⌋₊`, using natural number floors. -/
def window (X : ℝ) := ⌊X⌋₊.primesLE \ ⌊X / 10⌋₊.primesLE

/-- For real `X ≥ 0`, a natural number belongs to `window X` exactly when it is prime and lies in
`(X/10, X]`. -/
theorem mem_window {X : ℝ} (hX : 0 ≤ X) {q : ℕ} :
    q ∈ window X ↔ q.Prime ∧ X / 10 < q ∧ (q : ℝ) ≤ X := by
  rw [window, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE, Nat.le_floor_iff hX,
    Nat.le_floor_iff (by positivity)]
  grind

private theorem window_mass {X : ℝ} (hX : 3 ≤ X) :
    X / 30 ≤ (window X).card * log X := by
  have hx : 0 ≤ X := by linarith
  have h := MetaMathlibExt.chebyshev_theta_gt_one_third X hX
  have h' : theta (X / 10) ≤ 3 * (X / 10) := by
    refine (theta_le_log4_mul_x (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]) (by positivity)
  have he : theta X - theta (X / 10) = ∑ p ∈ window X, log p := by
    rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE, window, sum_sdiff_eq_sub]
    exact Nat.primesLE_mono (Nat.floor_mono (by linarith))
  have hs := sum_le_card_nsmul (window X) (fun p : ℕ => log p) (log X) fun p hp =>
    log_le_log (by exact_mod_cast ((mem_window hx).mp hp).1.pos) ((mem_window hx).mp hp).2.2
  rw [nsmul_eq_mul, ← he] at hs
  linarith

/-- For each real `C ≥ 0`, the interval `(X/10, X]` contains at least `C X^(9/10)` primes for all
sufficiently large real `X`. -/
theorem window_large (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ X : ℝ in atTop, C * X ^ ((9 : ℝ) / 10) ≤ (window X).card := by
  have h := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).const_mul_left
    (30 * C)).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h, eventually_ge_atTop 3] with X hX hx
  have hl := log_pos (by linarith : 1 < X)
  have h0 : 0 < X := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at hX
  have hh := mul_le_mul_of_nonneg_right hX (rpow_pos_of_pos h0 ((9 : ℝ) / 10)).le
  rw [← rpow_add h0, show (1 : ℝ) / 10 + 9 / 10 = 1 by norm_num, rpow_one] at hh
  apply le_of_mul_le_mul_right _ hl
  exact le_trans (by linarith) (window_mass hx)

/-- For every real `X ≥ 1`, the number of elements of `R` up to `X` is at most `10 X^(9/10)`. -/
def Sparse (R : Finset ℕ) : Prop :=
  ∀ X : ℝ, 1 ≤ X → ((R.filter fun n : ℕ => (n : ℝ) ≤ X).card : ℝ) ≤ 10 * X ^ ((9 : ℝ) / 10)

/-- For each natural number `r` and all sufficiently large real `X`, removing any sparse set `R`
from the primes in `(X/10, X]` leaves at least `(r! + r) X^(9/10)` primes. -/
theorem available (r : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ R : Finset ℕ, Sparse R →
      cost r * X ^ ((9 : ℝ) / 10) ≤ (window X \ R).card := by
  have := cost_pos r
  filter_upwards [window_large (cost r + 10) (by positivity), eventually_ge_atTop 1]
    with X hX hx
  intro R hR
  have h : window X ∩ R ⊆ R.filter fun n : ℕ => (n : ℝ) ≤ X := by
    intro n hn
    obtain ⟨h₁, h₂⟩ := mem_inter.mp hn
    exact mem_filter.mpr ⟨h₂, ((mem_window (by linarith)).mp h₁).2.2⟩
  have he := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_inter (window X) R)
  rw [Nat.cast_add] at he
  linarith [(Nat.cast_le.mpr (card_le_card h)).trans (hR X hx)]

end MathlibExt.NumberTheory.DisjointUnitSums
