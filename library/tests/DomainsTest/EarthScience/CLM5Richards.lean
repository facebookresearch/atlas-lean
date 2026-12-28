/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.CLM5Richards
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CLM5 column checks

Check a singular scalar row independently of the hydraulic law. For the columns, verify the
coefficients from the input data at both endpoints of the allowed moisture range.
-/

open Domains.EarthScience

-- The diagonal is zero. Recover the flux balance from a row without dividing by its diagonal.
example (x : ℝ) :
    2 / 1 * x = -(4 + 2 * 1 + 3 * x) + (1 + 5 * x + 2 * 3) - 1 := by
  apply (richards_interior_balance_iff (by norm_num : (0 : ℝ) < 2) one_pos
    1 x 3 4 2 3 1 5 2 1).mpr
  ring

-- Three saturated unit layers: P = 2, K = G = 1 and D = 5. Both affine fluxes are -1/2.
example :
    let r (i : ℕ) : ℝ := if i = 3 then 11 / 13 else 1 / 13
    let x : ℝ := -1 / 20
    let flux (j : ℕ) := if j = 0 then -(1 / 2 : ℝ) else if j < 3 then
      -1 + -7 * x + -3 * x else 0
    (∀ i : ℕ, 1 ≤ i → i ≤ 3 →
      ((i : ℝ) - ↑(i - 1 : ℕ)) * x = -flux (i - 1) + flux i - r i * (13 / 20)) ∧
    (1 / 2 + x) * (3 - 2) - 1 / 2 * (3 - 2) = x * (3 - 2) := by
  intro r x flux
  obtain ⟨-, hcol, -, hstore⟩ := clm5_richards_column (by decide : 2 ≤ 3) (fun i => i)
    (by simp) (by intro i lo hi; interval_cases i <;> norm_num)
    (fun i => (i : ℝ) - 1 / 2) (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ => 0)
    (fun _ => 1) (fun _ => -1) (fun _ => 1)
    (by intro i lo hi; interval_cases i <;> norm_num)
    (by intro i _ _; norm_num [Real.rpow_neg_one]) (by intros; exact one_pos)
    (fun _ => -1) (fun _ => -7) (fun _ => -3)
    (by intro j lo hi; interval_cases j <;> norm_num [Real.rpow_neg_one])
    one_pos (1 / 2) (13 / 20) (by norm_num) (fun _ => r) (fun _ => x)
  refine ⟨?_, ?_⟩
  · simp only [dite_eq_right (by norm_num : (13 / 20 : ℝ) ≠ 0), div_one] at hcol
    apply hcol.mpr
    refine ⟨?_, ?_, ?_⟩
    · norm_num [r, x]
    · norm_num [r, x]
    · intro i lo hi
      have : i = 2 := by omega
      subst i
      norm_num [r, x]
  · simpa only [show 3 - 1 = (2 : ℕ) by decide, Nat.cast_ofNat] using hstore 3 (by decide) le_rfl

-- Ice occupies half the pores. Both lower bounds are attained: θ/φ = 1/100, ψ = -10^8.
-- K = 1, G = 1, D = 500 and d = 2. Net surface input is negative and E = 0.
example :
    let b (i : ℕ) := (i : ℝ) ^ 2
    let x : ℝ := -1 / 997
    let flux (j : ℕ) := if j = 0 then -(-4 / 997 : ℝ) else if j < 2 then
      -1 + -10000000500 * x + 9999999500 * x else 0
    (∀ i : ℕ, 1 ≤ i → i ≤ 2 → (b i - b (i - 1)) * x = -flux (i - 1) + flux i) ∧
      ¬∃ i : ℕ, 2 ≤ i ∧ i ≤ 2 - 1 := by
  intro b x flux
  obtain ⟨-, hcol, htwo, -⟩ := clm5_richards_column (N := 2) le_rfl b (by norm_num [b])
    (by intro i lo hi; interval_cases i <;> norm_num [b])
    (fun i => (b (i - 1) + b i) / 2) (fun _ => 1 / 2) (fun _ => 1 / 200) (fun _ => 1 / 4)
    (fun _ => 1) (fun _ => -10 ^ 6) (fun _ => 10 ^ 13)
    (by intro i lo hi; interval_cases i <;> norm_num [b])
    (by intro i _ _; norm_num [Real.rpow_neg_one]) (by intros; norm_num)
    (fun _ => -1) (fun _ => -10000000500) (fun _ => 9999999500)
    (by
      intro j lo hi
      have : j = 1 := by omega
      subst j
      norm_num [b, Real.rpow_neg_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10)])
    one_pos (-4 / 997) 0 le_rfl (fun h => (lt_irrefl _ h).elim) (fun _ => x)
  refine ⟨?_, htwo rfl⟩
  have h := hcol.mpr ⟨by norm_num [x, b], by norm_num [x, b],
    fun i lo hi => (htwo rfl ⟨i, lo, hi⟩).elim⟩
  simpa [flux] using h
