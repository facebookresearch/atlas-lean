/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Positivity

/-!
# Independence of the two positive real units

The nonrational coefficient of a positive power of either unit is strictly positive. If the
powers coincided then squaring the difference of their radical terms would make $\sqrt{693}$
rational.
-/

namespace MetaMathlibExt.StarkHeegner

private theorem positive_power_coefficients (A B D : ℚ) (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    (n : ℕ) : ∃ u v : ℚ, 0 < u ∧ 0 < v ∧
      ((A : ℝ) + B * Real.sqrt D) ^ (n + 1) = u + v * Real.sqrt D := by
  induction n with
  | zero => exact ⟨A, B, hA, hB, by simp⟩
  | succ n ih =>
    obtain ⟨u, v, hu, hv, he⟩ := ih
    refine ⟨u * A + v * B * D, u * B + v * A, by positivity, by positivity, ?_⟩
    rw [pow_succ, he]
    push_cast
    linear_combination (v : ℝ) * B * Real.sq_sqrt (by exact_mod_cast hD.le : 0 ≤ (D : ℝ))

/-- **Independence of positive powers of the two units.** For positive integers $a,q$,
$a\log((5+\sqrt{21})/2)\ne q\log(23+4\sqrt{33})$.

Source: [OpenMaths, *Class numbers II: class number one (and two)* (§2,
Lemma 18.3)][openmaths2026classnumbersii]. -/
public theorem positive_unit_logs_ne (a q : ℕ) (ha : 0 < a) (hq : 0 < q) :
    (a : ℝ) * Real.log ((5 + Real.sqrt 21) / 2) ≠ q * Real.log (23 + 4 * Real.sqrt 33) := by
  intro he
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [← Real.log_pow, ← Real.log_pow] at he
  have hp := Real.log_injOn_pos (pow_pos (by positivity) (i + 1))
    (pow_pos (by positivity) (j + 1)) he
  obtain ⟨u, v, -, hv, h1⟩ := positive_power_coefficients (5 / 2) (1 / 2) 21
    (by norm_num) (by norm_num) (by norm_num) i
  obtain ⟨w, z, -, hz, h2⟩ := positive_power_coefficients 23 4 33 (by norm_num) (by norm_num)
    (by norm_num) j
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at h1 h2
  rw [show (5 + Real.sqrt 21) / 2 = 5 / 2 + 1 / 2 * Real.sqrt 21 by ring, h1, h2] at hp
  have hd : (u : ℝ) - w = z * Real.sqrt 33 - v * Real.sqrt 21 := by linarith only [hp]
  have hi : Irrational (Real.sqrt 693) := by norm_num
  apply hi.ne_rat ((21 * v ^ 2 + 33 * z ^ 2 - (u - w) ^ 2) / (2 * v * z))
  push_cast
  rw [eq_div_iff (by positivity), show (693 : ℝ) = 21 * 33 by norm_num, Real.sqrt_mul (by norm_num)]
  linear_combination (congrArg (fun x : ℝ ↦ x ^ 2) hd) +
    (v : ℝ) ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21) +
    (z : ℝ) ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)

end MetaMathlibExt.StarkHeegner
