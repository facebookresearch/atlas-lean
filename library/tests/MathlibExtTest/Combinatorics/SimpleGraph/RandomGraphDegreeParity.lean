/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RandomGraphDegreeParity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The four-vertex parity vector with edge probability one quarter -/

noncomputable section
open Finset MeasureTheory unitInterval
open MathlibExt.Combinatorics.RamseyErdosLowerBound MathlibExt.Combinatorics.RandomGraphDegreeParity
open MathlibExt.Probability.Combinatorics.RandomSubset
namespace MathlibExtTest.RandomGraphDegreeParity

private def quarter : I := ⟨1 / 4, by norm_num, by norm_num⟩
private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
private abbrev Ω := Pair 4 → Bool
private abbrev V := Finset (Fin 4)
private abbrev μ := randomSubsetLaw fun _ : Pair 4 ↦ quarter
private def weight (w : Ω) : ℕ := ∏ e, if w e then 1 else 3
private def layer (T : V) := univ.filter fun w : Ω ↦ oddSet w = T
private def tally (T : V) : ℕ := ∑ w ∈ layer T, weight w
private def profile (T : V) : ℕ :=
  if T.card = 0 then 864 else if T.card = 2 then 480 else if T.card = 4 then 352 else 0

-- Each of the 64 edge assignments contributes one unit per absent-edge choice
-- of three, with common denominator 4^6. Check all sixteen target patterns.
private lemma counts : ∀ T : V, tally T = profile T := by decide +kernel
private lemma atom (w : Ω) : μ.real {w} = (weight w : ℝ) / 4096 := by
  rw [randomSubsetLaw_real_singleton]
  have eq (e : Pair 4) : (if w e then (quarter : ℝ) else 1 - quarter) =
      (if w e then (1 : ℝ) else 3) / 4 := by cases w e <;> norm_num [quarter]
  simp_rw [eq]; rw [prod_div_distrib, prod_const]; unfold weight
  push_cast; simp only [card_univ, Fintype.card_finset_len, Fintype.card_fin]
  norm_num [Nat.choose]
private lemma all_patterns (T : V) : mass quarter T = (profile T : ℝ) / 4096 := by
  have s : {w : Ω | oddSet w = T} = (↑(layer T) : Set Ω) := by ext; simp [layer]
  unfold mass; rw [s, ← sum_measureReal_singleton]; simp_rw [atom]; rw [← sum_div, ← counts]
  norm_cast

example : mass quarter (∅ : V) = 27 / 128 ∧ mass quarter ({0, 1} : V) = 15 / 128 ∧
    mass quarter (univ : V) = 11 / 128 ∧ mass quarter ({2} : V) = 0 := by
  have c : profile (∅ : V) = 864 ∧ profile ({0, 1} : V) = 480 ∧ profile (univ : V) = 352 ∧
      profile ({2} : V) = 0 := by decide +kernel
  norm_num [all_patterns, c.1, c.2.1, c.2.2.1, c.2.2.2]

private def fairNum (T : V) : ℕ := if Even T.card then 512 else 0
private lemma fair_mass (T : V) : mass half T = (fairNum T : ℝ) / 4096 := by
  rw [fair_parity (by decide : 0 < 4) half rfl]; unfold fairNum; split_ifs <;> norm_num

example : variation 4 quarter = 11 / 128 ∧ chiSquared 4 quarter = 19 / 256 := by
  constructor
  · have total : (∑ T : V, |(profile T : ℤ) - (fairNum T : ℤ)|) = 704 := by decide +kernel
    have eq (T : V) : |mass quarter T - mass half T| =
        (|(profile T : ℤ) - (fairNum T : ℤ)| : ℤ) / (4096 : ℝ) := by
      rw [all_patterns, fair_mass, ← sub_div, abs_div]; push_cast; norm_num
    change (∑ T : V, |mass quarter T - mass half T|) / 2 = _
    simp_rw [eq]; rw [← sum_div, ← Int.cast_sum, total]; norm_num
  · rw [chiSquared_eq (by decide : 0 < 4), show Ioo 0 4 = ({1, 2, 3} : Finset ℕ) by decide]
    norm_num [quarter, Nat.choose]

example : (∫ w, signSum (oddSet w) ∂μ) = 1 / 2 ∧ (∫ w, signSum (oddSet w) ^ 2 ∂μ) = 19 / 4 := by
  have h := sign_moments 4 quarter
  norm_num [quarter] at h; exact h


-- Check both sides of the constant 1/4 on concrete admissible edge probabilities.
private def schedule (c : ℕ) (hc : 1 ≤ c) (n : ℕ) : I := by
  by_cases hn : n = 0
  · exact 0
  · have N : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
    have C : (1 : ℝ) ≤ c := by exact_mod_cast hc
    have pos : 0 < (c : ℝ) * n := mul_pos (zero_lt_one.trans_le C) (zero_lt_one.trans_le N)
    exact ⟨Real.log n / (c * n), div_nonneg (Real.log_nonneg N) pos.le, (div_le_one pos).mpr (by
      have u := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le N)
      nlinarith [mul_nonneg (sub_nonneg.mpr C) (zero_lt_one.trans_le N).le])⟩
private lemma speed (c : ℕ) (hc : 1 ≤ c) :
    Filter.Tendsto (fun n : ℕ ↦ 4 * n * (schedule c hc n : ℝ) / Real.log n)
      Filter.atTop (nhds (4 / (c : ℝ))) := by
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have N : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have C : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  simp [schedule, show n ≠ 0 by omega]
  field_simp [(Real.log_pos N).ne', (zero_lt_one.trans N).ne']
example : Filter.Tendsto (fun n ↦ variation n (schedule 8 (by decide) n)) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun n ↦ variation n (schedule 2 (by decide) n)) Filter.atTop (nhds 0) :=
  ⟨below_cutoff _ _ (by norm_num : (4 : ℝ) / (8 : ℕ) < 1) (speed 8 (by decide)),
   above_cutoff _ _ (by norm_num : 1 < (4 : ℝ) / (2 : ℕ)) (speed 2 (by decide))⟩

end MathlibExtTest.RandomGraphDegreeParity
