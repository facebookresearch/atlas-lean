/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlahutArimoto
import MathlibExt.InformationTheory.InformationMeasures
import Mathlib.Tactic

-- Regression test for the distinction between convergence and monotonicity of the upper
-- estimate in Polyanskiy and Wu, §5.6, (5.29). The first update increases the estimate.

noncomputable section
open InformationTheory Finset Real
open scoped ENNReal
namespace RawUpperTest

private def θ : Fin 3 → ℝ := ![0, 1 / 4, 3 / 4]
private lemma θ_mem (i : Fin 3) : 0 ≤ θ i ∧ θ i ≤ 1 := by fin_cases i <;> norm_num [θ]
private def W (i : Fin 3) : PMF Bool := PMF.ofFintype
  (fun b ↦ ENNReal.ofReal (if b then θ i else 1 - θ i)) (by
    rw [Fintype.sum_bool]; change ENNReal.ofReal (θ i) + ENNReal.ofReal (1 - θ i) = 1
    rw [← ENNReal.ofReal_add (θ_mem i).1 (sub_nonneg.mpr (θ_mem i).2)]; simp)
private def P₀ : PMF (Fin 3) := PMF.ofFintype (fun _ ↦ ENNReal.ofReal (1 / 3)) (by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by norm_num), Fin.sum_univ_three]; norm_num)
private lemma p₀_mass (i : Fin 3) : (P₀ i).toReal = 1 / 3 := by norm_num [P₀]
private def q (P : PMF (Fin 3)) := ((P.bind W) true).toReal
private def D (p z : ℝ) := p * log (p / z) + (1 - p) * log ((1 - p) / (1 - z))
private lemma d_zero (z : ℝ) : D 0 z = log (1 / (1 - z)) := by simp [D]

private lemma q_eq (P : PMF (Fin 3)) : q P = ∑ i, (P i).toReal * (θ i : ℝ) := by
  simp only [q, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun i _ ↦
    ENNReal.mul_ne_top (P.apply_ne_top i) ((W i).apply_ne_top true)), ENNReal.toReal_mul]
  simp [W, ENNReal.toReal_ofReal (θ_mem _).1]

/-- The actual KL score equals the scalar two-atom formula for interior output. -/
private lemma score_eq (P : PMF (Fin 3)) (h₀ : 0 < q P) (h₁ : q P < 1) (i : Fin 3) :
    BlahutArimoto.score W P i = D (θ i) (q P) := by
  let v := P.bind W
  have hv : (v false).toReal = 1 - q P := by
    have h := congrArg ENNReal.toReal v.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool, ENNReal.toReal_add (v.apply_ne_top _) (v.apply_ne_top _),
      ENNReal.toReal_one] at h
    change (v false).toReal = 1 - (v true).toReal
    linarith
  have hac (b : Bool) (hb : v b = 0) : W i b = 0 := by
    have hz : (v b).toReal = 0 := by simp [hb]
    cases b
    · rw [hv] at hz; linarith
    · change q P = 0 at hz; linarith
  rw [BlahutArimoto.score, toReal_klDiv_toMeasure hac, Fintype.sum_bool]
  change _ * log (_ / q P) + _ * log (_ / (v false).toReal) = _
  simp [hv, D, W, ENNReal.toReal_ofReal (θ_mem i).1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (θ_mem i).2)]

private lemma fourth {p z u v : ℝ} {k l : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hu' : p / z = u) (hv' : (1 - p) / (1 - z) = v) (hk : 4 * p = k) (hl : 4 * (1 - p) = l) :
    exp (D p z) ^ 4 = u ^ k * v ^ l := by
  rw [← exp_nat_mul, D, hu', hv']
  have h : (4 : ℝ) * (p * log u + (1 - p) * log v) = k * log u + l * log v := by
    rw [← hk, ← hl]; ring
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, h, exp_add, exp_nat_mul, exp_nat_mul,
    exp_log hu, exp_log hv]

example :
    univ.sup' univ_nonempty (BlahutArimoto.score W P₀) <
      univ.sup' univ_nonempty (BlahutArimoto.score W (BlahutArimoto.step W P₀)) := by
  have hq : q P₀ = 1 / 3 := by norm_num [q_eq, p₀_mass, θ, Fin.sum_univ_three]
  have hs (i : Fin 3) : BlahutArimoto.score W P₀ i = D (θ i) (1 / 3) := by
    rw [score_eq P₀ (by rw [hq]; norm_num) (by rw [hq]; norm_num), hq]
  let w (i : Fin 3) := exp (BlahutArimoto.score W P₀ i)
  have hA : w 0 = 3 / 2 := by
    change exp (BlahutArimoto.score W P₀ 0) = _
    rw [hs]; change exp (D 0 (1 / 3)) = _
    rw [d_zero, exp_log] <;> norm_num
  have hB : w 1 ^ 4 = 2187 / 2048 := by
    simp only [w, hs]; norm_num [θ]
    rw [fourth (u := 3 / 4) (v := 9 / 8) (k := 1) (l := 3) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hG : w 2 ^ 4 = 2187 / 512 := by
    simp only [w, hs]; norm_num [θ]
    rw [fourth (u := 9 / 4) (v := 3 / 8) (k := 3) (l := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hp (i : Fin 3) : 0 < w i := exp_pos _
  have hb : w 1 < 21 / 20 := lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [hB]; norm_num)
  have hg : w 2 < 3 / 2 := lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [hG]; norm_num)
  have hg' : 10 / 7 < w 2 := lt_of_pow_lt_pow_left₀ 4 (hp 2).le (by rw [hG]; norm_num)
  have hmax := sup'_le univ_nonempty (BlahutArimoto.score W P₀) (a := BlahutArimoto.score W P₀ 0)
    (fun i _ ↦ exp_le_exp.mp (show w i ≤ w 0 by fin_cases i <;> dsimp <;> linarith))
  let Z := 1 / 3 * w 0 + 1 / 3 * w 1 + 1 / 3 * w 2
  have hZ : 0 < Z := by dsimp [Z]; linarith [hp 0, hp 1, hp 2]
  have hstep (i : Fin 3) : (BlahutArimoto.step W P₀ i).toReal = 1 / 3 * w i / Z := by
    rw [BlahutArimoto.step, PMF.ofFintype_apply]
    simp only [p₀_mass, Fin.sum_univ_three]
    exact ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (by norm_num) (hp i).le) hZ.le)
  let P₁ := BlahutArimoto.step W P₀
  have hq₁ : q P₁ = ((w 1 + 3 * w 2) / 12) / Z := by
    rw [q_eq, Fin.sum_univ_three]; simp only [P₁, hstep]; norm_num [θ]; ring
  have hl : 1 / 3 < q P₁ := by rw [hq₁, lt_div_iff₀ hZ]; dsimp [Z]; linarith
  have hr : q P₁ < 1 := by rw [hq₁, div_lt_iff₀ hZ]; dsimp [Z]; linarith [hp 1, hp 2]
  apply lt_of_le_of_lt hmax
  apply lt_of_lt_of_le _ (le_sup' (BlahutArimoto.score W P₁) (mem_univ 0))
  rw [hs, score_eq P₁ (by linarith) hr]
  change D 0 (1 / 3) < D 0 (q P₁)
  rw [d_zero, d_zero]
  exact log_lt_log (by norm_num) (one_div_lt_one_div_of_lt (by linarith) (by linarith))

end RawUpperTest
