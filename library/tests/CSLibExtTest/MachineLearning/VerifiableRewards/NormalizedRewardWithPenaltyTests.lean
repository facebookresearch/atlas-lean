/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.NormalizedRewardWithPenalty
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for the exact update with a KL penalty and its fixed points

* On $2$ answers, $1$ of them right, with reference success probability $3/10$, $\beta = 2$ and
  $p = 1/2$, the exact update has success probability $3e/(3e + 7)$.
* With $p_{\mathrm{ref}} = 3/10$ and $\beta = 2$, the success map has $2$ fixed points, the least
  in $(1/2, 3/5)$ and the largest above $9/10$.
* With $p_{\mathrm{ref}} = 3/10$ and $\beta = 1$, it has none.

Every hypothesis of the theorems is proved for these examples.
-/

public section

namespace CSLibExtTest.MachineLearning.NormalizedRewardWithPenalty

open Real Set Cslib.MachineLearning.NormalizedRewardWithPenalty

-- The reference law on `Bool`, with probability `3/10` of `true`, the right answer.
noncomputable def ref : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then 3 / 10 else 7 / 10)) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

-- The reference success probability is `3/10`.
theorem success_ref : success {true} ref = 3 / 10 := by
  simp only [success, Finset.sum_singleton, ref, PMF.ofFintype_apply, ↓reduceIte]
  exact ENNReal.toReal_ofReal (by norm_num)

-- The exact update at `p = 1/2` with `β = 2`.
example : success {true} (penalizedStep {true} ref 2 (1 / 2)) = 3 * exp 1 / (3 * exp 1 + 7) := by
  rw [(penalized_step {true} ref (by norm_num : (0 : ℝ) < 2) (1 / 2) (by rw [success_ref]; norm_num)
    (by rw [success_ref]; norm_num)).2, success_ref, successMap, logit,
    show (1 : ℝ) / 2 * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num),
    show (3 : ℝ) / 10 / (1 - 3 / 10) = 3 / 7 by norm_num,
    show (1 : ℝ) / (2 * (1 / 2)) = 1 by norm_num, sigmoid_def, neg_add, exp_add, exp_neg (log _),
    exp_log (by norm_num)]
  have := exp_pos 1
  rw [exp_neg]
  field_simp

-- The logit of the reference success probability.
theorem logit_ref : logit (3 / 10) = log (3 / 7) := by norm_num [logit]

-- `log (3/7) > -1`.
theorem logit_ref_gt : -1 < logit (3 / 10) := by
  rw [logit_ref, ← log_exp (-1), log_lt_log_iff (exp_pos _) (by norm_num), exp_neg]
  rw [inv_lt_comm₀ (exp_pos 1) (by norm_num)]
  linarith [exp_one_gt_d9]

-- With `β = 2`: the largest value of the gap exceeds `logit (3/10)`.
theorem lt_max_two : logit (3 / 10) < 2 * arsinh 2 - 2 * √(1 + 2 ^ 2) / 2 := by
  obtain ⟨-, -, hmono, -, hmax, -, -⟩ := fixedPointGap_shape (by norm_num : (0 : ℝ) < 2)
  have h5 : √(1 + 2 ^ 2 : ℝ) ≤ 5 / 2 := by
    rw [show (5 / 2 : ℝ) = √((5 / 2) ^ 2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by norm_num)
  have hp : (9 / 10 : ℝ) ≤ (1 + 2 / √(1 + 2 ^ 2)) / 2 := by
    have : (4 / 5 : ℝ) ≤ 2 / √(1 + 2 ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  rw [← hmax]
  refine lt_of_lt_of_le ?_ (hmono.monotoneOn ⟨by norm_num, hp⟩ ⟨by positivity, le_rfl⟩ hp)
  -- the gap at `9/10` is `log 9 - 5/3`
  have hg : fixedPointGap 2 (9 / 10) = log 9 - 5 / 3 := by
    rw [fixedPointGap, logit, show (9 : ℝ) / 10 * (1 - 9 / 10) = (3 / 10) ^ 2 by norm_num,
      sqrt_sq (by norm_num)]
    norm_num
  rw [hg, logit_ref]
  have h21 : 5 / 3 < log 21 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    have h2 : exp (5 / 3) < exp 2 := exp_lt_exp.2 (by norm_num)
    have he : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_one_lt_d9, exp_pos 1]
  have : log 21 = log 9 - log (3 / 7) := by
    rw [← log_div (by norm_num) (by norm_num)]; norm_num
  linarith

-- With `β = 2` there are exactly `2` fixed points, the least in `(1/2, 3/5)` and the largest
-- above `9/10`.
theorem two_fixed_points : ∃ pl pu, 1 / 2 < pl ∧ pl < 3 / 5 ∧ 9 / 10 < pu ∧ pu < 1 ∧
    {p ∈ Ioo (0 : ℝ) 1 | successMap (3 / 10) 2 p = p} = {pl, pu} := by
  obtain ⟨hfix, htwo, -, -⟩ := fixed_points (pref := 3 / 10) (by norm_num : (0 : ℝ) < 2)
  obtain ⟨-, -, hmono, -, -, -, -⟩ := fixedPointGap_shape (by norm_num : (0 : ℝ) < 2)
  obtain ⟨pl, pu, hl0, hlm, hmu, hu1, hS⟩ := htwo lt_max_two
  have h5 : √(1 + 2 ^ 2 : ℝ) ≤ 5 / 2 := by
    rw [show (5 / 2 : ℝ) = √((5 / 2) ^ 2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by norm_num)
  have hp : (9 / 10 : ℝ) ≤ (1 + 2 / √(1 + 2 ^ 2)) / 2 := by
    have : (4 / 5 : ℝ) ≤ 2 / √(1 + 2 ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hmem : pl ∈ {p ∈ Ioo (0 : ℝ) 1 | successMap (3 / 10) 2 p = p} := hS ▸ Or.inl rfl
  have rl := ((hfix pl hmem.1).1).1 hmem.2
  refine ⟨pl, pu, ?_, ?_, by linarith, hu1, hS⟩
  · -- the gap at `1/2` is `-1`
    have hg : fixedPointGap 2 (1 / 2) = -1 := by
      rw [fixedPointGap, logit, show (1 : ℝ) / 2 * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num,
        sqrt_sq (by norm_num)]
      norm_num
    by_contra h
    have := hmono.monotoneOn ⟨hl0, hlm.le⟩ ⟨by norm_num, by linarith⟩ (not_lt.1 h)
    linarith [logit_ref_gt]
  · -- the gap at `3/5` is `log (3/2) - 5/(2√6)`, above `logit (3/10)`
    have h6 : (2449 / 1000 : ℝ) < √6 := (lt_sqrt (by norm_num)).2 (by norm_num)
    have hg : logit (3 / 10) < fixedPointGap 2 (3 / 5) := by
      rw [fixedPointGap, logit_ref, logit, show (3 : ℝ) / 5 * (1 - 3 / 5) = 6 / 25 by norm_num,
        show (3 : ℝ) / 5 / (1 - 3 / 5) = 3 / 2 by norm_num,
        sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 25),
        show (25 : ℝ) = 5 ^ 2 by norm_num, sqrt_sq (by norm_num)]
      have hb : 2 * (√6 / 5) > 97 / 100 := by linarith
      have hc : 1 / (2 * (√6 / 5)) < 21 / 20 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      have hl : 21 / 20 < log (7 / 2) := by
        rw [lt_log_iff_exp_lt (by norm_num), show (21 : ℝ) / 20 = 1 + 1 / 20 by norm_num, exp_add]
        have h1 := exp_bound_div_one_sub_of_interval' (by norm_num : (0 : ℝ) < 1 / 20)
          (by norm_num)
        nlinarith [exp_one_lt_d9, exp_pos 1, exp_pos (1 / 20)]
      have : log (7 / 2) = log (3 / 2) - log (3 / 7) := by
        rw [← log_div (by norm_num) (by norm_num)]; norm_num
      linarith
    by_contra h
    have := hmono.monotoneOn ⟨by norm_num, by linarith⟩ ⟨hl0, hlm.le⟩ (not_lt.1 h)
    linarith

-- With `β = 1` the largest value of the gap is below `logit (3/10)`: no fixed point.
theorem no_fixed_point : {p ∈ Ioo (0 : ℝ) 1 | successMap (3 / 10) 1 p = p} = ∅ := by
  refine (fixed_points (pref := 3 / 10) (by norm_num : (0 : ℝ) < 1)).2.2.2 ?_
  have hs1 : (7 / 5 : ℝ) < √2 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have hs2 : √2 < (283 / 200 : ℝ) := (sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [show (1 : ℝ) + 1 ^ 2 = 2 by norm_num, div_one, logit_ref, ← exp_lt_exp, exp_log (by norm_num),
    exp_sub, show 2 * arsinh 1 = arsinh 1 + arsinh 1 by ring, exp_add, exp_arsinh,
    show (1 : ℝ) + 1 ^ 2 = 2 by norm_num, div_lt_iff₀ (exp_pos _)]
  -- `exp (2√2) > exp (14/5) = e² e^(4/5) ≥ e² (1 + 4/5 + 8/25)`
  have h1 : exp (14 / 5) < exp (2 * √2) := exp_lt_exp.2 (by linarith)
  have h2 := quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5)
  have h3 : exp (14 / 5) = exp 1 * exp 1 * exp (4 / 5) := by rw [← exp_add, ← exp_add]; norm_num
  have he := exp_one_gt_d9
  have h4 : (7 : ℝ) < exp 1 * exp 1 := by nlinarith
  nlinarith [exp_pos (4 / 5)]

end CSLibExtTest.MachineLearning.NormalizedRewardWithPenalty
