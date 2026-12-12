/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Probability.Distributions.ThreeAlternativeChoice
import Mathlib.Tactic

/-! # Three alternatives, reflected noise, and a deterministic reference -/

noncomputable section
open ProbabilityTheory ProbabilityTheory.RandomUtility MeasureTheory Real Set
namespace MathlibExtTest.Probability.ThreeAlternativeChoice

-- With relative weights 1, 2, 3 and three independent draws from one Gumbel law, the first
-- alternative has probability 1/6. This holds at arbitrary common location and positive scale.
example (m β : ℝ) (hβ : 0 < β) : let μ := gumbelMeasure m β
    (μ.prod (μ.prod μ)).real
      {p | p.2.1 ≤ p.1 + -(β * log 2) ∧ p.2.2 ≤ p.1 + -(β * log 3)} = 1 / 6 := by
  intro μ
  have h := (threeWay_logit_iff_gumbel μ hβ).2 ⟨m, cdf_gumbelMeasure m hβ⟩
  rw [h]; have e (x : ℝ) (hx : 0 < x) : exp (- -(β * log x) / β) = x := by
    rw [neg_neg, show β * log x / β = log x by field_simp, exp_log hx]
  rw [e 2 (by norm_num), e 3 (by norm_num)]; norm_num

-- For independent draws from the reflected Gumbel law of scale two, the odds at a two-log-two
-- advantage are exactly two to one, but at least one three-way choice probability must differ
-- from the logit prediction.
example : let μ := gumbelMeasure 0 (-2)
    (μ.prod μ).real {p | p.2 ≤ p.1 + 2 * log 2} = 2 / 3 ∧
      ∃ a b : ℝ, (μ.prod (μ.prod μ)).real {p | p.2.1 ≤ p.1 + a ∧ p.2.2 ≤ p.1 + b} ≠
        (1 + exp (-a / 2) + exp (-b / 2))⁻¹ := by
  intro μ
  obtain ⟨binary, wrong⟩ := reflected_gumbel_binary_logit (by norm_num : (0 : ℝ) < 2)
  constructor
  · rw [binary, show -(2 * log 2) / 2 = -log 2 by ring, exp_neg,
      exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · by_contra! all
    exact wrong ((threeWay_logit_iff_gumbel μ (by norm_num : (0 : ℝ) < 2)).1 all)

-- At two equal log-two advantages, three independent draws from the reflected Gumbel law of scale
-- one give 8/15 rather than the logit value 1/2.
example : let μ := gumbelMeasure 0 (-1)
    (μ.prod (μ.prod μ)).real {p | p.2.1 ≤ p.1 + log 2 ∧ p.2.2 ≤ p.1 + log 2} = 8/15 := by
  intro μ
  rw [win_integral]
  change (∫ x, cdf (G 0 (-1)) (x + log 2) * cdf (G 0 (-1)) (x + log 2) ∂G 0 (-1)) = _
  simp_rw [cdf_reflected (β := 1) one_pos]
  rw [draw_map, integral_map (by fun_prop) (by fun_prop), integral_expMeasure_eq_setIntegral one_pos]
  let e (a x : ℝ) := exp (a * x)
  have sum (a : ℝ) (ha : a < 0) : (∫ x in Ioi (0 : ℝ), e a x) = -1 / a := by
    simp [e, integral_exp_mul_Ioi ha]
  have val (x : ℝ) (hx : x ∈ Ioi 0) :
      1 * exp (-(1 * x)) * ((1 - exp (-exp ((draw 0 (-1) x + log 2) / 1))) *
        (1 - exp (-exp ((draw 0 (-1) x + log 2) / 1)))) =
      e (-1) x - 2 * e (-3) x + e (-5) x := by
    have he (a b : ℝ) : e a x * e b x = e (a + b) x := by simp [e, ← exp_add, add_mul]
    have id : exp ((draw 0 (-1) x + log 2) / 1) = 2 * x := by
      simp [draw, exp_add, exp_log hx, exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [id]; change 1 * exp (-(1 * x)) * ((1 - exp (-(2 * x))) * (1 - exp (-(2 * x)))) = _
    simp only [one_mul, ← neg_mul] at *
    calc _ = e (-1) x - 2 * (e (-1) x * e (-2) x) + (e (-1) x * e (-2) x) * e (-2) x := by
           dsimp [e]; ring_nf
         _ = _ := by rw [he, he]; norm_num
  have integ (a : ℝ) (ha : a < 0) : IntegrableOn (e a) (Ioi 0) := integrableOn_exp_mul_Ioi ha _
  have hsub : IntegrableOn (fun x ↦ e (-1) x - 2 * e (-3) x) (Ioi 0) :=
    (integ (-1) (by norm_num)).sub ((integ (-3) (by norm_num)).const_mul 2)
  rw [setIntegral_congr_fun measurableSet_Ioi val,
    integral_add hsub (integ (-5) (by norm_num)), integral_sub (integ (-1) (by norm_num))
      ((integ (-3) (by norm_num)).const_mul 2), integral_const_mul, sum _ (by norm_num),
    sum _ (by norm_num), sum _ (by norm_num)]; norm_num

-- Ties are weak comparisons, not uniform random tie breaks. For three independent draws from one
-- law, the choice probabilities are exactly a quadrant indicator when that law is a point mass,
-- and by the identification theorem only then. Independence matters: three identical shocks from
-- any law give the same indicator.
example (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∀ a b : ℝ, (μ.prod (μ.prod μ)).real {p | p.2.1 ≤ p.1 + a ∧ p.2.2 ≤ p.1 + b} =
      if 0 ≤ a ∧ 0 ≤ b then 1 else 0) ↔ ∃ c : ℝ, μ = Measure.dirac c := by
  have w (a b : ℝ) : ((Measure.dirac (0 : ℝ)).prod ((Measure.dirac 0).prod (Measure.dirac 0))).real
      {p | p.2.1 ≤ p.1 + a ∧ p.2.2 ≤ p.1 + b} = if 0 ≤ a ∧ 0 ≤ b then 1 else 0 := by
    rw [Measure.dirac_prod_dirac, Measure.dirac_prod_dirac]
    by_cases e : 0 ≤ a ∧ 0 ≤ b <;> simp [measureReal_def, Measure.dirac_apply, e, indicator]
  have shift (c : ℝ) : (Measure.dirac (0 : ℝ)).map (· + c) = Measure.dirac c := by
    rw [Measure.map_dirac]; simp
  simpa only [w, shift] using
    (threeWay_eq_iff_translate μ (Measure.dirac 0) (fun t ↦ by simp [charFun_dirac]))

end MathlibExtTest.Probability.ThreeAlternativeChoice
