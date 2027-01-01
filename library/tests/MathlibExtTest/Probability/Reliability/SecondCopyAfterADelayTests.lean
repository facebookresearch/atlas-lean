/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Reliability.SecondCopyAfterADelay

/-!
# A second copy of a task after a delay: tests

A task that takes `1` with probability `9/10` and `1000` with probability `1/10`, with the
second copy started at once and after the delay `1`, and the ratios of its survival function;
exponential copies with any delay; and a task of constant length, with a delay shorter and longer
than that length.
-/

namespace MathlibExtTest.Probability.SecondCopyAfterADelay

open MeasureTheory ProbabilityTheory Set MathlibExt.Probability.SecondCopyAfterADelay

-- The law of a task that takes `1` with probability `9/10` and `1000` with probability `1/10`.
@[nolint docBlame]
noncomputable def twoValued : Measure ℝ :=
  ENNReal.ofReal (9 / 10) • Measure.dirac 1 + ENNReal.ofReal (1 / 10) • Measure.dirac 1000

-- The two-valued law is a probability law.
@[nolint docBlame]
instance : IsProbabilityMeasure twoValued := by
  constructor
  simp only [twoValued, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add] <;> norm_num

-- An integral against the law of two independent copies is a sum over the outcomes of the pair.
@[nolint docBlame]
theorem integral_twoValued_prod (f : ℝ × ℝ → ℝ) :
    ∫ z, f z ∂(twoValued.prod twoValued) =
      81 / 100 * f (1, 1) + 9 / 100 * f (1, 1000) + 9 / 100 * f (1000, 1) +
        1 / 100 * f (1000, 1000) := by
  have hm : twoValued.prod twoValued =
      (ENNReal.ofReal (9 / 10) * ENNReal.ofReal (9 / 10)) • Measure.dirac ((1 : ℝ), (1 : ℝ)) +
        (ENNReal.ofReal (9 / 10) * ENNReal.ofReal (1 / 10)) • Measure.dirac ((1000 : ℝ), (1 : ℝ)) +
        ((ENNReal.ofReal (1 / 10) * ENNReal.ofReal (9 / 10)) •
          Measure.dirac ((1 : ℝ), (1000 : ℝ)) +
        (ENNReal.ofReal (1 / 10) * ENNReal.ofReal (1 / 10)) •
          Measure.dirac ((1000 : ℝ), (1000 : ℝ))) := by
    simp only [twoValued, Measure.add_prod, Measure.prod_add, Measure.prod_smul_left,
      Measure.prod_smul_right, Measure.dirac_prod_dirac, smul_add, smul_smul]
  have hi : ∀ (c : ENNReal) (z : ℝ × ℝ), c ≠ ⊤ → Integrable f (c • Measure.dirac z) :=
    fun c z hc => (integrable_dirac (by simp)).smul_measure hc
  have hc : ∀ a b : ℝ, ENNReal.ofReal a * ENNReal.ofReal b ≠ ⊤ := fun a b =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [hm, integral_add_measure ((hi _ _ (hc _ _)).add_measure (hi _ _ (hc _ _)))
      ((hi _ _ (hc _ _)).add_measure (hi _ _ (hc _ _))),
    integral_add_measure (hi _ _ (hc _ _)) (hi _ _ (hc _ _)),
    integral_add_measure (hi _ _ (hc _ _)) (hi _ _ (hc _ _)),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9 / 10),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 10), smul_eq_mul]
  ring

-- The survival function of the two-valued law.
@[nolint docBlame]
theorem twoValued_survival (t : ℝ) :
    twoValued.real (Ioi t) = (Iio 1).indicator (fun _ => 9 / 10) t +
      (Iio 1000).indicator (fun _ => 1 / 10) t := by
  rw [twoValued, measureReal_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ measurableSet_Ioi, Measure.dirac_apply' _ measurableSet_Ioi]
  simp only [indicator, mem_Ioi, mem_Iio, smul_eq_mul]
  split_ifs <;> norm_num [ENNReal.toReal_add, ENNReal.toReal_ofReal]

/-- **For the two-valued law and `u = 1/2`, the ratio `S(s + u)/S(s)` is `1` at `s = 0`, `1/10` at
`s = 3/5` and `1` at `s = 1`: it is neither nondecreasing nor nonincreasing in `s`, so the failure
rate of this law neither increases nor decreases.** Here `S(t)` is the probability that one attempt
takes longer than `t`. -/
theorem two_valued_ratios :
    twoValued.real (Ioi (0 + 1 / 2)) / twoValued.real (Ioi 0) = 1 ∧
    twoValued.real (Ioi (3 / 5 + 1 / 2)) / twoValued.real (Ioi (3 / 5)) = 1 / 10 ∧
    twoValued.real (Ioi (1 + 1 / 2)) / twoValued.real (Ioi 1) = 1 := by
  simp only [twoValued_survival, indicator, mem_Iio]
  norm_num

/-- **A task that takes `1` with probability `9/10` and `1000` with probability `1/10` has the mean
`1009/10`. With the second copy started at once, the answer comes after `1099/100` on average for
the work `1099/50`; with the second copy started after the delay `1`, the answer comes after
`277/25` on average for the work `529/25`, and the second copy is started with probability
`1/10`.** The two copies are the coordinates of the product of two copies of the law; in
decimals the numbers are `100.9`, `10.99`, `21.98`, `11.08` and `21.16`. -/
theorem two_valued_second_copy :
    ∫ x, x ∂twoValued = 1009 / 10 ∧
    ∫ z, answerTime 0 Prod.fst Prod.snd z ∂(twoValued.prod twoValued) = 1099 / 100 ∧
    ∫ z, copyWork 0 Prod.fst Prod.snd z ∂(twoValued.prod twoValued) = 1099 / 50 ∧
    ∫ z, answerTime 1 Prod.fst Prod.snd z ∂(twoValued.prod twoValued) = 277 / 25 ∧
    ∫ z, copyWork 1 Prod.fst Prod.snd z ∂(twoValued.prod twoValued) = 529 / 25 ∧
    (twoValued.prod twoValued).real {z | (1 : ℝ) < z.1} = 1 / 10 := by
  have hl₁ : HasLaw (Prod.fst : ℝ × ℝ → ℝ) twoValued (twoValued.prod twoValued) :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hl₂ : HasLaw (Prod.snd : ℝ × ℝ → ℝ) twoValued (twoValued.prod twoValued) :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (twoValued.prod twoValued) := by
    exact indepFun_prod (X := fun x : ℝ => x) (Y := fun x : ℝ => x) measurable_id measurable_id
  obtain ⟨-, -, h3, -⟩ := time_with_second_copy measurable_fst measurable_snd hl₁ hl₂ hind 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [twoValued, integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    · norm_num
    all_goals exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  any_goals (rw [integral_twoValued_prod]; norm_num [answerTime, copyWork])
  rw [h3, twoValued, measureReal_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ measurableSet_Ioi, Measure.dirac_apply' _ measurableSet_Ioi]
  simp only [indicator, mem_Ioi, smul_eq_mul]
  norm_num

/-- **For exponential copies of rate `r > 0` and every delay `d ≥ 0`, the work is on average
`1/r`, the mean of one attempt, and the answer comes after `(1 - e^{-r d}/2)/r` on average,
after `1/(2 r)` for `d = 0`.** The two copies are the coordinates of the product of two
exponential laws. -/
theorem exponential_any_delay {r : ℝ} (hr : 0 < r) {d : ℝ} (hd : 0 ≤ d) :
    let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
    ∫ z, copyWork d Prod.fst Prod.snd z ∂((expMeasure r).prod (expMeasure r)) = r⁻¹ ∧
    ∫ z, answerTime d Prod.fst Prod.snd z ∂((expMeasure r).prod (expMeasure r)) =
      (1 - Real.exp (-(r * d)) / 2) / r ∧
    ∫ z, answerTime 0 Prod.fst Prod.snd z ∂((expMeasure r).prod (expMeasure r)) = (2 * r)⁻¹ := by
  intro _
  have hl₁ : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (expMeasure r) ((expMeasure r).prod (expMeasure r)) :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hl₂ : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (expMeasure r) ((expMeasure r).prod (expMeasure r)) :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd ((expMeasure r).prod (expMeasure r)) := by
    exact indepFun_prod (X := fun x : ℝ => x) (Y := fun x : ℝ => x) measurable_id measurable_id
  obtain ⟨h1, h2, h3⟩ :=
    exponential_second_copy hr measurable_fst measurable_snd hl₁ hl₂ hind hd
  obtain ⟨-, -, h0⟩ :=
    exponential_second_copy hr measurable_fst measurable_snd hl₁ hl₂ hind le_rfl
  refine ⟨h1.trans h2, h3, ?_⟩
  rw [h0, mul_zero, neg_zero, Real.exp_zero]
  field_simp
  ring

/-- **For a task that always takes `τ` and a delay `0 ≤ d < τ`, the answer comes at `τ` and the two
copies use the work `2 τ - d`; for `d ≥ τ` the second copy is never started and the work is
`τ`.** -/
theorem constant_time {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {τ d : ℝ} (hd : 0 ≤ d) :
    ∫ ω, answerTime d (fun _ : Ω => τ) (fun _ => τ) ω ∂P = τ ∧
    (d < τ → ∫ ω, copyWork d (fun _ : Ω => τ) (fun _ => τ) ω ∂P = 2 * τ - d) ∧
    (τ ≤ d → ∫ ω, copyWork d (fun _ : Ω => τ) (fun _ => τ) ω ∂P = τ) := by
  have hN : ∀ ω, answerTime d (fun _ : Ω => τ) (fun _ => τ) ω = τ := fun ω =>
    min_eq_left (by linarith)
  have hW : ∀ ω, copyWork d (fun _ : Ω => τ) (fun _ => τ) ω = τ + max (τ - d) 0 := fun ω => by
    rw [copyWork, hN]
  refine ⟨by simp only [hN, integral_const, probReal_univ, one_smul], fun h => ?_, fun h => ?_⟩
  · simp only [hW, integral_const, probReal_univ, one_smul, max_eq_left (by linarith : 0 ≤ τ - d)]
    ring
  · simp only [hW, integral_const, probReal_univ, one_smul, max_eq_right (by linarith : τ - d ≤ 0),
      add_zero]

end MathlibExtTest.Probability.SecondCopyAfterADelay
