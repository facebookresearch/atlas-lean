/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.OffSwitchGame
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Tests for the off-switch game

The examples take the value $U$ of the robot's action uniform on $[-1, 2]$ and an error of the
human with probability $e \in [0, 1]$, on the product of the uniform law and the law of the error
on $\{\mathrm{true}, \mathrm{false}\}$. The hypotheses of the theorems hold there: $U$ is
integrable, the error is measurable and independent of $U$ and has probability $e$, and
$E|U| = 5/6 > 0$. Then $E U^+ = 2/3$ and $E U^- = 1/6$. With a human who never errs deferring is
worth $2/3$ against $1/2$ for acting; deferring is at least as good as acting and as switching off
exactly when $e \le 1/5$; and with $e = 3/10$ deferring is worth $5/12$, less than acting. -/

open MeasureTheory ProbabilityTheory MathlibExt.GameTheory.OffSwitchGame

namespace MathlibExtTest.GameTheory.OffSwitchGame

-- The uniform law on [-1, 2].
private noncomputable def unif : Measure ℝ := volume[|Set.Icc (-1) 2]

-- The uniform law is a probability measure.
private instance : IsProbabilityMeasure unif :=
  cond_isProbabilityMeasure_of_finite (by simp [Real.volume_Icc]; norm_num)
    (by simp [Real.volume_Icc])

-- The law of an error of probability e.
private noncomputable def err (e : ℝ) : Measure Bool :=
  ENNReal.ofReal e • Measure.dirac true + ENNReal.ofReal (1 - e) • Measure.dirac false

-- The law of the error is a probability measure.
private lemma isProbabilityMeasure_err {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) :
    IsProbabilityMeasure (err e) := by
  constructor
  simp only [err, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

-- Integrals against the uniform law are a third of the integral over [-1, 2].
private lemma integral_unif (f : ℝ → ℝ) :
    ∫ x, f x ∂unif = (1 / 3) * ∫ x in (-1 : ℝ)..2, f x := by
  rw [unif, ProbabilityTheory.cond, integral_smul_measure, Real.volume_Icc,
    intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]
  norm_num [ENNReal.toReal_inv, ENNReal.toReal_ofReal]

-- An integral over [-1, 2] split at 0 into two functions that agree with it on each piece.
private lemma integral_split (f g h : ℝ → ℝ) (hf : Continuous f)
    (hfg : ∀ x ∈ Set.Icc (-1 : ℝ) 0, f x = g x) (hfh : ∀ x ∈ Set.Icc (0 : ℝ) 2, f x = h x) :
    ∫ x in (-1 : ℝ)..2, f x = (∫ x in (-1 : ℝ)..0, g x) + ∫ x in (0 : ℝ)..2, h x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)]
  congr 1
  · exact intervalIntegral.integral_congr fun x hx =>
      hfg x (by rwa [Set.uIcc_of_le (by norm_num)] at hx)
  · exact intervalIntegral.integral_congr fun x hx =>
      hfh x (by rwa [Set.uIcc_of_le (by norm_num)] at hx)

-- The positive part, the negative part and the absolute value of the uniform value.
private lemma integrals_unif :
    ∫ x, x ∂unif = 1 / 2 ∧ ∫ x, max x 0 ∂unif = 2 / 3 ∧ ∫ x, max (-x) 0 ∂unif = 1 / 6 ∧
      ∫ x, |x| ∂unif = 5 / 6 := by
  have hneg : ∫ x in (-1 : ℝ)..0, -x = 1 / 2 := by
    rw [intervalIntegral.integral_neg, integral_id]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integral_unif, integral_id]
    norm_num
  · rw [integral_unif, integral_split (fun x => max x 0) (fun _ => 0) id (by fun_prop)
      (fun x hx => max_eq_right hx.2)
      (fun x hx => max_eq_left hx.1)]
    simp only [intervalIntegral.integral_zero, id, integral_id]
    norm_num
  · rw [integral_unif, integral_split (fun x => max (-x) 0) (fun x => -x) (fun _ => 0)
      (by fun_prop) (fun x hx => max_eq_left (by linarith [hx.2]))
      (fun x hx => max_eq_right (by linarith [hx.1]))]
    rw [hneg, intervalIntegral.integral_zero]
    norm_num
  · rw [integral_unif, integral_split (fun x => |x|) (fun x => -x) id (by fun_prop)
      (fun x hx => abs_of_nonpos hx.2)
      (fun x hx => abs_of_nonneg hx.1)]
    rw [hneg]
    simp only [id, integral_id]
    norm_num

-- Integrals of functions of the value on the product space are integrals against the uniform
-- law.
private lemma integral_fst {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) (f : ℝ → ℝ) :
    ∫ z, f z.1 ∂(unif.prod (err e)) = ∫ x, f x ∂unif := by
  have := isProbabilityMeasure_err h0 h1
  rw [integral_fun_fst, probReal_univ, one_smul]

-- The error has probability e on the product space.
private lemma measureReal_err {e : ℝ} (h0 : 0 ≤ e) :
    (unif.prod (err e)).real {z | z.2 = true} = e := by
  have hs : {z : ℝ × Bool | z.2 = true} = Set.univ ×ˢ {true} := by
    ext z
    simp
  rw [hs, measureReal_def, Measure.prod_prod, measure_univ, one_mul]
  simp [err, ENNReal.toReal_ofReal h0]

-- The value is integrable on the product space.
private lemma integrable_fst {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) :
    Integrable (fun z : ℝ × Bool => z.1) (unif.prod (err e)) := by
  have := isProbabilityMeasure_err h0 h1
  refine Integrable.comp_fst (f := fun x : ℝ => x) ?_ (err e)
  have h : IntegrableOn (fun x : ℝ => x) (Set.Icc (-1) 2) volume :=
    continuous_id.integrableOn_Icc
  rw [unif, ProbabilityTheory.cond]
  exact h.smul_measure (by simp [Real.volume_Icc]; norm_num)

-- The value and the error are independent on the product space.
private lemma indep {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) :
    IndepFun (fun z : ℝ × Bool => z.1) (fun z : ℝ × Bool => z.2) (unif.prod (err e)) := by
  have := isProbabilityMeasure_err h0 h1
  exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id

/-- With the value uniform on $[-1, 2]$ and a human who never errs, deferring is worth $2/3$ and
acting $1/2$. -/
example : ∫ z, deferPayoff (fun z : ℝ × Bool => z.1) (fun z => z.2) z ∂(unif.prod (err 0)) =
      2 / 3 ∧ ∫ z, (z : ℝ × Bool).1 ∂(unif.prod (err 0)) = 1 / 2 := by
  have := isProbabilityMeasure_err (le_refl (0 : ℝ)) zero_le_one
  obtain ⟨hU, hP, hN, -⟩ := integrals_unif
  rw [integral_deferPayoff (integrable_fst le_rfl zero_le_one) measurable_snd
    (indep le_rfl zero_le_one) (measureReal_err le_rfl),
    integral_fst le_rfl zero_le_one (fun x => max x 0),
    integral_fst le_rfl zero_le_one (fun x => max (-x) 0), hP, hN]
  have h : ∫ z, (z : ℝ × Bool).1 ∂(unif.prod (err 0)) = ∫ x, x ∂unif :=
    integral_fst le_rfl zero_le_one (fun x => x)
  rw [h, hU]
  norm_num

/-- With the value uniform on $[-1, 2]$ and an error of probability $e \in [0, 1]$, deferring is at
least as good as acting and as switching off exactly when $e \le 1/5$. -/
example {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) :
    max (∫ z, (z : ℝ × Bool).1 ∂(unif.prod (err e))) 0 ≤
        ∫ z, deferPayoff (fun z : ℝ × Bool => z.1) (fun z => z.2) z ∂(unif.prod (err e)) ↔
      e ≤ 1 / 5 := by
  have := isProbabilityMeasure_err h0 h1
  obtain ⟨-, hP, hN, hA⟩ := integrals_unif
  have h := (integral_deferPayoff_ge_iff (integrable_fst h0 h1) measurable_snd (indep h0 h1)
    (measureReal_err h0)).2.2
  rw [integral_fst h0 h1 (fun x => max x 0), integral_fst h0 h1 (fun x => max (-x) 0),
    integral_fst h0 h1 (fun x => |x|), hP, hN, hA] at h
  rw [h (by norm_num)]
  norm_num

/-- With the value uniform on $[-1, 2]$ and an error of probability $3/10$, deferring is worth
$5/12$, less than the $1/2$ of acting. -/
example : ∫ z, deferPayoff (fun z : ℝ × Bool => z.1) (fun z => z.2) z ∂(unif.prod (err (3 / 10))) =
      5 / 12 ∧ 5 / 12 < ∫ z, (z : ℝ × Bool).1 ∂(unif.prod (err (3 / 10))) := by
  have h0 : (0 : ℝ) ≤ 3 / 10 := by norm_num
  have h1 : (3 / 10 : ℝ) ≤ 1 := by norm_num
  have := isProbabilityMeasure_err h0 h1
  obtain ⟨hU, hP, hN, -⟩ := integrals_unif
  rw [integral_deferPayoff (integrable_fst h0 h1) measurable_snd (indep h0 h1)
    (measureReal_err h0), integral_fst h0 h1 (fun x => max x 0),
    integral_fst h0 h1 (fun x => max (-x) 0), hP, hN]
  have h : ∫ z, (z : ℝ × Bool).1 ∂(unif.prod (err (3 / 10))) = ∫ x, x ∂unif :=
    integral_fst h0 h1 (fun x => x)
  rw [h, hU]
  norm_num

end MathlibExtTest.GameTheory.OffSwitchGame
