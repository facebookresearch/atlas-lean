/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GaussianBinaryReconstructionFloor
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open InformationTheory MeasureTheory ProbabilityTheory Set

private noncomputable abbrev μ : Measure ℝ := gaussianReal 0 1

-- `E|N(0,1)| = √(2/π)`, repeated here so that the test needs no broad import.
private lemma integral_Ioi_mul_exp_neg_half_sq :
    ∫ x in Ioi (0 : ℝ), x * Real.exp (-(1 / 2) * x ^ 2) = 1 := by
  have h := integral_mul_cexp_neg_mul_sq (b := (1 / 2 : ℂ)) (by norm_num)
  have h2 : ∫ r : ℝ in Ioi 0, (r : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (r : ℂ) ^ 2) =
      ((∫ r in Ioi (0 : ℝ), r * Real.exp (-(1 / 2) * r ^ 2) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    push_cast
    ring_nf
  have h3 : ((∫ r in Ioi (0 : ℝ), r * Real.exp (-(1 / 2) * r ^ 2) : ℝ) : ℂ) = 1 := by
    rw [← h2, h]
    norm_num
  exact_mod_cast h3

private theorem integral_abs_gaussianReal :
    ∫ x, |x| ∂(gaussianReal 0 1) = Real.sqrt (2 / Real.pi) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  let f : ℝ → ℝ := fun y => (Real.sqrt (2 * Real.pi))⁻¹ * (y * Real.exp (-(1 / 2) * y ^ 2))
  have hf : (fun x : ℝ => gaussianPDFReal 0 1 x • |x|) = fun x => f |x| := by
    funext x
    simp only [f, gaussianPDFReal_def, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero, sq_abs]
    rw [show -x ^ 2 / 2 = -(1 / 2) * x ^ 2 by ring]
    ring
  rw [hf, integral_comp_abs]
  simp only [f]
  rw [integral_const_mul, integral_Ioi_mul_exp_neg_half_sq, mul_one]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [show (2 : ℝ) / Real.pi = 4 / (2 * Real.pi) by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring, Real.sqrt_div' _
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private noncomputable def loss (q : ℝ → ℝ) :=
  ∫ x, q x * (x - 1) ^ 2 + (1 - q x) * (x + 1) ^ 2 ∂μ

-- Always taking the *opposite* sign increases rather than decreases
-- the unit-amplitude risk by twice the Gaussian absolute first moment.
example :
    loss (fun x => if 0 ≤ x then 0 else 1) = 2 + 2 * Real.sqrt (2 / Real.pi) := by
  let q := fun x : ℝ => if 0 ≤ x then (0 : ℝ) else 1
  have hm : Measurable q :=
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const
  have hq (x : ℝ) : q x ∈ Icc (0 : ℝ) 1 := by
    by_cases h : 0 ≤ x <;> simp [q, h]
  have h := (gaussian_binary_reconstruction_floor.2.2.2 q hm hq).1
  have he (x : ℝ) : (if 0 ≤ x then 1 - q x else q x) = 1 := by
    by_cases hx : 0 ≤ x <;> simp [q, hx]
  change loss q = _
  change loss q = 2 - 2 * Real.sqrt (2 / Real.pi) +
    4 * (∫ x, |x| * (if 0 ≤ x then 1 - q x else q x) ∂μ) at h
  simp only [he, mul_one] at h
  rw [integral_abs_gaussianReal] at h
  linarith

-- No randomized competitor with the same disagreement probability can beat
-- the deterministic rule that reverses the sign on [-1,1].
example (q : ℝ → ℝ) (hm : Measurable q) (hq : ∀ x, q x ∈ Icc (0 : ℝ) 1)
    (he : (∫ x, (if 0 ≤ x then 1 - q x else q x) ∂μ) =
      μ.real {x : ℝ | |x| ≤ 1}) :
    let s := fun x : ℝ => if 0 ≤ x then (1 : ℝ) else 0
    loss (fun x => if |x| ≤ 1 then 1 - s x else s x) ≤ loss q := by
  intro s
  let b := fun x : ℝ => if |x| ≤ 1 then 1 - s x else s x
  let P := fun u : ℝ → ℝ => ∫ x, (if 0 ≤ x then 1 - u x else u x) ∂μ
  have hb : P b = μ.real {x : ℝ | |x| ≤ 1} :=
    gaussian_binary_reconstruction_floor.2.2.1 1
  have h : loss b + 4 * (1 : ℝ) * (P q - P b) ≤ loss q :=
    (gaussian_binary_reconstruction_floor.2.2.2 q hm hq).2.2 1
  have hsame : P q = P b := he.trans hb.symm
  simpa only [hsame, sub_self, mul_zero, add_zero] using h

private noncomputable def sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

private noncomputable def band (t x : ℝ) : ℝ := if |x| ≤ t then 1 - sgn x else sgn x

private noncomputable def mass (u : ℝ → ℝ) : ℝ :=
  ∫ x, (if 0 ≤ x then 1 - u x else u x) ∂μ

-- A competitor with a different error mass: the band of radius `2` against the band of
-- radius `1`. The error masses differ, so the correction term does not cancel.
example : loss (band 1) + 4 * (1 : ℝ) * (mass (band 2) - mass (band 1)) ≤ loss (band 2) ∧
    mass (band 1) < mass (band 2) := by
  have hm : Measurable (band 2) :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      (measurable_const.sub (Measurable.ite (measurableSet_le measurable_const measurable_id)
        measurable_const measurable_const))
      (Measurable.ite (measurableSet_le measurable_const measurable_id)
        measurable_const measurable_const)
  have hq (x : ℝ) : band 2 x ∈ Icc (0 : ℝ) 1 := by
    by_cases h : |x| ≤ 2 <;> by_cases hx : 0 ≤ x <;> simp [band, sgn, h, hx]
  refine ⟨(gaussian_binary_reconstruction_floor.2.2.2 (band 2) hm hq).2.2 1, ?_⟩
  have h1 : mass (band 1) = μ.real {x : ℝ | |x| ≤ 1} :=
    gaussian_binary_reconstruction_floor.2.2.1 1
  have h2 : mass (band 2) = μ.real {x : ℝ | |x| ≤ 2} :=
    gaussian_binary_reconstruction_floor.2.2.1 2
  rw [h1, h2]
  -- The annulus `1 < |x| ≤ 2` has positive Gaussian mass.
  have hsub : {x : ℝ | |x| ≤ 1} ⊆ {x : ℝ | |x| ≤ 2} := fun x hx => by
    simp only [mem_ofPred_eq] at hx ⊢; linarith
  have hIoc : Ioc (1 : ℝ) 2 ⊆ {x : ℝ | |x| ≤ 2} \ {x : ℝ | |x| ≤ 1} := fun x hx => by
    simp only [mem_Ioc] at hx
    simp only [mem_sdiff, mem_ofPred_eq, not_le, abs_of_pos (by linarith : (0 : ℝ) < x)]
    exact ⟨hx.2, hx.1⟩
  have hpos : 0 < μ.real (Ioc (1 : ℝ) 2) := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨?_, measure_lt_top _ _⟩
    rw [pos_iff_ne_zero]
    intro h0
    have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    norm_num at this
  have hmeas : MeasurableSet {x : ℝ | |x| ≤ 1} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have := measureReal_mono (μ := μ) hIoc
  rw [measureReal_sdiff hsub hmeas] at this
  linarith

-- At radius `0` the band is the single point `0`, which has zero Gaussian mass.
example : mass (band 0) = 0 := by
  have h : mass (band 0) = μ.real {x : ℝ | |x| ≤ 0} :=
    gaussian_binary_reconstruction_floor.2.2.1 0
  have hs : {x : ℝ | |x| ≤ 0} = {0} := by
    ext x; simp [abs_nonpos_iff]
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [h, hs, measureReal_def, measure_singleton]
  rfl
