/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.CameronMartin
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Tactic

/-! # Translations along and across a Gaussian line, and a singular cusp on path space -/

open MeasureTheory ProbabilityTheory Filter Set Real Topology
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.CameronMartin

private noncomputable abbrev axis : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ
private noncomputable abbrev law := (gaussianReal 0 1).map axis

private lemma center : (∫ z, z ∂law) = 0 := by
  change (∫ z, id z ∂(gaussianReal 0 1).map axis) = 0
  rw [integral_map axis.measurable.aemeasurable aestronglyMeasurable_id]
  change (∫ x, axis x ∂gaussianReal 0 1) = _
  rw [axis.integral_comp_id_comm IsGaussian.integrable_id]
  have he : (∫ x : ℝ, x ∂gaussianReal 0 1) = 0 := integral_id_gaussianReal
  rw [he, map_zero]

-- This Gaussian is supported on a line, but is not a point mass. A shift along the line
-- is equivalent; any nonzero vertical component makes the translated measure singular.
example (s t : ℝ) : (law.map (· + (s, t)) ≪ law ↔ t = 0) ∧
    (law.map (· + (s, t)) ⟂ₘ law ↔ t ≠ 0) := by
  have he : IsCameronMartinDirection law (s, t) ↔ t = 0 := by
    constructor
    · rintro ⟨C, hC⟩
      have h := hC (ContinuousLinearMap.snd ℝ ℝ ℝ)
      rw [variance_map (by fun_prop) axis.measurable.aemeasurable] at h
      change |t| ≤ C * √(variance (fun _ : ℝ ↦ 0) (gaussianReal 0 1)) at h
      change |t| ≤ C * √(variance 0 (gaussianReal 0 1)) at h
      simpa [variance_zero] using h
    · rintro rfl; refine ⟨|s|, fun L ↦ ?_⟩
      let a := L (1, 0)
      have hv (x : ℝ) : L (axis x) = a * x := by
        change L (x, 0) = _
        rw [show (x, (0 : ℝ)) = x • (1, 0) by simp, map_smul]; exact mul_comm ..
      rw [variance_map L.measurable.aemeasurable axis.measurable.aemeasurable,
        show (L ∘ axis) = (a * ·) from funext hv]
      have he : variance (a * ·) (gaussianReal 0 1) = a ^ 2 := by
        simpa only [id_eq, variance_id_gaussianReal, NNReal.coe_one, mul_one] using
          variance_const_mul a id (gaussianReal 0 1)
      rw [he]
      change |L (axis s)| ≤ _; rw [hv]; simp [abs_mul, Real.sqrt_sq_eq_abs, mul_comm]
  obtain ⟨ha, hb⟩ := IsGaussian.translation_dichotomy law center (s, t)
  exact ⟨ha.trans he, hb.trans (not_congr he)⟩

-- For Wiener covariance, the point evaluations alone detect a shift growing like t^(1/4)
-- at zero. No identification of the whole path-space Cameron–Martin space is needed.
private abbrev I := Icc (0 : ℝ) 1
private noncomputable def cusp : C(I, ℝ) :=
  ⟨fun t ↦ √(√t.val), continuous_sqrt.comp (continuous_sqrt.comp continuous_subtype_val)⟩

example (μ : Measure C(I, ℝ)) [IsGaussian μ] (hc : (∫ x, x ∂μ) = 0)
    (hv : ∀ t : I, variance (ContinuousMap.evalCLM ℝ t : C(I, ℝ) →L[ℝ] ℝ) μ = t.val) :
    μ.map (· + cusp) ⟂ₘ μ := by
  apply ((IsGaussian.translation_dichotomy μ hc cusp).2).2
  rintro ⟨C, hC⟩
  let a := 1 / (|C| + 2)
  have hpos : 0 < a := by dsimp [a]; positivity
  have hle : a ≤ 1 := by dsimp [a]; apply (div_le_one (by positivity)).2; linarith [abs_nonneg C]
  let t : I := ⟨a ^ 4, ⟨by positivity, pow_le_one₀ hpos.le hle⟩⟩
  have h := hC (ContinuousMap.evalCLM ℝ t); rw [hv] at h
  change |√(√(a ^ 4))| ≤ C * √(a ^ 4) at h
  rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq hpos.le,
    abs_of_pos hpos] at h
  have h' : 1 ≤ C * a := (mul_le_mul_iff_left₀ hpos).1 (by nlinarith)
  dsimp [a] at h'; rw [mul_one_div] at h'; have := (le_div_iff₀ (by positivity)).1 h'
  linarith [le_abs_self C]

-- For N(0,4) translated by 6, the score variance is 9 (not the squared Euclidean shift 36).
example : ∃ G : ℝ → ℝ, HasLaw G (gaussianReal 0 9) (gaussianReal 0 4) ∧
    (gaussianReal 0 4).map (· + 6) = (gaussianReal 0 4).withDensity
      (fun x ↦ ENNReal.ofReal (exp (G x - 9 / 2))) := by
  let μ := gaussianReal 0 4
  have hc : (∫ x, x ∂μ) = 0 := integral_id_gaussianReal
  have hV (L : StrongDual ℝ ℝ) : variance L μ = (L 1) ^ 2 * 4 := by
    have he : ⇑L = fun x ↦ L 1 * id x := by
      funext x; rw [show L x = L (x • (1 : ℝ)) by simp, map_smul]; exact mul_comm ..
    rw [he, variance_const_mul, variance_id_gaussianReal]; norm_num
  have hb (L : StrongDual ℝ ℝ) : |L 6| ≤ 3 * √(variance L μ) := by
    rw [hV, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, show L 6 = 6 * L 1 by
      rw [show (6 : ℝ) = (6 : ℝ) • (1 : ℝ) by norm_num, map_smul]; norm_num, abs_mul]
    norm_num; linarith
  have hdir : IsCameronMartinDirection μ 6 := ⟨3, hb⟩
  obtain ⟨G, v, hl, _, he, _, _, _, hbest⟩ := hdir.translation_density hc
  have hu : √(v : ℝ) ≤ 3 := hbest.2 ⟨by norm_num, hb⟩
  have hd := hbest.1.2 (ContinuousLinearMap.id ℝ ℝ)
  rw [hV] at hd; norm_num at hd
  have hs : √(v : ℝ) = 3 := by linarith
  have hv : (v : ℝ) = 9 := calc
    (v : ℝ) = (√(v : ℝ)) ^ 2 := (Real.sq_sqrt (NNReal.coe_nonneg v)).symm
    _ = 9 := by rw [hs]; norm_num
  have hev : v = 9 := by exact_mod_cast hv
  subst v; exact ⟨G, hl, by simpa using he⟩

end MathlibExtTest.Probability.CameronMartin
