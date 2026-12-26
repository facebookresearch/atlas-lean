/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.Lamperti
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Tactic

/-! # Tests for Lamperti's correspondence and its persistence consequences -/

open MeasureTheory ProbabilityTheory ProbabilityTheory.Lamperti Real Set Filter
open scoped NNReal Topology

namespace MathlibExtTest.Probability.Lamperti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private def atPositiveTime (s : Ioi (0 : ℝ)) : ℝ≥0 := ⟨s.val, s.2.le⟩

-- Brownian scaling gives the joint law at any finite family of times, including ties.
private lemma brownian_scaling (hB : IsPreBrownianReal B P) :
    SelfSimilar (1 / 2) (fun s ↦ B (atPositiveTime s)) P := by
  intro c I _ t
  classical
  let _ := Fintype.ofFinite I
  let c' := atPositiveTime c
  have hc : c' ≠ 0 := fun h ↦ c.2.ne' (congrArg NNReal.toReal h)
  let J := Finset.univ.image (fun i ↦ atPositiveTime (t i))
  let j (i : I) : J := ⟨atPositiveTime (t i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let F (z : J → ℝ) (i : I) := √(c : ℝ) * z (j i)
  have hm : Measurable F := Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply _)
  have h := (((hB.smul hc).hasLaw J).identDistrib (hB.hasLaw J)).comp hm
  change IdentDistrib (fun ω i ↦ √(c : ℝ) * ((√(c : ℝ))⁻¹ * B (c' * atPositiveTime (t i)) ω))
    (fun ω i ↦ √(c : ℝ) * B (atPositiveTime (t i)) ω) P P at h
  simp only [mul_inv_cancel_left₀ (sqrt_pos.2 c.2).ne'] at h
  have htime (s : Ioi (0 : ℝ)) : c' * atPositiveTime s =
      atPositiveTime ⟨c.val * s.val, mul_pos c.2 s.2⟩ := by
    apply NNReal.isEmbedding_coe.injective
    rfl
  simpa only [sqrt_eq_rpow, htime] using h

-- The normalized Brownian process is strictly stationary; no Gaussian covariance shortcut.
example (hB : IsBrownianReal B P) :
    StrictStationary (toLogTime (1 / 2) (fun t ↦ B (atPositiveTime t))) P := by
  let H : Ioi (0 : ℝ) := ⟨1 / 2, by norm_num⟩
  let Y : {Z // SelfSimilar H Z P} := ⟨_, brownian_scaling hB.toIsPreBrownianReal⟩
  obtain ⟨e, hf, _⟩ := correspondence H P
  exact hf Y ▸ (e Y).property

-- The window [2,6] becomes [0,log 3], rather than [0,log 6] or [0,log 4].
example (hB : IsBrownianReal B P) :
    P {ω | ∀ s : Ioi (0 : ℝ), (s : ℝ) ∈ Icc 2 6 → 0 ≤ B (atPositiveTime s) ω} =
      P {ω | ∀ T ∈ Icc 0 (log 3), 0 ≤ toLogTime (1 / 2) (fun s ↦ B (atPositiveTime s)) T ω} := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let a : Ioi (0 : ℝ) := ⟨2, by norm_num⟩
  let b : Ioi (0 : ℝ) := ⟨6, by norm_num⟩
  have hc : Continuous atPositiveTime := by
    apply NNReal.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun s : Ioi (0 : ℝ) => (s : ℝ))
    exact continuous_subtypeVal
  have h := persistence ⟨1 / 2, by norm_num⟩ (brownian_scaling hB.toIsPreBrownianReal)
    (hB.cont.mono fun ω hw ↦ hw.comp hc) a b (by change (2 : ℝ) ≤ 6; norm_num)
  have hr : (b : ℝ) / a = 3 := by norm_num [a, b]
  rw [hr] at h
  exact h

-- The inverse reproduces a signed stationary constant path with a nonunit exponent.
example (z : Ω → ℝ) (hz : Measurable z) :
    SelfSimilar 2 (fun s ω ↦ (s : ℝ) ^ (2 : ℝ) * z ω) P := by
  let H : Ioi (0 : ℝ) := ⟨2, by norm_num⟩
  have hs : StrictStationary (fun _ ↦ z) P := fun _ _ _ _ ↦
    IdentDistrib.refl (Measurable.of_eval (fun _ ↦ hz)).aemeasurable
  let X : {Z // StrictStationary Z P} := ⟨_, hs⟩
  obtain ⟨e, _, hg⟩ := correspondence H P
  change SelfSimilar H (fromLogTime H X.val) P
  rw [← hg X]
  exact (e.symm X).property


-- A path that is always negative has zero survival probability. Its exponent cannot be
-- reported as zero merely because the totalized real logarithm sends zero to zero.
example : let P : Measure Unit := Measure.dirac ()
    let Y := fromLogTime 1 (fun _ (_ : Unit) ↦ (-1 : ℝ))
    ¬ ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ L in atTop,
      P.real {ω | ∀ T ∈ Icc (0 : ℝ) L, 0 ≤ toLogTime 1 Y T ω} = exp ((-0 + e L) * L) := by
  intro P Y
  let H : Ioi (0 : ℝ) := ⟨1, by norm_num⟩
  have hs : StrictStationary (fun _ (_ : Unit) ↦ (-1 : ℝ)) P := fun _ _ _ _ ↦
    IdentDistrib.refl measurable_const.aemeasurable
  let X : {Z // StrictStationary Z P} := ⟨_, hs⟩
  obtain ⟨e, _, hb⟩ := correspondence H P
  have hY : SelfSimilar H Y P := by
    change SelfSimilar H (fromLogTime H X.val) P
    rw [← hb X]; exact (e.symm X).property
  have hc : ∀ᵐ ω ∂P, Continuous fun s ↦ Y s ω := .of_forall fun ω ↦ by
    simp only [Y, fromLogTime, Real.rpow_one, mul_neg, mul_one]
    exact continuous_subtype_val.neg
  intro hexp
  obtain ⟨g, _, hg⟩ := (persistence_rate H hY hc ⟨1, by norm_num⟩ 0).1 hexp
  obtain ⟨r, hr, hr'⟩ := (hg.and (eventually_ge_atTop (1 : ℝ))).exists
  have hz : {ω : Unit | ∀ s : Ioi (0 : ℝ), (s : ℝ) ∈ Icc 1 (1 * r) → 0 ≤ Y s ω} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro ω hω
    have hn := hω ⟨1, by norm_num⟩ ⟨le_rfl, by simpa using hr'⟩
    norm_num [Y, fromLogTime] at hn
  change P.real {ω : Unit | ∀ s : Ioi (0 : ℝ), (s : ℝ) ∈ Icc 1 (1 * r) → 0 ≤ Y s ω} = _ at hr
  simp only [hz, measureReal_empty] at hr
  exact (rpow_pos_of_pos (zero_lt_one.trans_le hr') _).ne' hr.symm

end MathlibExtTest.Probability.Lamperti
