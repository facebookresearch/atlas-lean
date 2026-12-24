/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.VarifoldCurveDistance.Parametrization
/-! # Tests for oriented varifold distance -/

open OrientedVarifold Metric

private def unitT : sphere (0 : ℝ) 1 := ⟨1, by simp⟩
private def sample (p : ℝ × sphere (0 : ℝ) 1) : ℝ := p.2.val

private lemma density_one (f : ℝ × sphere (0 : ℝ) 1 → ℝ) (x : ℝ) :
    density f x 1 = f (x, unitT) := density_unit f x unitT

-- The unit interval has positive length; an odd tangent test changes sign on reversal.
example : arcIntegral id 0 1 sample = 1 := by
  simp [arcIntegral, density_one, sample, unitT]

example : arcIntegral (fun s : ℝ => 1 - s) 0 1 sample = -1 := by
  change arcIntegral (id ∘ fun s : ℝ => 1 - s) 0 1 sample = _
  rw [arcIntegral_reverse id 0 1 1 (fun _ _ => differentiableAt_id)]
  simp [arcIntegral, density_one, sample, unitT]

-- An even test sees length, not signed displacement.
example : arcIntegral (fun s : ℝ => 1 - s) 0 1 (fun _ => (1 : ℝ)) = 1 := by
  change arcIntegral (id ∘ fun s : ℝ => 1 - s) 0 1 (fun _ => (1 : ℝ)) = _
  rw [arcIntegral_reverse id 0 1 1 (fun _ _ => differentiableAt_id)]
  simp [arcIntegral, density_one]

-- At one position the self-kernel is one but the opposite tangent gives exp(-4).
example : gaussianKernel 1 1 ((0 : ℝ), unitT) (0, -unitT) = Real.exp (-4) := by
  norm_num [gaussianKernel, unitT, Real.norm_eq_abs]

-- Zero speed has zero mass, even at different positions.
example : gaussianDistance 1 1 0 1 (fun _ : ℝ => (3 : ℝ)) (fun _ => 8) = 0 := by
  simp [gaussianDistance, arcIntegral, density]

-- Reversing only integration limits is not a geometric orientation change.
example : arcIntegral (id : ℝ → ℝ) 1 0 (fun _ => (1 : ℝ)) = -1 := by
  simp [arcIntegral, density_one]

-- A zero spatial bandwidth loses all spatial separation under real division by zero.
example : gaussianKernel 0 1 ((0 : ℝ), unitT) (3, unitT) = 1 := by simp [gaussianKernel]

-- One directed segment from 0 to 2 puts mass 2 at midpoint 1 with positive tangent.
example : polygonalAtoms (fun _ : Unit => (0 : ℝ)) (fun _ => 2) =
    Finsupp.single (1, unitT) 2 := by
  norm_num [polygonalAtoms, direction, unitT, NormedSpace.normalize, Real.norm_eq_abs]

-- Additivity applies to disconnected images carrying opposite orientations.
open MeasureTheory Set in
example : liftedLength (Icc (0 : ℝ) 1 ∪ Icc 2 3)
      ((Icc (0 : ℝ) 1).piecewise (fun _ => unitT) (fun _ => -unitT)) =
    liftedLength (Icc 0 1) (fun _ => unitT) + liftedLength (Icc 2 3) (fun _ => -unitT) := by
  apply liftedLength_union measurableSet_Icc measurableSet_Icc _ measurable_const measurable_const
  have h : Icc (0 : ℝ) 1 ∩ Icc 2 3 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (by norm_num : ¬ (2 : ℝ) ≤ 1) (hx.2.1.trans hx.1.2)
  simp [h]

open MeasureTheory Set in
-- Both endpoints belong to the oriented support of a non-atomic unit segment.
example : (liftedLength (Icc (0 : ℝ) 1) (fun _ => unitT)).support =
    (fun x : ℝ => (x, unitT)) '' Icc 0 1 :=
  support_liftedLength isCompact_Icc isPreconnected_Icc
    ⟨0, by simp, 1, by simp, zero_ne_one⟩ measurable_const continuousOn_const

open MeasureTheory Set in
-- A singleton image has zero length and cannot be recovered from its measure.
example : liftedLength ({(0 : ℝ)} : Set ℝ) (fun _ => unitT) = 0 := by
  simp [liftedLength, hausdorffMeasure_real]

open MeasureTheory Set MathlibExt.Probability.KernelMeanEmbedding in
-- Full, non-atomic arc length on the same segment distinguishes its two orientations.
example (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (ℝ × sphere (0 : ℝ) 1) ℝ] (hk : ∀ p q, kernelValue H p q = gaussianKernel 1 1 p q) :
    0 < dist (meanEmbedding H (liftedLength (Icc 0 1) (fun _ => unitT)))
      (meanEmbedding H (liftedLength (Icc 0 1) (fun _ => -unitT))) := by
  have fin (t : sphere (0 : ℝ) 1) : IsFiniteMeasure (liftedLength (Icc 0 1) (fun _ => t)) := by
    rw [liftedLength, hausdorffMeasure_real]
    exact Measure.isFiniteMeasure_map _ _
  let : IsFiniteMeasure (liftedLength (Icc 0 1) (fun _ => unitT)) := fin _
  let : IsFiniteMeasure (liftedLength (Icc 0 1) (fun _ => -unitT)) := fin _
  refine lt_of_le_of_ne dist_nonneg fun h => ?_
  have hn : (Icc (0 : ℝ) 1).Nontrivial := ⟨0, by simp, 1, by simp, zero_ne_one⟩
  have he := oriented_image_eq_of_dist_zero zero_lt_one zero_lt_one hk
    isCompact_Icc isPreconnected_Icc hn isCompact_Icc isPreconnected_Icc hn
    measurable_const continuousOn_const measurable_const continuousOn_const h.symm
  have hp : ((0 : ℝ), unitT) ∈ (fun x : ℝ => (x, -unitT)) '' Icc 0 1 :=
    he ▸ ⟨0, by simp, rfl⟩
  obtain ⟨x, _, hx⟩ := hp
  have hbad := congrArg (fun z : ℝ × sphere (0 : ℝ) 1 => (z.2 : ℝ)) hx
  norm_num [unitT] at hbad

-- The width-only distance itself (no supplied RKHS) distinguishes the two regular charts.
open Set in
example : 0 < gaussianDistance 1 1 0 1 id (fun s : ℝ => 1 - s) := by
  let d : ℝ → ℝ := fun s => 1 - s
  have hd' (s : ℝ) : deriv d s = -1 := by simp [d]
  have hc₀ : ∀ t ∈ Icc (0 : ℝ) 1, deriv id t ≠ 0 := by simp
  have hd₀ : ∀ t ∈ Icc (0 : ℝ) 1, deriv d t ≠ 0 := by simp [hd']
  refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h => ?_
  have he := oriented_image_eq_of_gaussianDistance_eq_zero zero_lt_one zero_lt_one zero_lt_one
    id d contDiff_id.contDiffOn (by dsimp [d]; fun_prop) Function.injective_id.injOn
    (fun s _ t _ e => by simpa [d] using e) hc₀ hd₀ h.symm
  have hp : orientedSample id 0 1 hc₀ ⟨0, by simp⟩ ∈ range (orientedSample d 0 1 hd₀) :=
    he ▸ mem_range_self _
  obtain ⟨t, ht⟩ := hp
  have bad := congrArg (fun z : ℝ × sphere (0 : ℝ) 1 => (z.2 : ℝ)) ht
  norm_num [orientedSample, direction, NormedSpace.normalize, hd'] at bad
