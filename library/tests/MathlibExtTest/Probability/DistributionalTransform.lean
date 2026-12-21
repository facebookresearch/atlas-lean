/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.DistributionalTransform

@[expose] public section

open MeasureTheory ProbabilityTheory Set MathlibExt.Probability
open scoped unitInterval

namespace MathlibExtTest.Probability.DistributionalTransform

/-- At the atom of a point mass the transform is `θ` itself: the uniform variable spreads the
atom over `[0, 1]`. -/
example (c θ : ℝ) : distribTransform (Measure.dirac c) c θ = θ := by
  simp [distribTransform, measureReal_def]

/-- Below the atom of a point mass the transform is `0`, above it `1`, whatever `θ`. -/
example (c x θ : ℝ) (hx : x < c) : distribTransform (Measure.dirac c) x θ = 0 := by
  have h1 : c ∉ Iio x := fun h => (lt_asymm hx) h
  have h2 : c ∉ ({x} : Set ℝ) := fun h => hx.ne (h.symm ▸ rfl)
  simp [distribTransform, measureReal_def, Measure.dirac_apply', h1, h2]

example (c x θ : ℝ) (hx : c < x) : distribTransform (Measure.dirac c) x θ = 1 := by
  have h1 : c ∈ Iio x := hx
  have h2 : c ∉ ({x} : Set ℝ) := fun h => hx.ne (h.symm ▸ rfl)
  simp [distribTransform, measureReal_def, Measure.dirac_apply', h1, h2]

/-- Without atoms the transform is the distribution function: for the uniform law on `[0, 1]`
and `x ∈ [0, 1]` it is `x`, whatever `θ`. -/
example (x θ : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    distribTransform (volume.restrict (Icc (0 : ℝ) 1)) x θ = x := by
  have h : Iio x ∩ Icc (0 : ℝ) 1 = Ico 0 x := by
    ext y
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨hyx, hy0, -⟩
      exact ⟨hy0, hyx⟩
    · rintro ⟨hy0, hyx⟩
      exact ⟨hyx, hy0, hyx.le.trans hx.2⟩
  simp [distribTransform, measureReal_def, Measure.restrict_apply measurableSet_Iio, h, hx.1]

/-- A constant random variable has a single atom of mass `1`; its distributional transform is
still uniform on `[0, 1]`. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ) :
    HasLaw (fun q : Ω × I => distribTransform (μ.map fun _ => c) c q.2)
      (volume.restrict (Icc (0 : ℝ) 1)) (μ.prod volume) :=
  hasLaw_distribTransform (X := fun _ => c) aemeasurable_const

/-- The transform of a random variable stays in `[0, 1]` for `θ ∈ [0, 1]`. -/
example (m : Measure ℝ) [IsProbabilityMeasure m] (x : ℝ) (θ : I) :
    distribTransform m x θ ∈ Icc (0 : ℝ) 1 :=
  ⟨add_nonneg measureReal_nonneg (mul_nonneg θ.2.1 measureReal_nonneg),
    (distribTransform_le_cdf m x θ.2.2).trans (cdf_le_one m x)⟩

end MathlibExtTest.Probability.DistributionalTransform
