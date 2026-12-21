/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Posterior risk of a sign decision

For a real posterior law, the least error probability of a choice between the two strict
signs is at least the posterior mass at zero.
-/

@[expose] public section

namespace Cslib.MachineLearning.Bayesian

open MeasureTheory

/-- For a posterior distribution on the real line, the local false sign rate is the smaller
of the probabilities of the two closed half-lines at zero. Both sign decisions count a zero
as an error. For an arbitrary measure the same formula uses real-valued masses, with an
infinite mass read as zero.

Source: [S. M. Urbut et al., *Flexible statistical methods for estimating and testing effects
in genomic studies with multiple conditions* (Online Methods, Posterior calculations)
(not read; unverified)][urbut2019mash]. -/
noncomputable def localFalseSignRate (μ : Measure ℝ) : ℝ :=
  min (μ.real (Set.Ici 0)) (μ.real (Set.Iic 0))

/-- **The local false sign rate bounds the mass at zero.**
Under any finite real posterior measure, the mass at zero is at most the local false
sign rate, the smaller of the two closed half-line masses at zero. -/
theorem mass_zero_le_localFalseSignRate (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.real {0} ≤ localFalseSignRate μ :=
  le_min (measureReal_mono (Set.singleton_subset_iff.mpr Set.self_mem_Ici))
    (measureReal_mono (Set.singleton_subset_iff.mpr Set.self_mem_Iic))

end Cslib.MachineLearning.Bayesian
