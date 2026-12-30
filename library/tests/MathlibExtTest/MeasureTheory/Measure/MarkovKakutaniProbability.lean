/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Measure.MarkovKakutaniProbability

import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open scoped ENNReal
open MathlibExt.MarkovKakutaniProbability

namespace MathlibExtTest.MeasureTheory.Measure.MarkovKakutaniProbability

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [HasOuterApproxClosed Y]

-- Commuting maps with a common fixed point fix the Dirac mass there.
example {ι : Type*} (Φ : ι → Y → Y) (hΦ : ∀ i, Continuous (Φ i))
    (hcomm : ∀ i j, Φ i ∘ Φ j = Φ j ∘ Φ i) (x : Y) (hx : ∀ i, Φ i x = x) :
    ∃ μ ∈ ({Measure.dirac x} : Set (Measure Y)), ∀ i, μ.map (Φ i) = μ := by
  refine exists_common_fixed Φ hΦ hcomm (fun ν hν ↦ ?_) ?_ ⟨_, rfl⟩ ?_ ?_
  · rw [Set.mem_singleton_iff.1 hν]
    infer_instance
  · refine Set.Subsingleton.isCompact fun ν hν ν' hν' ↦ ?_
    exact ProbabilityMeasure.toMeasure_injective
      ((Set.mem_singleton_iff.1 hν).trans (Set.mem_singleton_iff.1 hν').symm)
  · rintro ν₁ rfl ν₂ rfl a b hab
    rw [Set.mem_singleton_iff, ← add_smul, hab, one_smul]
  · rintro i ν rfl
    rw [Set.mem_singleton_iff, Measure.map_dirac' (hΦ i).measurable, hx]

end MathlibExtTest.MeasureTheory.Measure.MarkovKakutaniProbability
