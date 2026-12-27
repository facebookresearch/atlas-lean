/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.ProbabilityMeasureFamilySupport

open MeasureTheory MeasureTheory.ProbabilityMeasure Set

private lemma familySupport_empty {E : Type*} [TopologicalSpace E] [MeasurableSpace E] :
    familySupport (∅ : Set (ProbabilityMeasure E)) = ∅ := by
  apply Set.subset_empty_iff.mp
  exact sInter_subset_of_mem ⟨isClosed_empty, fun _ h => h.elim⟩

example {E Ω : Type*} [TopologicalSpace E] [MeasurableSpace E] [MeasurableSpace Ω]
    (X : Ω → E) : quasiSureSupport (∅ : Set (ProbabilityMeasure Ω)) X = ∅ := by
  simpa only [quasiSureSupport, image_empty] using (familySupport_empty (E := E))
