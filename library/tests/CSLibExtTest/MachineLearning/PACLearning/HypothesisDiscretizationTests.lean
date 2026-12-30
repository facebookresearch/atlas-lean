/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PACLearning.HypothesisDiscretization
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Tests for hypothesis class discretization
-/

namespace Cslib.MachineLearning.PACLearning

open MeasureTheory
open scoped NNReal

-- Three draws of the same point use the growth function at one point.
example : sampleTraceCount (Set.univ : ConceptClass Unit Bool) (fun _ : Fin 3 => ()) ≤
    growthFunction (Set.univ : ConceptClass Unit Bool) 1 := by
  simpa [Set.range_const] using
    sampleTraceCount_le_growthFunction (Set.univ : ConceptClass Unit Bool) (fun _ : Fin 3 => ())

-- Even a single draw can give infinitely many distinct vectors.
example : sampleTraceCount (Set.univ : ConceptClass Unit ℕ) (fun _ : Fin 1 => ()) = ⊤ := by
  have hi : Function.Injective (fun g : Unit → ℕ => g ∘ (fun _ : Fin 1 => ())) := by
    intro g h he
    exact funext fun _ => congrFun he 0
  rw [sampleTraceCount, hi.encard_image, Set.infinite_univ.encard_eq]

-- The candidate always predicts true. Only this order of the arguments attains the threshold.
example : IsDiscretization (Set.univ : Set (ProbabilityMeasure Unit))
    (fun g _ : Bool => if g then 1 else 2) 1 zero_lt_one
    {fun _ => false} {fun _ => true}
    (fun _ _ => Subsingleton.measurable) (fun _ _ => Subsingleton.measurable)
    (fun _ _ _ _ => Subsingleton.measurableSet) := by
  rw [isDiscretization_iff_of_finite]
  simp

end Cslib.MachineLearning.PACLearning
