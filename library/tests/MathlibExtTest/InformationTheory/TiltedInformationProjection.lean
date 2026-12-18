/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.TiltedInformationProjection

open InformationTheory MeasureTheory

-- Distinct competitors at the same score mean cannot tie the tilt, even at infinite loss.
example {X : Type*} [MeasurableSpace X] (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {f : X → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hm : ∫ x, f x ∂Q = ∫ x, f x ∂(P.tilted f)) (hne : Q ≠ P.tilted f) :
    klDiv (P.tilted f) P < klDiv Q P := by
  obtain ⟨_, hle, heq⟩ := tilted_information_projection P Q hf hb hm
  exact lt_of_le_of_ne hle (fun e => hne (heq.mp e.symm))
