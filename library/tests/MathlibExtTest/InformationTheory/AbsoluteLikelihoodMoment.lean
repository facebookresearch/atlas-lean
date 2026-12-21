/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.AbsoluteLikelihoodMoment

open MeasureTheory InformationTheory

-- Unlike a symmetric-divergence bound, no domination in the reverse direction is needed.
example {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (h : P ≪ Q) (hf : klDiv P Q ≠ ⊤) :
    (∫ x, |llr P Q x| ∂P) ≤ (klDiv P Q).toReal + 2 / Real.exp 1 :=
  (absolute_likelihood_moment P Q h).2.2 hf
