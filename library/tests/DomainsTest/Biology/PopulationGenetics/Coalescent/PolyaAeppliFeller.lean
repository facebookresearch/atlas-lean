/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.Coalescent.PolyaAeppliFeller

namespace PolyaAeppliFellerTest

open WantedExt.Biology.PolyaAeppliFellerWanted

/-- With zero drift, the survival rate is `2 / t`. -/
example (t : ℝ) : fellerMu 0 t = 2 / t := by
  simp [fellerMu]

/-- With zero drift, the Laplace exponent uses `β(r; 0) = r / 2`. -/
example (r q : ℝ) : fellerLaplaceExponent 0 r q = q / (1 + q * (r / 2)) := by
  simp [fellerLaplaceExponent]

/-- An ancestral label is a positive-mass atom. -/
example (F : MeasureTheory.FiniteMeasure ℝ) (a : ℝ) :
    a ∈ ancestorLabels F ↔ 0 < (F : MeasureTheory.Measure ℝ) {a} :=
  Iff.rfl

/-- The whole-population ancestor count is the number of ancestral labels. -/
example (F : MeasureTheory.FiniteMeasure ℝ) : wholeAncestorCount F = (ancestorLabels F).ncard :=
  rfl

end PolyaAeppliFellerTest
