/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.FunctionSpaces.SobolevInterval1D

/-!
# Tests for the one-dimensional `W^{1,2}` notions

The weak-derivative predicate unfolds to its test-function statement.
-/

namespace WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

/-- The weak-derivative predicate unfolds to its test-function statement. -/
example (L : ℝ) (u g : ℝ → ℝ) (h : IsWeakDeriv1D L u g) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo (0 : ℝ) L →
      ∫ x in Set.Ioo (0 : ℝ) L, u x * deriv φ x =
        -∫ x in Set.Ioo (0 : ℝ) L, g x * φ x :=
  h

end WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted
