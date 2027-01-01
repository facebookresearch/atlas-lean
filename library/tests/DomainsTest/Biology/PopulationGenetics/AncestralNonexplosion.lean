/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.AncestralNonexplosion

open WantedExt.Biology.KilledAncestralSelectionGraphWanted
open scoped NNReal ENNReal

open MeasureTheory Filter

-- The same event times diverge before we erase the labels.
example (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (n : ℕ) :
    ∀ᵐ ω ∂markedLaw σ ϑ ν n, Tendsto (jumpTime (forgetMarks ω)) atTop atTop :=
  ae_of_ae_map measurable_forgetMarks.aemeasurable (jumpLaw_nonexplosion σ ϑ ν n)

-- Even the padding events at zero eventually exceed any specified horizon.
example (ν : Fin 2 → ℝ≥0) (r : ℝ) :
    ∀ᵐ ω ∂jumpLaw 0 0 ν 0, ∀ᶠ j in atTop, r < jumpTime ω j := by
  filter_upwards [jumpLaw_nonexplosion 0 0 ν 0] with ω h
  exact h.eventually (eventually_gt_atTop r)
