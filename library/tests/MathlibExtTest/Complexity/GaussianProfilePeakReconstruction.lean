/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianProfilePeakReconstruction
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

open Real Set MeasureTheory ProbabilityTheory

example (a b c : ℝ) (hc : c ∈ Ioo a b) (U v : ℝ → ℝ) (pos : ∀ x ∈ Ioo a b, 0 < U x)
    (du : ∀ x ∈ Ioo a b, HasDerivAt U (v x) x) (dv : ∀ x ∈ Ioo a b, HasDerivAt v (-1 / U x) x)
    (flat : v c = 0) (x : ℝ) (hx : x ∈ Ioo a b) (hz : v x = 0) : U x = U c := by
  simpa [hz] using (gaussian_profile_peak_reconstruction a b c hc U v pos du dv flat x hx).1
