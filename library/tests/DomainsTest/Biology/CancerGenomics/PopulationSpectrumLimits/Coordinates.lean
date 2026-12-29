/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Coordinates

open MeasureTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS
open Domains.Biology.CancerGenomics.PopulationSpectrumLimits

example (ω : Noise) : below [5] (below [2] ω) [3] = ω [3, 5, 2] := rfl

example (u : PMF ℕ) : MeasurePreserving
    (fun ω : Noise ↦ ((lifetime 1 ω [], offspring ω []), fun i ↦ below [i] ω))
    (noiseLaw u)
    (((ProbabilityTheory.expMeasure 1).prod u.toMeasure).prod (forestLaw u)) :=
  split_preserves one_pos u
