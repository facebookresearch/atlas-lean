/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.PointSurfaceBalance
import Mathlib.Tactic.NormNum

/-!
# Regression checks for the point surface balance at a stake

A worked stake reading: 0.3 m of firn at 500 kg/m³ removed from below a stake top.
-/

open WantedExt.EarthScience

-- Accumulation 0.4 and ablation -1.1 m w.e. give the balance -0.7 m w.e.; the surface dropped
-- from 1.2 m to 1.5 m below the stake top, so 0.3 m of 500 kg/m³ material was lost: -0.15 m w.e.
example :
    pointSurfaceBalance 0.4 (-1.1) 500 3 1.8 1.5 1.2 1.5 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) = ⟨(-0.7, -0.15), by norm_num [waterDensity],
        by norm_num [waterDensity],
        by norm_num [waterEquivalentDepth, waterDensity]⟩ := by
  apply Subtype.ext
  change ((0.4 : ℝ) + -1.1, (500 : ℝ) / waterDensity * (1.2 - 1.5)) = (-0.7, -0.15)
  norm_num [waterDensity]
