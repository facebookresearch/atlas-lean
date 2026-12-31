/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.ConvectiveLayerHeatBudget
import Mathlib.Tactic.NormNum

/-!
# Surface contact in the layer heat budget

With pressure thickness 2 and heat capacity factor 3, a radiative tendency of 2
gives a heating rate of 12. The net surface input is 6 in both examples.
-/

open EarthScience

-- At the ground the layer gains 6. Reversing the surface flux would give 6 instead of 18.
example :
    ConvectiveLayerHeatBudget 1 3 3 6 2 (fun _ => 2) (fun _ => 3) 10 4 ∧
      ¬ ConvectiveLayerHeatBudget 1 3 3 6 2 (fun _ => 2) (fun _ => 1) 10 4 := by
  norm_num [ConvectiveLayerHeatBudget, smul_eq_mul]

-- Above the ground the adjusted rate stays at 12 even with the same surface input.
example :
    ConvectiveLayerHeatBudget 1 3 5 6 2 (fun _ => 2) (fun _ => 2) 10 4 ∧
      ¬ ConvectiveLayerHeatBudget 1 3 5 6 2 (fun _ => 2) (fun _ => 3) 10 4 := by
  norm_num [ConvectiveLayerHeatBudget, smul_eq_mul]
