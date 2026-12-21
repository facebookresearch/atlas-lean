/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HalfShiftCutThreshold
import Mathlib.Tactic

open Finset

-- Sum the actual errors at six linear cut locations. Work in doubled
-- units so the half-slot target is counted without any rounding.
example :
    let bill := fun (w : Fin 6 → ℕ) (t : ℤ) => ∑ i : Fin 6,(2*|(w i:ℤ)-i.val|-t)^2
    let half := bill ![3,4,5,0,1,2]; let edge := bill ![2,4,5,0,1,3]
    let interior := bill ![4,3,5,0,1,2]
    edge 4<half 4 ∧ edge 5=half 5 ∧ half 5 < interior 5 ∧ half 6<edge 6 := by decide
