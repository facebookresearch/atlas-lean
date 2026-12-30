/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Crossing

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Crossing

example : fitsLayer 5 (some (.nand 3)) := fits_layer (by decide)

example : legal 5 (some (.dup 0)) = false ∧ legal 1 (some (.nand 0)) = false := by decide

example (mask : Option Bool) (z : ℕ × Option Logic.Op) (hz : z ∈ layers mask) :
    fitsLayer z.1 z.2 := fits_layer ((layers_ok mask).2.2.2.1 z hz)
