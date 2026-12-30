/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.UnitChainPacking.Color

open MetaMathlibExt.Complexity.NPComplete.UnitChainPacking
open MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal

example : (colorItems 3 [(2, 0)]).sum = 30 * quota 3 1 :=
  (color_packing (n := 3) (es := [(2, 0)]) (by decide) (by decide) (by decide)).2.1

example : (colorItems 3 [(2, 0), (0, 2)]).length = 240 :=
  (color_packing (n := 3) (es := [(2, 0), (0, 2)]) (by decide) (by decide) (by decide)).1

-- With three vertices and one edge, the first-coordinate multiplicity changes at nine.
example :
    ((colorTriples 3 [(2, 0)]).filter fun t => decide (t.1 = 8)).length = 2 ∧
    ((colorTriples 3 [(2, 0)]).filter fun t => decide (t.1 = 9)).length = 3 := by
  decide
