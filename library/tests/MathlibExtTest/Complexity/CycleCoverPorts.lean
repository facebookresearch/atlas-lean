/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CycleCoverPorts
meta import MathlibExt.Complexity.CycleCoverPorts

open ComplexityTheory.CycleCoverPorts

-- External occupancy order: incoming left, incoming right, outgoing left, outgoing right.
#guard boundary true false false true = 4
#guard boundary false true true false = 4
#guard boundary true false true false = 0
#guard boundary false false false false = 0
#guard boundary true true true true = 0
#guard boundary true false true true = 0

-- The diagonal closure weights do not matter, even with opposite-sign off-diagonal weights.
example : (!![(19 : ℤ), 2-1, 1, -1; -5, 100, 1, 3; 1, 1, -1, 1; 0, 2, 1, 1]).permanent = -12 := by
  rw [closed_permanent]; decide
