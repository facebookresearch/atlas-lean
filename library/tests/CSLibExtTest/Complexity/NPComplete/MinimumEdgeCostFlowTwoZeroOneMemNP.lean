/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumEdgeCostFlowTwoZeroOneMemNP

/-!
# Certificates for minimum edge-cost flow with capacities 2 and prices 0/1
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlowTwoZeroOne

open MetaMathlibExt.BitstringEncoding
open DirectedTwoCommodityIntegralFlow (Cert)

private def path : Input := (1000000, [(3, 5, 2, 1), (5, 8, 2, 0)], 3, 8, 2, 1)

private def witness : Cert := [((3, 5), 2, 1), ((5, 8), 2, 0)]

-- Sending two units along the first arc incurs its price only once.
example : verify (bitEncode path, bitEncode witness) = true := by decide

-- Both arcs carry flow, so changing both prices to one exceeds the budget.
example : verify
    (bitEncode ((1000000, [(3, 5, 2, 1), (5, 8, 2, 1)], 3, 8, 2, 1) : Input),
      bitEncode ([((3, 5), 2, 1), ((5, 8), 2, 1)] : Cert)) = false := by decide

-- The demand at the sink is met, but the witness creates a unit at vertex 5.
example : verify (bitEncode path, bitEncode ([((3, 5), 1, 1), ((5, 8), 2, 0)] : Cert)) =
    false := by decide

-- The witness cannot lower an input arc's price.
example : verify (bitEncode path, bitEncode ([((3, 5), 2, 0), ((5, 8), 2, 0)] : Cert)) =
    false := by decide

-- A truncated frame is not a certificate.
example : verify (bitEncode path, [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlowTwoZeroOne
