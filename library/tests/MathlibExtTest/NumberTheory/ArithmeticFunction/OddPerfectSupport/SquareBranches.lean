/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.SquareBranches

/-! # The named branches for exponent two -/

namespace MetaMathlibExt.OddPerfectSupport

example : squareSeventeen.map (fun x => bases x.1) = [[17, 13, 11, 31, 5, 7]] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
-- Compute the first few entries of the longer list.
example : ((squareBands.drop 7).take 1).map (fun x => bases x.1) =
    [[953, 19, 17, 13, 11, 31, 5, 7]] := by
  decide +kernel

end MetaMathlibExt.OddPerfectSupport
