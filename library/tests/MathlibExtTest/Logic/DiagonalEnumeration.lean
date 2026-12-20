/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.DiagonalEnumeration

namespace MathlibExt.Logic.DiagonalEnumerationTest

open MathlibExt.Logic.DiagonalEnumerationWanted

-- The first six values run along the diagonals `i + j = 0, 1, 2`.
example : (List.range 6).map pair.val = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)] := rfl

-- The specification gives the step off the wall at `(0, 2)`.
example : pair.val 6 = (3, 0) := pair.property.2.1 5 2 rfl

end MathlibExt.Logic.DiagonalEnumerationTest
