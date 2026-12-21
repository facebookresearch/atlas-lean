/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OddPartLayersOfTheProjectivePlaneMockSeries
meta import MathlibExt.NumberTheory.OddPartLayersOfTheProjectivePlaneMockSeries

#print axioms MetaMathlibExt.odd_part_multiplicities_in_the_projective_plane_mock_series

namespace OddPartLayersTest
open MetaMathlibExt.OnoPlane

-- Two unrestricted colors of size one fill 3 in four ways; adding an optional part gives 7.
#guard configurations 2 3 = 4 ∧ configurations 3 3 = 7
#guard layer 1 4 = 4 ∧ layer 2 4 = 1 ∧ layer 3 4 = 0
#guard number 1 = 1 ∧ number 4 = 5 ∧ number 5 = 8
#guard (List.range 12).map number = [0, 1, 2, 3, 5, 8, 11, 16, 23, 31, 43, 58]

end OddPartLayersTest
