/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TetrahedralAndSquarePyramidalGaps
meta import MathlibExt.NumberTheory.TetrahedralAndSquarePyramidalGaps

open MetaMathlibExt.FriendlyPyramids

#guard tetra 4 == 20
#guard pyramid 3 == 14
#guard gap 2406 3031 == -335
#guard best 100 == (36, 45, 9)
#guard near.length == 11

/--
info: 'MetaMathlibExt.least_gaps_between_tetrahedral_and_square_pyramidal_numbers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MetaMathlibExt.least_gaps_between_tetrahedral_and_square_pyramidal_numbers
