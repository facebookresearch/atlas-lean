/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AffineTriplesOfThirteenthRoots
meta import MathlibExt.NumberTheory.AffineTriplesOfThirteenthRoots

#print axioms MetaMathlibExt.three_affine_classes_of_sums_of_three_thirteenth_roots_of_unity

open MetaMathlibExt.ThirteenTriples

-- `affine` and `support`: the map $x\mapsto 2x+1$ sends $\{0,1,2\}$ to $\{1,3,5\}$.
#guard support (affine (2, 1) (base 0)) == {1, 3, 5}

-- `triple` and `tag`: the first entries of the table and their orbit labels.
#guard triple 0 == (0, 1, 2) && tag 0 == 0
#guard triple 1 == (0, 1, 3) && tag 1 == 1
#guard triple 285 == (10, 11, 12) && tag 285 == 0
