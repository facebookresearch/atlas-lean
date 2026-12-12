/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.KdTree.PlanarRangeReporting
meta import CSLibExt.Algorithms.Lean.DataStructures.KdTree.Planar

/-! # Regressions for the planar kd-tree range reporter -/

namespace Cslib.Algorithms.Lean.KdTree.Planar

-- The empty rank intervals bypass the reporter. Only the four terminal searches
-- and the query's setup are charged.
#guard (preprocess ([] : List (Int × Int))).1.query (0, 0) (0, 0) == ([], 5)

#guard (preprocess ([(3, -2)] : List (Int × Int))).1.query (3, -2) (3, -2) == ([(3, -2)], 11)

-- The vertical query lies on the median point's x coordinate. In the even split
-- this point enters the right half; reportVisits incurs no visit on the left.
#guard (preprocess ([(4, 1), (0, 9)] : List (Int × Int))).1.query (4, 0) (4, 9) == ([(4, 1)], 14)

-- An odd split puts the median in its larger right half. This point is on the
-- horizontal upper edge as well as on both vertical edges of the closed box.
#guard (preprocess ([(9, 0), (1, 8), (4, 3)] : List (Int × Int))).1.query (4, 0) (4, 3) ==
  ([(4, 3)], 18)

private def points : List (Int × Int) := [(6, 3), (1, 8), (9, 5), (4, 1), (2, 6)]

-- Two enclosed points, on opposite sides of the root split; an x-in-range
-- point below the box and a y-in-range point to its right must both be excluded.
#guard (preprocess points).1.query (2, 2) (6, 6) == ([(2, 6), (6, 3)], 25)

#guard (preprocess points).1.query (6, 2) (2, 6) == ([], 16)

end Cslib.Algorithms.Lean.KdTree.Planar
