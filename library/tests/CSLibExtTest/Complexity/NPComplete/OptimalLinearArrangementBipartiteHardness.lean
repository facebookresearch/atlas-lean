/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.OptimalLinearArrangementBipartiteHardness

namespace MetaMathlibExt.Complexity.NPComplete.OptimalLinearArrangementBipartite

/-- The two edges share one star for vertex 2. The isolated vertex 1 gets no edges.
Use radius one to make the numbering and the budget explicit. -/
example : target 4 1 [(2, 0), (2, 3)] 2 =
    (14, [(7, 6), (7, 8), (1, 0), (1, 2), (10, 9), (10, 11),
      (7, 12), (1, 12), (7, 13), (10, 13)], 17) := by decide

/-- Subdivision vertices lie between the centers even with opposite edge orientations. -/
example : cost (layout 4 1 [(2, 0), (2, 3)] [0, 2, 3, 1].idxOf)
    (edges 4 1 [(2, 0), (2, 3)]) = 3 * 2 + 5 * 2 := by decide

/-- A zero budget with no edges is legal in the source. Its image has a positive budget. -/
example : transform (0, [], 0) = (0, [], 1) := by decide

/-- Repeated edges, reversed duplicates, loops, and out-of-range endpoints must not turn
into legal paths by giving each occurrence a fresh middle vertex. -/
example : [([(0, 1), (0, 1)] : List Edge), [(0, 1), (1, 0)], [(1, 1)], [(0, 2)]].all
    (fun E => transform (2, E, 3) == reject) = true := by decide

/-- Both conclusions hold for the bitstring language, not just on promised inputs. -/
example : Cslib.Complexity.NPComplete optimalLinearArrangementBipartiteDec :=
  optimalLinearArrangementBipartite_npComplete

end MetaMathlibExt.Complexity.NPComplete.OptimalLinearArrangementBipartite
