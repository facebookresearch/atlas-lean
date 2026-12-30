/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.GridProjection

open MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

open MetaMathlibExt.Complexity.NPComplete.TriangleFreeIndependentSet

example : ¬ HasK33Subdivision (Graph (grid 3 1 [])) := grid_excludes _ (by decide) _
example : ¬ HasK33Subdivision (Graph (grid 4 2 [true, false])) :=
  grid_excludes _ (by decide) _
