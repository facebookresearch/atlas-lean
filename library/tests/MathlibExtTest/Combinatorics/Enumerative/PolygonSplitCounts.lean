/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.PolygonSplitCounts

/-! # Small polygons and their available splits -/

example : (SimpleGraph.cycleGraph 3)ᶜ.edgeFinset.card = 0 := by
  exact SimpleGraph.card_edgeFinset_compl_cycleGraph (n := 3) (by decide)

example : (SimpleGraph.cycleGraph 5)ᶜ.edgeFinset.card = 5 := by
  exact SimpleGraph.card_edgeFinset_compl_cycleGraph (n := 5) (by decide)

example : ({0, 1, 2} : Finset ℕ).properSubsetsOfCardAtLeastTwo = {{0, 1}, {0, 2}, {1, 2}} := by
  decide
