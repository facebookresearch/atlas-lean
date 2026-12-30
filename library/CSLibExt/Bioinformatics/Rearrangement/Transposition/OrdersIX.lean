/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.Transposition.MarkedOrders

/-!
# Checked shuffles of three backward triples

This group checks two possible orders of the first two triples against all insertions of the third.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph.MarkedEdges

/-- Every insertion of the third triple into `[3, 4, 0, 1, 2, 5]` passes the coverage test. -/
theorem nine16 : (weaves [3, 4, 0, 1, 2, 5] [6, 7, 8]).all (passes 9) = true := by decide

/-- Every insertion of the third triple into `[3, 4, 0, 1, 5, 2]` passes the coverage test. -/
theorem nine17 : (weaves [3, 4, 0, 1, 5, 2] [6, 7, 8]).all (passes 9) = true := by decide

end WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph.MarkedEdges
