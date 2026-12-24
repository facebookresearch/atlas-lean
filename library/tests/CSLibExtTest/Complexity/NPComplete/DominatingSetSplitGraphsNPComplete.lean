/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphsNPComplete

/-!
# DOMINATING SET on split graphs is NP-complete: tests
-/

namespace CSLibExtTest.Complexity.NPComplete.DominatingSetSplitGraphsNPComplete

open MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete dominatingSetSplitGraphsDec :=
  dominatingSetSplitGraphs_npComplete

-- The same statement with the complexity library's NP-completeness predicate.
example : Cslib.Complexity.NPComplete dominatingSetSplitGraphsDec :=
  dominatingSetSplitGraphs_npComplete

example : Cslib.Complexity.NPHard dominatingSetSplitGraphsDec :=
  dominatingSetSplitGraphs_npComplete.2

end CSLibExtTest.Complexity.NPComplete.DominatingSetSplitGraphsNPComplete
