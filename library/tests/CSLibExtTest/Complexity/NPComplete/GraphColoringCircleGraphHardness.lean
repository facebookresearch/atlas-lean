/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphColoringCircleGraphHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # Tests for the reduction from SAT to coloring circle graphs -/

namespace CSLibExtTest.Complexity.NPComplete.GraphColoringCircleGraphHardness

open MetaMathlibExt.Complexity.NPComplete GraphColoringCircleGraph

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec graphColoringCircleGraphDec :=
  satDec_polyManyOneRed_graphColoringCircleGraph

-- Together with membership in NP, the reduction gives NP-completeness.
example : Cslib.Complexity.NPComplete graphColoringCircleGraphDec :=
  .mk graphColoringCircleGraph_mem_NP (.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_graphColoringCircleGraph)

end CSLibExtTest.Complexity.NPComplete.GraphColoringCircleGraphHardness
