/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.OccurrenceRank

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : column [17,3,3,42] 17 = 2 := rfl

example : packGates [((7,true),(3,true),(3,false),(7,true))] =
    [((2,true),(0,true),(0,false),(2,true))] := rfl

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
