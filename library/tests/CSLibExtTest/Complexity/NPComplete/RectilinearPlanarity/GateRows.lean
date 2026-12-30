/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.GateRows

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : gateWV 3 4 5 = 2 := rfl
example : gateWV 3 4 11 = 0 := rfl
example (g : Gate) : gateWH 3 g 4 4 = 2 := rfl
example (g : Gate) : gateWH 3 g 5 4 = 0 := rfl

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
