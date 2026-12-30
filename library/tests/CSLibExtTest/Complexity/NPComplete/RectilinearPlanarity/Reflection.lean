/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Reflection

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : wallX 3 8 = 0 := rfl
example : cellX 3 7 = cellX 3 8 := rfl
example : weights 2 [] (north 7 3) = 1 := rfl
example : weights 2 [] (east 0 0) = 0 := rfl

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
