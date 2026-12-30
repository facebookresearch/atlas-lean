/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.EdgesList

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : (Mesh.mk 1 1 (by decide) (by decide)).linkList =
    [east 0 0, east 0 1, north 0 0, north 1 0] := rfl

example : ((pieces (east 0 0) 2).map unordered).Nodup := piece_nodup _ _

example : (pieces (north 0 0) 1).length = 12 := rfl

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
