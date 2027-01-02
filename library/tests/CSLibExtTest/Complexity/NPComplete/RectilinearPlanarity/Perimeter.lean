/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Perimeter

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : (Mesh.perimeter ⟨1, 1, by decide, by decide⟩).length = 4 := rfl

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
