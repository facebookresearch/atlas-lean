/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Cell

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example {m : Mesh} {q : Link → ℤ} (b : m.Balanced q) :
    rotation (Mesh.cell q 0 0) = 4 :=
  (b.square m.wide m.high).2

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
