/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Numbering

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : addr (baseLabel (0,0)) = 0 := rfl
example : addr (post (east 0 0) 7) = 8 := rfl
example : addr (post (north 0 0) 0) = 9 := rfl

example (m : Mesh) (e : Link) (he : e ∈ m.links) :
    addr (post e 7) < m.capacity :=
  Mesh.address_bound (k := 2) he ⟨rfl, by decide⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
