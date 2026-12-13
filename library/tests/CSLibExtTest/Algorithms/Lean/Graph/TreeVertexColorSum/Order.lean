/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeVertexColorSum.Order
meta import CSLibExt.Algorithms.Lean.Graph.TreeVertexColorSum.Order

/-! A crossing edge discovers one new vertex, but cycle edges may not be discarded. -/

namespace Cslib.Algorithms.Lean.TreeVertexColorSum.OrderTests

open SimpleGraph

private def check : IO Unit := do
  let path := fromRel (fun x y : Fin 4 => x.val + 1 = y.val)
  unless leafOrder? path 0 == some [(3,2),(2,1),(1,0)] do throw (IO.userError "leaf order")
  unless (leafOrder? (⊤ : SimpleGraph (Fin 3)) 1).isNone &&
      (leafOrder? (⊥ : SimpleGraph (Fin 2)) 1).isNone do throw (IO.userError "non-tree accepted")

#eval check

end Cslib.Algorithms.Lean.TreeVertexColorSum.OrderTests
