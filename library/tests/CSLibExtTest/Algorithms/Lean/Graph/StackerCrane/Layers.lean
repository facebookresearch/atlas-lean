/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Layers
meta import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Layers

/-! Only subset keys of the requested cardinality are tabulated. -/

namespace Cslib.Algorithms.Lean.StackerCrane.TestsLayers
open MetaMathlibExt.Complexity.NPComplete.StackerCrane

private def check : IO Unit := do
  let M : Catalog := [(0,1,1),(1,2,1),(2,0,1)]
  let U : Finset (Fin 3) := Finset.univ
  unless (keys (M := M) U 2).length == 3 && (keys (M := M) U 4).isEmpty do
    throw (IO.userError "service layer cardinality")
#eval check

end Cslib.Algorithms.Lean.StackerCrane.TestsLayers
