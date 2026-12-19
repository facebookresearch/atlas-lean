/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.MinimumFill.Encoding
meta import CSLibExt.Algorithms.Lean.Graph.MinimumFill.Encoding

/-! Reverse-oriented input is recognized while emitted undirected edges use original IDs. -/

namespace Cslib.Algorithms.Lean.MinimumFill.TestsEncoding

private def check : IO Unit := do
  let E := input (3,[(2,0)],1)
  unless E == {(0,2),(2,0)} && serialize ({(0,1),(0,2)} : Edges 3) == [(0,1),(0,2)] do
    throw (IO.userError "edge encoding")
#eval check

end Cslib.Algorithms.Lean.MinimumFill.TestsEncoding
