/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.MinimumFill.Charges
meta import CSLibExt.Algorithms.Lean.Graph.MinimumFill.Charges

/-! A quadrilateral incurs one forced diagonal, not two directed insertions. -/

namespace Cslib.Algorithms.Lean.MinimumFill.TestsCharges

private def check : IO Unit := do
  let E : Edges 4 := {(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,0),(0,3)}
  unless forced E [0,1,2,3] == {(1,3)} && forced E [1,0,3,2] == {(0,2)} do
    throw (IO.userError "incorrect charged diagonal")
  -- The two-orientation absence conclusion of `endpoints` uses symmetry. Via eliminated
  -- vertex 2 this directed relation charges (0,1) although the reverse edge was present.
  let asymmetric : Edges 3 := {(0,2),(2,1),(1,0)}
  unless (0,1) ∈ forced asymmetric [0,1] && (1,0) ∈ asymmetric do
    throw (IO.userError "incorrect asymmetric suffix charge")
#eval check

end Cslib.Algorithms.Lean.MinimumFill.TestsCharges
