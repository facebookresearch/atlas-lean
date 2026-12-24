/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Scheduling.ParallelMachines.McNaughton.Wrap
import Mathlib.Algebra.Order.Field.Rat
meta import CSLibExt.Scheduling.ParallelMachines.McNaughton.Wrap
meta import Mathlib.Algebra.Order.Field.Rat

/-! The boundary job's second-machine piece runs earlier in wall time, with a gap. -/

namespace Cslib.Scheduling.McNaughton.TestsWrap

private def check : IO Unit := do
  let S := wrap (fun _ : Fin 3 => (1 : ℚ)) 2 (3/2)
  let a : Piece 3 2 ℚ := ⟨1,0,1,3/2⟩
  let b : Piece 3 2 ℚ := ⟨1,1,0,1/2⟩
  unless a ∈ S && b ∈ S && S.card == 4 && service S 1 == 1 do throw (IO.userError "split timing")
  let exactFit := wrap (fun _ : Fin 2 => (1 : ℚ)) 2 1
  unless exactFit.card == 2 do throw (IO.userError "boundary touch emitted an empty interval")
#eval check

end Cslib.Scheduling.McNaughton.TestsWrap
