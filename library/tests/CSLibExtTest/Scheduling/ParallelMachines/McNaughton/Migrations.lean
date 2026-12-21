/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Scheduling.ParallelMachines.McNaughton.Migrations
import Mathlib.Algebra.Order.Field.Rat
meta import CSLibExt.Scheduling.ParallelMachines.McNaughton.Migrations
meta import Mathlib.Algebra.Order.Field.Rat

/-! The bound of `m-1` genuine migrations is attained; zero-length jobs do not split. -/

namespace Cslib.Scheduling.McNaughton.TestsMigrations

private def check : IO Unit := do
  let S := wrap (fun _ : Fin 4 => (1 : ℚ)) 3 (4/3)
  unless splitJobs S == {1,2} && S.card == 6 do throw (IO.userError "expected two split jobs")
  unless (wrap (fun _ : Fin 3 => (0 : ℚ)) 2 0) == ∅ do throw (IO.userError "zero workload")
#eval check

-- Splitting and migration coincide for wrapped output, not for an arbitrary legal plan.
private def sameMachine : Finset (Piece 1 1 ℚ) := {⟨0,0,0,1⟩, ⟨0,0,1,2⟩}

example : ValidAt (fun _ => (2 : ℚ)) sameMachine 2 ∧
    (0 : Fin 1) ∈ splitJobs sameMachine := by
  unfold ValidAt service sameMachine splitJobs
  decide +kernel

end Cslib.Scheduling.McNaughton.TestsMigrations
