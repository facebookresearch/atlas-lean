/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Scheduling.ParallelMachines.McNaughton.Model
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

/-! Two necessary constraints: machine capacity alone does not prevent a job running twice. -/

namespace Cslib.Scheduling.McNaughton.TestsModel

example (p : Fin 1 → ℚ) (h : p 0 = 2) (S : Finset (Piece 1 2 ℚ)) : ¬ValidAt p S 1 := by
  intro legal; have bound := (capacity_bounds legal).1 0; rw [h] at bound; norm_num at bound
example : horizon (fun _ : Fin 3 => (1 : ℚ)) 2 = 3/2 := by
  norm_num [horizon,longest,List.ofFn_succ]

end Cslib.Scheduling.McNaughton.TestsModel
