/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardinessMemNP

/-! # Checks for the single-server total tardiness verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardiness

open MetaMathlibExt.BitstringEncoding

example : twoMachineSingleServerUnitTotalTardinessDec ∈ Cslib.Complexity.NP :=
  twoMachineSingleServerUnitTotalTardiness_mem_NP

example : verify (bitEncode (([], 0) : Instance), []) = true := by decide
example : verify ([true], []) = false := by decide
example : verify (bitEncode (([], 0) : Instance), [true]) = false := by decide

-- Two identical jobs with empty setups can run simultaneously on different machines.
-- Each finishes at time one and is one unit late.
private def jobs (k : ℕ) := bitEncode (([(0, 0), (0, 0)], k) : Instance)

private def witness (m p : ℕ) :=
  delimit (pack ⟨1, 0, 0, 0, 1, 0, 1, 2, 2⟩) ++
  delimit (pack ⟨2, m, 0, 0, 1, p, p + 1, p + 2, p + 2⟩)

example : verify (jobs 2, witness 1 1) = true := by decide
example : verify (jobs 1, witness 1 1) = false := by decide
-- A machine collision and a reset of the running cost are both detected.
example : verify (jobs 2, witness 0 1) = false := by decide
example : verify (jobs 1, witness 1 0) = false := by decide

-- Nonempty setups cannot overlap, even on distinct machines.
example : verify (bitEncode (([(1, 2), (1, 2)], 0) : Instance),
    delimit (pack ⟨1, 0, 0, 1, 2, 0, 0, 3, 3⟩) ++
    delimit (pack ⟨2, 1, 0, 1, 2, 0, 0, 3, 3⟩)) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardiness
