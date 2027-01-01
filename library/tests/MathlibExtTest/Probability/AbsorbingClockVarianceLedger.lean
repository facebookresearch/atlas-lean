/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AbsorbingClockVarianceLedger
import Mathlib.Tactic

/-! # Local noise contributions to an absorbing walk clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48 and transition matrices, pp. 35–36. Vadhan defines finite-walk hitting times and transitions.
The variance ledger follows from the assumed first- and second-moment equations. -/

open MathlibExt.Probability.AbsorbingClockVarianceLedger
namespace AbsorbingClockVarianceLedgerTest
-- With zero surviving transitions there is no continuation contribution.
example : (Matrix.of fun _ _ : Bool ↦ (0:ℝ)).mulVec (fun i ↦ if i then 2 else 3) true=0 := by
  simp [Matrix.mulVec,dotProduct]
-- Then the clock reads one at every start: both moments are one and the ledger applies.
example (s : Bool) := ledger (fun _ _ ↦ 0) (by simp) (by simp) s (fun j ↦ if j = s then 1 else 0)
  (fun _ ↦ 1) (fun _ ↦ 1) (fun i ↦ by split_ifs <;> norm_num) (by simp)
  (by simp [Matrix.mulVec,dotProduct]) (by simp [Matrix.mulVec,dotProduct])
end AbsorbingClockVarianceLedgerTest
