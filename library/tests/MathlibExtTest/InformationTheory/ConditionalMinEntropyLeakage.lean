/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ConditionalMinEntropyLeakage
import Mathlib.Tactic

namespace ConditionalMinEntropyLeakageTest
open InformationTheory.ConditionalMinEntropyLeakage Finset

-- A rare observation reveals the second bit. The more common observation leaves it fair.
private noncomputable def P (a b : Bool) : ℝ := if a then 7/16 else if b then 0 else 1/8
private theorem bad_rows : bad P (3/4) = {false} := by
  classical
  ext a; cases a <;> norm_num [bad, row, P, Fintype.sum_bool, Bool.exists_bool]

-- Repair changes only the rare row, splitting its mass evenly. Its mass is 1/8 but the
-- exact total variation cost is only 1/16, less than discarding that row altogether.
example : let Q := repair P (3/4)
    (∑ a, row P a) = 1 ∧ row Q false = 1/8 ∧ Q false true = 1/16 ∧
      (∑ a, ∑ b, |P a b - Q a b|) / 2 = 1/16 := by
  classical
  norm_num [repair, bad_rows, row, P, Fintype.sum_bool]

-- A zero marginal carries no exceptional mass even at threshold zero.
example : let Z (a b : Bool) : ℝ := if a && b then 1 else 0
    false ∉ bad Z 0 ∧ true ∈ bad Z 0 := by
  classical
  norm_num [bad, row, Fintype.sum_bool, Bool.exists_bool]

end ConditionalMinEntropyLeakageTest
