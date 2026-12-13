/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeVoterAppealEvidenceGap
import Mathlib.Tactic

open Finset

-- One common-copy ticket to three independent-panel tickets. Count
-- each observed majority-positive type conditional on positive truth;
-- the reversed word gives the other truth likelihood. Two unanimous
-- panels beat three opposed split panels, but one loses to two splits
-- even with a cancelling pair of unanimous panels present.
example :
    let count := fun (k : ℕ) => (if k=3 then 18 else if k=0 then 9 else 0)+
      3*∑ m : Fin 8,if ((List.range 3).filter m.val.testBit).length=k then
        ∏ i : Fin 3,(if m.val.testBit i.val then 2 else 1) else (0:ℕ)
    (count 3)^2*(count 1)^3>(count 0)^2*(count 2)^3 ∧
      (count 3)^2*count 0*(count 1)^2<(count 0)^2*count 3*(count 2)^2 := by decide
