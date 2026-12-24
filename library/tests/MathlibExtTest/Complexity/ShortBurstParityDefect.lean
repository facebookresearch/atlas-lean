/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ShortBurstParityDefect
import Mathlib.Tactic

open Finset

-- Scan the actual probe edges on all rotation starts; an interval
-- is detected if its covered selected-edge count is odd.
example :
    let hits := fun (n word len : ℕ) => ((range n).filter fun s =>
      ((List.range len).filter fun j => word.testBit ((s+j)%n) != word.testBit ((s+j+1)%n)).length%2=1).card
    let lottery := fun j => hits 8 85 j+2*hits 8 51 j
    (∃ w : Fin 1024,hits 10 w.val 1=6 ∧ hits 10 w.val 2=8 ∧ hits 10 w.val 3=4) ∧
      lottery 1=16 ∧ lottery 2=16 ∧ lottery 3=16 := by
  intro hits lottery; exact ⟨⟨716,by decide⟩,by decide⟩
