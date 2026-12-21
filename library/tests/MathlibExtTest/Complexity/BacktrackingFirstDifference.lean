/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BacktrackingFirstDifference
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example (bits : ℕ → Bool) (w : ℕ → List Bool) (start : w 0 = [])
    (moves : ∀ i < 5, w (i+1) = (w i).tail ∨ ∃ b, w (i+1) = b :: w i)
    (bad : ((range 5).filter fun i => ¬(if (w i).reverse = (List.range (w i).length).map bits
        then w (i+1) = bits (w i).length :: w i else w (i+1) = (w i).tail)).card ≤ 1) :
    (List.range 3).map bits <+: (w 5).reverse := by
  apply backtracking_first_difference bits 3 5 w start moves
  dsimp only
  apply (Nat.add_le_add_right (Nat.mul_le_mul_left 2 bad) 3).trans
  decide
