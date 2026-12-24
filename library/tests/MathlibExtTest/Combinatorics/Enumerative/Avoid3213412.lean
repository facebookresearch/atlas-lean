/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Avoid3213412
import Mathlib.Data.Fintype.Perm

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

private def avoiders3412 (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412

-- Enumerate permutations directly, without the recurrence. Deciding this scans every
-- permutation and every map of pattern positions, which needs a deeper recursion limit.
set_option maxRecDepth 8192 in
example : [(avoiders3412 1).card, (avoiders3412 2).card, (avoiders3412 3).card,
    (avoiders3412 4).card] = [1, 2, 5, 13] := by
  decide

-- Avoiders of length four by the position of `0`, from the first position to the last.
set_option maxRecDepth 8192 in
example : (List.finRange 4).map (fun k => ((avoiders3412 4).filter fun σ => σ k = 0).card) =
    [5, 5, 2, 1] := by
  decide

-- A client of the theorems can use the original statements without a conversion lemma.
example : Nat.card {σ : Equiv.Perm (Fin 4) // ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412} =
    Nat.fib 7 :=
  card_avoid_321_3412 4 (by decide)

example : Nat.card {σ : Equiv.Perm (Fin 4) //
      ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412 ∧ σ 0 = 0} = 5 ∧
    Nat.card {σ : Equiv.Perm (Fin 4) //
      ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412 ∧ σ 1 = 0} = 5 :=
  card_avoid_321_3412_pos_zero_le 4 (by decide)
