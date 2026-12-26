/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.PermutationWordleComplete
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace MathlibExtTest.Combinatorics.Enumerative.PermutationWordleComplete

open MetaMathlibExt

-- Positive checks at n = 4 comparing `cyclicShiftStrategy` and `cyclicShiftLeftStrategy 4`.

private theorem isInductive_cyclicShift_four :
    IsInductivePermWordleStrategy 4 cyclicShiftStrategy := by
  refine ⟨fun _ _ => rfl, ?_, by decide⟩
  refine ⟨0, by decide, fun y _ => ?_⟩
  refine ⟨y.val, ?_⟩
  fin_cases y <;> decide

private theorem isInductive_cyclicShiftLeft_four :
    IsInductivePermWordleStrategy 4 (cyclicShiftLeftStrategy 4) := by
  refine ⟨fun _ hm => cyclicShiftLeftStrategy_of_ne hm.ne, ?_, ?_⟩
  · rw [cyclicShiftLeftStrategy_self]
    exact isInductive_cyclicShift_four.2.1.inv
  · rw [cyclicShiftLeftStrategy_self]
    change (finRotate 4)⁻¹.supportFinset = Finset.univ
    rw [Equiv.Perm.supportFinset_inv]
    exact isInductive_cyclicShift_four.2.2

private theorem finRotate_four_ne_symm : finRotate 4 ≠ (finRotate 4).symm := by
  intro h
  have h0 : (finRotate 4 0).val = ((finRotate 4).symm 0).val := congrArg (fun σ => (σ 0).val) h
  have h1 : (finRotate 4 0).val = 1 := by decide
  have h2 : ((finRotate 4).symm 0).val = 3 := by decide
  omega

example :
    Nat.card {π : Equiv.Perm (Fin 4) //
      PermWordleSolvedIn (cyclicShiftLeftStrategy 4) π 3 ∧
        PermWordleFirstCorrectAt (cyclicShiftLeftStrategy 4) π 2} < 6 := by
  have h := card_solvedIn_three_firstCorrectAt_two_lt 4 (by omega)
    (cyclicShiftLeftStrategy 4) isInductive_cyclicShiftLeft_four
    (by rw [cyclicShiftLeftStrategy_self]; exact finRotate_four_ne_symm.symm)
  simpa using h

example :
    permWordleCoeff (cyclicShiftLeftStrategy 4) 4 3 <
      permWordleCoeff cyclicShiftStrategy 4 3 :=
  permWordleCoeff_three_lt_cyclicShift 4 (by omega) (cyclicShiftLeftStrategy 4)
    isInductive_cyclicShiftLeft_four
    (by rw [cyclicShiftLeftStrategy_self]; exact finRotate_four_ne_symm.symm)

example :
    Nat.card {π : Equiv.Perm (Fin 4) //
        PermWordleSolvedIn (cyclicShiftLeftStrategy 4) π 3 ∧
          PermWordleFirstCorrectAt (cyclicShiftLeftStrategy 4) π 2} <
      Nat.card {π : Equiv.Perm (Fin 4) //
        PermWordleSolvedIn cyclicShiftStrategy π 3 ∧
          PermWordleFirstCorrectAt cyclicShiftStrategy π 2} := by
  simpa using card_firstCorrectAt_two_cyclicShiftLeft_lt 4 (by omega)
    cyclicShiftStrategy isInductive_cyclicShift_four finRotate_four_ne_symm

example :
    permWordleCoeff (cyclicShiftLeftStrategy 4) 4 3 <
      permWordleCoeff cyclicShiftStrategy 4 3 :=
  permWordleCoeff_three_cyclicShiftLeft_lt 4 (by omega)
    cyclicShiftStrategy isInductive_cyclicShift_four finRotate_four_ne_symm

-- Negative check: `S n ≠ finRotate n` is necessary in `card_solvedIn_three_firstCorrectAt_two_lt`
-- because at `S = cyclicShiftStrategy` equality holds (`6 = 2^4 - 2*4 - 2`).
example :
    ¬ (Nat.card {π : Equiv.Perm (Fin 4) //
      PermWordleSolvedIn cyclicShiftStrategy π 3 ∧
        PermWordleFirstCorrectAt cyclicShiftStrategy π 2} < 2 ^ 4 - 2 * 4 - 2) := by
  rw [card_solvedIn_three_firstCorrectAt_two_cyclicShift 4 (by omega)]
  omega

end MathlibExtTest.Combinatorics.Enumerative.PermutationWordleComplete
