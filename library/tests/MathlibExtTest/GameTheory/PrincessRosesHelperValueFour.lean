/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PrincessRosesHelperValueFour

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

-- The four triples of case (a) on `U`.
example : Equiv (princessRosesHelper (2, 3, 3)) (nimHeap 4) ∧
    Equiv (princessRosesHelper (5, 6, 7)) (nimHeap 4) ∧
    Equiv (princessRosesHelper (4, 4, 5)) (nimHeap 4) ∧
    Equiv (princessRosesHelper (7, 8, 8)) (nimHeap 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact (princessRosesHelper_equiv_nimHeap_four_iff_of_mem_U _ _ _ (by decide) (by decide)
      (by decide)).2 (by simp [Nat.even_iff])

-- One position from each of the cases (b)–(e) on `U`: `[10, 10, 11]`, `[9, 10, 10]`,
-- `[11, 12, 13]` and `[9, 10, 14]`.
example : Equiv (princessRosesHelper (10, 10, 11)) (nimHeap 4) ∧
    Equiv (princessRosesHelper (9, 10, 10)) (nimHeap 4) ∧
    Equiv (princessRosesHelper (11, 12, 13)) (nimHeap 4) ∧
    Equiv (princessRosesHelper (9, 10, 14)) (nimHeap 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact (princessRosesHelper_equiv_nimHeap_four_iff_of_mem_U _ _ _ (by decide) (by decide)
      (by decide)).2 (by simp [Nat.even_iff])

-- Positions of case (f) on `U` with `y - x` equal to 0, 1, 2 and 4: `[9, 9, 12]`,
-- `[11, 11, 16]`, `[8, 9, 11]`, `[6, 7, 11]`, `[8, 9, 15]`, `[7, 9, 10]`, `[13, 15, 18]` and
-- `[5, 9, 12]`.
example : Equiv (princessRosesHelper (9, 9, 12)) (nimHeap 4) ∧
    Equiv (princessRosesHelper (11, 11, 16)) (nimHeap 4) ∧
    Equiv (princessRosesHelper (8, 9, 11)) (nimHeap 4) ∧
    Equiv (princessRosesHelper (6, 7, 11)) (nimHeap 4) ∧
    Equiv (princessRosesHelper (8, 9, 15)) (nimHeap 4) ∧
    Equiv (princessRosesHelper (7, 9, 10)) (nimHeap 4) ∧
    Equiv (princessRosesHelper (13, 15, 18)) (nimHeap 4) ∧
    Equiv (princessRosesHelper (5, 9, 12)) (nimHeap 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (princessRosesHelper_equiv_nimHeap_four_iff_of_mem_U _ _ _ (by decide) (by decide)
      (by decide)).2 (by simp [Nat.even_iff])

-- Positions of `U` that the exceptions of case (f) exclude, one for each exception in order:
-- `[5, 5, 8]`, `[7, 7, 12]`, `[9, 9, 16]`, `[12, 13, 15]`, `[11, 13, 14]`, `[10, 11, 15]`,
-- `[9, 11, 14]` and `[9, 10, 15]`; and one excluded member of each of the families (b)–(d):
-- `[6, 6, 7]`, `[5, 6, 6]` and `[3, 4, 5]`.
example : ¬ Equiv (princessRosesHelper (5, 5, 8)) (nimHeap 4) ∧
    ¬ Equiv (princessRosesHelper (7, 7, 12)) (nimHeap 4) ∧
    ¬ Equiv (princessRosesHelper (9, 9, 16)) (nimHeap 4) ∧
    ¬ Equiv (princessRosesHelper (12, 13, 15)) (nimHeap 4) ∧
    ¬ Equiv (princessRosesHelper (11, 13, 14)) (nimHeap 4) ∧
    ¬ Equiv (princessRosesHelper (10, 11, 15)) (nimHeap 4) ∧
    ¬ Equiv (princessRosesHelper (9, 11, 14)) (nimHeap 4) ∧
    ¬ Equiv (princessRosesHelper (9, 10, 15)) (nimHeap 4) ∧
    ¬ Equiv (princessRosesHelper (6, 6, 7)) (nimHeap 4) ∧
    ¬ Equiv (princessRosesHelper (5, 6, 6)) (nimHeap 4) ∧
    ¬ Equiv (princessRosesHelper (3, 4, 5)) (nimHeap 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [princessRosesHelper_equiv_nimHeap_four_iff_of_mem_U _ _ _ (by decide) (by decide)
      (by decide)] <;>
    simp

-- On `R` the value-four condition is that `x` is odd and `y + z - x ≡ 0 (mod 4)`, and on `L` and
-- on `D` it is the parity pattern `[O, E, O]`.
example : Equiv (princessRosesHelper (3, 9, 10)) (nimHeap 4) ∧
    ¬ Equiv (princessRosesHelper (3, 8, 9)) (nimHeap 4) ∧
    Equiv (princessRosesHelper (3, 4, 7)) (nimHeap 4) ∧
    ¬ Equiv (princessRosesHelper (3, 4, 8)) (nimHeap 4) ∧
    Equiv (princessRosesHelper (1, 4, 5)) (nimHeap 4) ∧
    ¬ Equiv (princessRosesHelper (1, 4, 6)) (nimHeap 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (princessRosesHelper_equiv_nimHeap_four_iff_of_mem_R 3 9 10 (by decide) (by decide)
      (by decide)).2 (by decide)
  · rw [princessRosesHelper_equiv_nimHeap_four_iff_of_mem_R 3 8 9 (by decide) (by decide)
      (by decide)]
    decide
  · exact (princessRosesHelper_equiv_nimHeap_four_iff_of_mem_L 3 4 7 (by decide) (by decide)
      (by decide)).2 (by decide)
  · rw [princessRosesHelper_equiv_nimHeap_four_iff_of_mem_L 3 4 8 (by decide) (by decide)
      (by decide)]
    decide
  · exact (princessRosesHelper_equiv_nimHeap_four_iff_of_mem_D 1 4 5 (by decide) (by decide)
      (by decide)).2 (by decide)
  · rw [princessRosesHelper_equiv_nimHeap_four_iff_of_mem_D 1 4 6 (by decide) (by decide)
      (by decide)]
    decide
