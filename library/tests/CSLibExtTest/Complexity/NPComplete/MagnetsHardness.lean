/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MagnetsHardness
import CSLibExt.Complexity.NPComplete.MagnetsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # SAT reduces to MAGNETS: preserved answers, NP-completeness and a small board -/

namespace CSLibExtTest.Complexity.NPComplete.MagnetsHardness

open Cslib.Complexity Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.Magnets

-- One map sends two satisfiable formulas to yes-instances, and a contradiction, a formula with an
-- empty clause and a bit string that encodes no formula to no-instances.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    magnetsDec (f (encodeCNF [])) = true ∧
    magnetsDec (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
    magnetsDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    magnetsDec (f (encodeCNF [[]])) = false ∧ magnetsDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_magnets
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => false, by simp⟩
  · exact (satDec_encodeCNF _).mpr ⟨fun i => i == 1, by simp⟩
  · rw [← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · rw [← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · exact satDec_of_decodeCNF_eq_none rfl

example : NPComplete magnetsDec :=
  NPComplete.mk magnets_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_magnets)

-- The board of the matrix with the single row `1 1 1 0`.
example : board 1 4 (fun _ j => j != 3) = (12, 2,
    [((0, 0), (1, 0)), ((0, 1), (0, 2)), ((1, 1), (1, 2)),
      ((0, 3), (1, 3)), ((0, 4), (0, 5)), ((1, 4), (1, 5)),
      ((0, 6), (1, 6)), ((0, 7), (0, 8)), ((1, 7), (1, 8)),
      ((0, 9), (0, 10)), ((1, 9), (1, 10)), ((0, 11), (1, 11))],
    [(2, 3), (3, 2)],
    [(1, 1), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0),
      (1, 1), (1, 1), (0, 0)]) :=
  rfl

end CSLibExtTest.Complexity.NPComplete.MagnetsHardness
