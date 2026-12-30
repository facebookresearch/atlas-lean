/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PrecedenceUnitTaskTardinessHardness
import CSLibExt.Complexity.NPComplete.PrecedenceUnitTaskTardinessPrecedenceUnitTaskTardinessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to unit tasks with precedence constraints -/

namespace CSLibExtTest.Complexity.NPComplete.PrecedenceUnitTaskTardinessHardness

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitTaskTardiness

-- With membership in NP, the reduction gives NP-completeness.
example : NPComplete precedenceUnitTaskTardinessDec :=
  NPComplete.mk precedenceUnitTaskTardiness_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_precedenceUnitTaskTardiness)

-- One polynomial-time map sends a satisfiable formula to a yes-instance, and both an unsatisfiable
-- formula and a bit string that encodes no formula to no-instances.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    precedenceUnitTaskTardinessDec (f (encodeCNF [[(0, true)]])) = true ∧
    precedenceUnitTaskTardinessDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    precedenceUnitTaskTardinessDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_precedenceUnitTaskTardiness
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have hp := hv [(0, true)] (by simp)
    have hn := hv [(0, false)] (by simp)
    simp_all
  · rw [← h]
    exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.PrecedenceUnitTaskTardinessHardness
