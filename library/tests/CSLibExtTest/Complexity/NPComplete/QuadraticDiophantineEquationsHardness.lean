/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.QuadraticDiophantineEquationsHardness
import CSLibExt.Complexity.NPComplete.QuadraticDiophantineEquationsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to QUADRATIC DIOPHANTINE EQUATIONS

Combine hardness with membership and check the same reduction on the empty formula, a formula
with an empty clause, and malformed SAT inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.QuadraticDiophantineEquationsHardness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.QuadraticDiophantineEquations

example : Cslib.Complexity.NPComplete quadraticDiophantineEquationsDec :=
  ⟨quadraticDiophantineEquations_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_quadraticDiophantineEquations⟩

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    quadraticDiophantineEquationsDec (f (encodeCNF [])) = true ∧
    quadraticDiophantineEquationsDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none → quadraticDiophantineEquationsDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_quadraticDiophantineEquations
  refine ⟨f, hf, ?_, ?_, fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)

end CSLibExtTest.Complexity.NPComplete.QuadraticDiophantineEquationsHardness
