/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.NurikabeHardness
import CSLibExt.Complexity.NPComplete.NurikabeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# NURIKABE hardness tests

With NP membership, the reduction from SAT makes NURIKABE NP-complete. A satisfiable formula goes
to a board that can be filled; two contradictory clauses and a string that is no formula do not.
-/

namespace CSLibExtTest.Complexity.NPComplete.NurikabeHardness

open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.Nurikabe

example : Cslib.Complexity.NPComplete nurikabeDec :=
  .mk nurikabe_mem_NP
    (.of_polyManyOneRed CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_nurikabe)

-- The formulas are `x₀ ∧ (¬x₀ ∨ x₁)` and `x₀ ∧ ¬x₀`.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    nurikabeDec (f (encodeCNF [[(0, true)], [(0, false), (1, true)]])) = true ∧
    nurikabeDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    nurikabeDec (f [true]) = false := by
  obtain ⟨f, poly, red⟩ := satDec_polyManyOneRed_nurikabe
  refine ⟨f, poly, ?_, ?_, ?_⟩ <;> rw [← red]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · refine Bool.eq_false_iff.mpr fun sat => ?_
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp sat
    simp at hv
  · exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.NurikabeHardness
