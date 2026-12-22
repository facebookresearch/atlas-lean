/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.GraphColoringFourKOneNetFreeSatDecPolyManyOneRedGraphColoringFourKOneNetFree
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to coloring (4K₁, net)-free graphs

The reduction sends a satisfiable formula to a yes-instance and an unsatisfiable formula to a
no-instance, and it transfers NP-hardness from SAT.
-/

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.GraphColoringFourKOneNetFree

/-- A satisfiable formula: `(x₅ ∨ ¬x₇) ∧ x₇`. -/
private def yesFormula : CNF := [[(5, true), (7, false)], [(7, true)]]

/-- An unsatisfiable formula: `x₅ ∧ ¬x₅`. -/
private def noFormula : CNF := [[(5, true)], [(5, false)]]

private theorem yes_sat : CNFSat yesFormula :=
  ⟨fun _ => true, by simp [yesFormula]⟩

private theorem no_unsat : ¬CNFSat noFormula := by
  simp [noFormula, CNFSat]

/-- The reduction maps the satisfiable formula to a colorable `(4K₁, net)`-free instance and the
unsatisfiable one to a no-instance. -/
example : ∃ r : List Bool → List Bool, Cslib.Complexity.IsPolyTime r ∧
    graphColoringFourKOneNetFreeDec (r (encodeCNF yesFormula)) = true ∧
    graphColoringFourKOneNetFreeDec (r (encodeCNF noFormula)) = false := by
  obtain ⟨r, ht, hr⟩ := satDec_polyManyOneRed_graphColoringFourKOneNetFree
  refine ⟨r, ht, ?_, ?_⟩
  · rw [← hr]
    exact (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).2 yes_sat
  · rw [← hr, Bool.eq_false_iff]
    exact fun h => no_unsat ((Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).1 h)

/-- Corollary: GRAPH K-COLORABILITY ON (4K₁, NET)-FREE GRAPHS is NP-hard. -/
example : Cslib.Complexity.NPHard graphColoringFourKOneNetFreeDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_graphColoringFourKOneNetFree
