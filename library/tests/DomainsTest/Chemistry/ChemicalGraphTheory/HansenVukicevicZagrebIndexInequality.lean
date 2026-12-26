/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.ChemicalGraphTheory.HansenVukicevicZagrebIndexInequality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Bridge tests for the Hansen–Vukičević Zagreb index inequality

Verifies the preserved `WantedExt.Chemistry.ChemicalGraphTheory` bridge theorems in
`Domains.Chemistry.ChemicalGraphTheory.HansenVukicevicZagrebIndexInequality`, including an
explicit check that `starK15UnionTriangleGraph.degree 0 = 5`.
-/

@[expose] public section

namespace DomainsTest.Chemistry.ChemicalGraphTheory.HansenVukicevicZagrebIndexInequality

open Domains.Chemistry.ChemicalGraphTheory
open WantedExt.Chemistry.ChemicalGraphTheory

private def starK15 : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun u v : Fin 6 ↦ u.val = 0 ∧ 1 ≤ v.val

private instance instDecidableRelStarK15Adj : DecidableRel starK15.Adj :=
  inferInstanceAs <| DecidableRel
    (SimpleGraph.fromRel fun u v : Fin 6 ↦ u.val = 0 ∧ 1 ≤ v.val).Adj

example : (zagrebFirstIndex (⊤ : SimpleGraph (Fin 6)) : ℝ) / 6 =
    (zagrebSecondIndex (⊤ : SimpleGraph (Fin 6)) : ℝ) /
      (⊤ : SimpleGraph (Fin 6)).edgeFinset.card := by
  refine zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_isRegularOfDegree 6
    (⊤ : SimpleGraph (Fin 6)) 5 (by decide) (by decide +kernel) ?_
  intro v
  fin_cases v <;> decide

example : (zagrebFirstIndex starK15 : ℝ) / 6 =
    (zagrebSecondIndex starK15 : ℝ) / starK15.edgeFinset.card := by
  refine zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_semiregular_bipartite 6 starK15
    5 1 {0} (by decide) (by decide +kernel) ?_ ?_ ?_
  · intro v hv
    rcases hv with rfl
    decide
  · intro v hv
    fin_cases v
    · exact absurd rfl hv
    all_goals decide
  · intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [starK15]

example : starK15UnionTriangleGraph.degree 0 = 5 := by decide

example : (zagrebSecondIndex starK15UnionTriangleGraph : ℝ) /
    starK15UnionTriangleGraph.edgeFinset.card <
    (zagrebFirstIndex starK15UnionTriangleGraph : ℝ) / 9 :=
  zagrebSecondIndex_div_lt_zagrebFirstIndex_div_starK15UnionTriangleGraph.2.2.2.2

#print axioms zagrebFirstIndex_div_le_zagrebSecondIndex_div_of_degree_le_four
#print axioms zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_isRegularOfDegree
#print axioms zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_semiregular_bipartite
#print axioms zagrebSecondIndex_div_lt_zagrebFirstIndex_div_starK15UnionTriangleGraph

end DomainsTest.Chemistry.ChemicalGraphTheory.HansenVukicevicZagrebIndexInequality
