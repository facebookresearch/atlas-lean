/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.ZagrebIndexInequality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the Hansen–Vukičević Zagreb index inequality

Focused checks for `MathlibExt.Combinatorics.SimpleGraph.ZagrebIndexInequality`:
a disconnected chemical graph with isolated vertices, `K_{1,4}`, and `K_3`; regular graphs
beyond degree `4` (`K_6` and a `Bool`-indexed `K_2`); semiregular bipartite graphs beyond
degree `4` (`K_{1,5}` and `K_{2,5}`); and the counterexample `K_{1,5} ∪ K_3` including
`degree 0 = 5`.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.SimpleGraph.ZagrebIndexInequality

open _root_.SimpleGraph

/-- Disconnected chemical graph on `Fin 9`: `K_{1,4}` on `{0..4}`, `K_3` on `{5..7}`, and
an isolated vertex `8`. -/
private def chemUnionGraph : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun u v : Fin 9 ↦
    (u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 4) ∨
      (5 ≤ u.val ∧ u.val ≤ 7 ∧ 5 ≤ v.val ∧ v.val ≤ 7)

private instance instDecidableRelChemUnionGraphAdj : DecidableRel chemUnionGraph.Adj :=
  inferInstanceAs <| DecidableRel (SimpleGraph.fromRel fun u v : Fin 9 ↦
    (u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 4) ∨
      (5 ≤ u.val ∧ u.val ≤ 7 ∧ 5 ≤ v.val ∧ v.val ≤ 7)).Adj

/-- Star `K_{1,5}` on `Fin 6`, semiregular bipartite with degrees `5` and `1`. -/
private def starK15 : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun u v : Fin 6 ↦ u.val = 0 ∧ 1 ≤ v.val

private instance instDecidableRelStarK15Adj : DecidableRel starK15.Adj :=
  inferInstanceAs <| DecidableRel
    (SimpleGraph.fromRel fun u v : Fin 6 ↦ u.val = 0 ∧ 1 ≤ v.val).Adj

/-- Complete bipartite graph `K_{2,5}` on `Fin 7`, semiregular bipartite with degrees `5` and `2`
(both outside the `≤ 4` chemical regime on `{0, 1}`). -/
private def bipK25 : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun u v : Fin 7 ↦ u.val < 2 ∧ 2 ≤ v.val

private instance instDecidableRelBipK25Adj : DecidableRel bipK25.Adj :=
  inferInstanceAs <| DecidableRel
    (SimpleGraph.fromRel fun u v : Fin 7 ↦ u.val < 2 ∧ 2 ≤ v.val).Adj

example : (chemUnionGraph.zagrebFirstIndex : ℝ) / Fintype.card (Fin 9) ≤
    (chemUnionGraph.zagrebSecondIndex : ℝ) / chemUnionGraph.edgeFinset.card := by
  refine zagrebFirstIndex_div_le_zagrebSecondIndex_div_of_degree_le_four chemUnionGraph
    (by decide) (by decide +kernel) ?_
  intro v
  fin_cases v <;> decide

example : ((⊤ : SimpleGraph (Fin 6)).zagrebFirstIndex : ℝ) / Fintype.card (Fin 6) =
    ((⊤ : SimpleGraph (Fin 6)).zagrebSecondIndex : ℝ) /
      (⊤ : SimpleGraph (Fin 6)).edgeFinset.card := by
  refine zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_isRegularOfDegree
    (⊤ : SimpleGraph (Fin 6)) 5 (by decide) (by decide +kernel) ?_
  intro v
  fin_cases v <;> decide

example : ((⊤ : SimpleGraph Bool).zagrebFirstIndex : ℝ) / Fintype.card Bool =
    ((⊤ : SimpleGraph Bool).zagrebSecondIndex : ℝ) /
      (⊤ : SimpleGraph Bool).edgeFinset.card := by
  refine zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_isRegularOfDegree
    (⊤ : SimpleGraph Bool) 1 (by decide) (by decide +kernel) ?_
  intro v
  cases v <;> decide

example : (starK15.zagrebFirstIndex : ℝ) / Fintype.card (Fin 6) =
    (starK15.zagrebSecondIndex : ℝ) / starK15.edgeFinset.card := by
  refine zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_semiregular_bipartite starK15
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

example : (bipK25.zagrebFirstIndex : ℝ) / Fintype.card (Fin 7) =
    (bipK25.zagrebSecondIndex : ℝ) / bipK25.edgeFinset.card := by
  refine zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_semiregular_bipartite bipK25
    5 2 {v : Fin 7 | v.val < 2} (by decide) (by decide +kernel) ?_ ?_ ?_
  · intro v hv
    fin_cases v <;> simp only [Set.mem_ofPred_eq] at hv <;> first | omega | decide
  · intro v hv
    fin_cases v <;> simp only [Set.mem_ofPred_eq] at hv <;> first | omega | decide
  · intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [bipK25]

example : starK15UnionTriangleGraph.degree 0 = 5 := by decide

example : (starK15UnionTriangleGraph.zagrebSecondIndex : ℝ) /
    starK15UnionTriangleGraph.edgeFinset.card <
    (starK15UnionTriangleGraph.zagrebFirstIndex : ℝ) / 9 :=
  zagrebSecondIndex_div_lt_zagrebFirstIndex_div_starK15UnionTriangleGraph.2.2.2.2

#print axioms SimpleGraph.zagrebFirstIndex_div_le_zagrebSecondIndex_div_of_degree_le_four
#print axioms SimpleGraph.zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_isRegularOfDegree
#print axioms SimpleGraph.zagrebFirstIndex_div_eq_zagrebSecondIndex_div_of_semiregular_bipartite
#print axioms SimpleGraph.zagrebSecondIndex_div_lt_zagrebFirstIndex_div_starK15UnionTriangleGraph

end MathlibExtTest.Combinatorics.SimpleGraph.ZagrebIndexInequality
