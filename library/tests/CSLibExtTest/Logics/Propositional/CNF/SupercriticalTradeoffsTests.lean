/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.CNF.SupercriticalTradeoffs

/-! # Tests for the decision-tree refutation -/

namespace MathlibExt.Logic.SupercriticalTradeoffsWanted

open Cslib.Logic.LegacyPL

-- A refutation that is not a single leaf has depth at least one.
private theorem one_le_treeDepth_of_not_mem {F : CNF} {C : CNFClause} (t : F.ResolutionTree C)
    (hC : C ∉ F) : 1 ≤ treeDepth t := by
  cases t with
  | ax h => exact absurd h hC
  | resolve => simp [treeDepth]
  | weaken => simp [treeDepth]

-- Every tree-like derivation has at least one node.
private theorem one_le_proofSize {F : CNF} {C : CNFClause} (t : F.ResolutionTree C) :
    1 ≤ t.proofSize := by
  cases t <;> simp [CNF.ResolutionTree.proofSize]

-- The formula with the clauses `{x₀}` and `{¬x₀}`.
private def contradictoryUnits : CNF := [[(0, true)], [(0, false)]]

private theorem contradictoryUnits_unsat : ¬ CNFSat contradictoryUnits := by
  rintro ⟨v, hv⟩
  obtain ⟨x, b, hb, hvb⟩ := hv [(0, true)] (by simp [contradictoryUnits])
  obtain ⟨y, c, hc, hvc⟩ := hv [(0, false)] (by simp [contradictoryUnits])
  simp only [List.mem_singleton, Prod.mk.injEq] at hb hc
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨rfl, rfl⟩ := hc
  rw [hvb] at hvc
  exact Bool.noConfusion hvc

private theorem contradictoryUnits_card : contradictoryUnits.vars.card = 1 := by decide

-- The refutation of `{x₀}, {¬x₀}` has depth exactly one: one variable bounds it, and the empty
-- clause is not a clause of the formula.
example : treeDepth (decisionTreeRefutation contradictoryUnits contradictoryUnits_unsat).1 = 1 :=
  le_antisymm
    ((decisionTreeRefutation contradictoryUnits contradictoryUnits_unsat).2.1.trans
      contradictoryUnits_card.le)
    (one_le_treeDepth_of_not_mem _ (by decide))

-- Its size is at most three.
example : (decisionTreeRefutation contradictoryUnits contradictoryUnits_unsat).1.proofSize ≤ 3 :=
  (decisionTreeRefutation contradictoryUnits contradictoryUnits_unsat).2.2.trans
    (by rw [contradictoryUnits_card])

-- A formula with the empty clause and no variable is refuted by a single leaf.
private theorem emptyClause_unsat : ¬ CNFSat [[]] := by
  rintro ⟨v, hv⟩
  obtain ⟨x, b, hb, -⟩ := hv [] (by simp)
  simp at hb

private theorem emptyClause_card : (CNF.vars [[]]).card = 0 := by decide

example : treeDepth (decisionTreeRefutation [[]] emptyClause_unsat).1 = 0 :=
  Nat.le_zero.mp ((decisionTreeRefutation [[]] emptyClause_unsat).2.1.trans emptyClause_card.le)

example : (decisionTreeRefutation [[]] emptyClause_unsat).1.proofSize = 1 :=
  le_antisymm
    ((decisionTreeRefutation [[]] emptyClause_unsat).2.2.trans
      (by rw [emptyClause_card]))
    (one_le_proofSize _)

-- All four clauses on the variables `x₀` and `x₁`.
private def allTwoClauses : CNF :=
  [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (1, true)],
    [(0, false), (1, false)]]

private theorem allTwoClauses_unsat : ¬ CNFSat allTwoClauses := by
  rintro ⟨v, hv⟩
  have key : ∀ b₀ b₁ : Bool, [(0, b₀), (1, b₁)] ∈ allTwoClauses → v 0 = b₀ ∨ v 1 = b₁ := by
    intro b₀ b₁ hC
    obtain ⟨x, b, hxb, hvx⟩ := hv _ hC
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hxb
    rcases hxb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hvx
    · exact Or.inr hvx
  have h₁ := key true true (by decide)
  have h₂ := key true false (by decide)
  have h₃ := key false true (by decide)
  have h₄ := key false false (by decide)
  cases h0 : v 0 <;> cases h1 : v 1 <;> simp_all

private theorem allTwoClauses_card : allTwoClauses.vars.card = 2 := by decide

-- Its refutation has depth at most two and at most seven nodes.
example : treeDepth (decisionTreeRefutation allTwoClauses allTwoClauses_unsat).1 ≤ 2 ∧
    (decisionTreeRefutation allTwoClauses allTwoClauses_unsat).1.proofSize ≤ 7 :=
  ⟨(decisionTreeRefutation allTwoClauses allTwoClauses_unsat).2.1.trans allTwoClauses_card.le,
    (decisionTreeRefutation allTwoClauses allTwoClauses_unsat).2.2.trans
      (by rw [allTwoClauses_card])⟩

-- The depth of an explicit refutation of `{x₀}, {¬x₀}`.
example : treeDepth (F := contradictoryUnits)
    (CNF.ResolutionTree.resolve 0 (.ax (C := [(0, true)]) (by decide))
      (.ax (C := [(0, false)]) (by decide)) (by decide) (by decide)) = 1 := rfl

end MathlibExt.Logic.SupercriticalTradeoffsWanted
