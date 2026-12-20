/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.CyclicSchema
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Boundary cases for the cycle schema

For $n = 3$ the cycle schema and its witness are the triangle schema and the triangle rows
of the private `triangle` and `rows` in `CSLibExtTest/Databases/AcyclicSchemaTests.lean`.
The general theorem covers every larger cycle. For $n = 2$ the witness is not pairwise
consistent and the two equal schemes have a full reducer, so the hypothesis $3 \le n$ is needed.
-/

namespace Cslib.Databases.AcyclicSchema.Tests

example : cycleSchema 3 = ![{0, 1}, {1, 2}, {0, 2}] := by decide

example : cycleRelations 3 0 = {![some 0, some 0, none], ![some 1, some 1, none]} := by decide

example : cycleRelations 3 1 = {![none, some 0, some 0], ![none, some 1, some 1]} := by decide

example : cycleRelations 3 2 = {![some 0, none, some 1], ![some 1, none, some 0]} := by decide

-- An independent check of pairwise consistency for the triangle, by evaluation.
example : PairwiseConsistent (cycleSchema 3) (cycleRelations 3) := by
  unfold PairwiseConsistent
  decide

example : ¬ HasFullReducer (cycleSchema 3) := not_hasFullReducer_cycleSchema le_rfl

example : ¬ HasFullReducer (cycleSchema 5) := not_hasFullReducer_cycleSchema (by decide)

-- On four attributes the schemes `{0, 1}` and `{2, 3}` share no attribute.
example : Disjoint (cycleSchema 4 0) (cycleSchema 4 2) := by decide

example : ∃ I, Expr.Conforms (cycleSchema 4) I ∧ PairwiseConsistent (cycleSchema 4) I ∧
    ¬ GloballyConsistent (cycleSchema 4) I :=
  exists_pairwiseConsistent_not_globallyConsistent_cycle (by decide)

-- For `n = 2` both schemes are `{0, 1}`, and the witness fails pairwise consistency.
example : cycleSchema 2 0 = cycleSchema 2 1 := by decide

example : ¬ PairwiseConsistent (cycleSchema 2) (cycleRelations 2) := by
  unfold PairwiseConsistent
  decide

example : fullJoin (cycleSchema 2) (cycleRelations 2) = ∅ := fullJoin_cycle le_rfl

private theorem project_of_isOver {A : Type*} [Fintype A] [DecidableEq A] {S : Finset A}
    {r : Finset (Tuple A ℕ)} (hr : IsOver S r) : project S r = r := by
  ext t
  constructor
  · intro ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    rwa [(hr u hu).restrict_self]
  · intro ht
    exact Finset.mem_image.mpr ⟨t, ht, (hr t ht).restrict_self⟩

-- Semijoining each relation with the other replaces both by their intersection, which is a
-- full reducer for `n = 2`.
example : HasFullReducer (cycleSchema 2) := by
  have hS : ∀ i, cycleSchema 2 i = Finset.univ := by decide
  refine ⟨[(0, 1), (1, 0)], fun I hI => ?_⟩
  have h0 : IsOver Finset.univ (I 0) := hS 0 ▸ hI 0
  have h1 : IsOver Finset.univ (I 1) := hS 1 ▸ hI 1
  have h01 : IsOver Finset.univ (I 0 ∩ I 1) := fun t ht => h0 t (Finset.mem_inter.mp ht).1
  have hrun : runSemijoins (cycleSchema 2) [(0, 1), (1, 0)] I = fun _ => I 0 ∩ I 1 := by
    funext i
    simp only [runSemijoins, List.foldl, semijoinStep, hS]
    rw [join_eq_inter h0 h1, project_of_isOver h01]
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Function.update_self]
      rw [Function.update_of_ne (by decide), join_eq_inter h1 h01, project_of_isOver
        (fun t ht => h1 t (Finset.mem_inter.mp ht).1)]
      ext t
      simp only [Finset.mem_inter]
      tauto
  rw [hrun]
  intro i
  ext t
  constructor
  · rintro ⟨u, ⟨hu, hr⟩, rfl⟩
    exact hr i
  · intro ht
    have ho : t.IsOver Finset.univ := h01 t ht
    refine ⟨t, ⟨?_, fun j => ?_⟩, ?_⟩
    · have hU : Finset.univ.biUnion (cycleSchema 2) = Finset.univ := by decide
      rw [hU]
      exact ho
    · simpa [hS, ho.restrict_self] using ht
    · simpa [hS] using ho.restrict_self

end Cslib.Databases.AcyclicSchema.Tests
