/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.AcyclicDatabaseSchemas
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the characterizations of acyclic database schemas

The chain of schemes $\{0,1\}, \{1,2\}, \{2,3\}$ is acyclic: every nonempty subfamily has an
ear, so every GYO run empties it. The characterization then yields a join tree, a full reducer,
and global consistency of every pairwise consistent instance; for a concrete instance whose
relations link through the shared attributes, a local row extends to a row of the full join.

The triangle $\{0,1\}, \{1,2\}, \{0,2\}$ is cyclic: the whole family has no ear. The
characterization then rules out a join tree and a full reducer, and yields an instance that is
pairwise but not globally consistent.
-/

namespace CSLibExtTest.ComputerScience.AcyclicDatabaseSchemas

open Cslib.Databases Cslib.Databases.AcyclicSchema

/-! ### An acyclic chain of three schemes -/

private def chain : Fin 3 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {2, 3}]

private theorem chain_distinct : Function.Injective chain := by decide

private theorem chain_nonempty : ∀ i, (chain i).Nonempty := by decide

private theorem chain_ear : ∀ F : Finset (Fin 3), F ≠ ∅ → ∃ i, IsEar chain F i := by
  unfold IsEar
  decide

private theorem chain_gyo : GYOEmpties chain := by
  intro F _ stop
  by_contra hF
  obtain ⟨i, hi⟩ := chain_ear F hF
  exact stop i hi

private theorem chain_tfae : List.TFAE
    [∀ I, Expr.Conforms chain I → PairwiseConsistent chain I → GloballyConsistent chain I,
      HasFullReducer chain, HasJoinTree chain, GYOEmpties chain] :=
  acyclicSchema_characterizations chain chain_distinct chain_nonempty

example : HasJoinTree chain := (chain_tfae.out 3 4).2 chain_gyo

example : HasFullReducer chain := (chain_tfae.out 2 4).2 chain_gyo

/-- Rows linked through attribute `1` between the first two relations and through attribute `2`
between the last two. -/
private def chainRows : Fin 3 → Finset (Tuple (Fin 4) ℕ) :=
  ![{![some 0, some 0, none, none], ![some 1, some 1, none, none]},
    {![none, some 0, some 5, none], ![none, some 1, some 6, none]},
    {![none, none, some 5, some 9], ![none, none, some 6, some 9]}]

private theorem chainRows_conforms : Expr.Conforms chain chainRows := by
  unfold Expr.Conforms IsOver Tuple.IsOver
  decide

private theorem chainRows_pairwise : PairwiseConsistent chain chainRows := by
  unfold PairwiseConsistent
  decide

private theorem chainRows_global : GloballyConsistent chain chainRows := by
  have h := (chain_tfae.out 1 4).2 chain_gyo
  exact h chainRows chainRows_conforms chainRows_pairwise

/-- The local row `(0, 0)` of the first relation extends to a row of the full join. -/
example : ∃ g ∈ fullJoin chain chainRows,
    g.restrict (chain 0) = ![some 0, some 0, none, none] := by
  have h : ![some 0, some 0, none, none] ∈ (chainRows 0 : Set (Tuple (Fin 4) ℕ)) := by
    change _ ∈ chainRows 0
    decide
  rw [← chainRows_global 0] at h
  obtain ⟨g, hg, hgr⟩ := h
  exact ⟨g, hg, hgr⟩

/-! ### The cyclic triangle -/

private def triangle : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]

private theorem triangle_distinct : Function.Injective triangle := by decide

private theorem triangle_nonempty : ∀ i, (triangle i).Nonempty := by decide

private theorem triangle_not_gyo : ¬ GYOEmpties triangle := by
  intro h
  have stop : ∀ i, ¬ IsEar triangle Finset.univ i := by
    unfold IsEar
    decide
  exact (by decide : (Finset.univ : Finset (Fin 3)) ≠ ∅) (h _ .refl stop)

private theorem triangle_tfae : List.TFAE
    [∀ I, Expr.Conforms triangle I → PairwiseConsistent triangle I →
        GloballyConsistent triangle I,
      HasFullReducer triangle, HasJoinTree triangle, GYOEmpties triangle] :=
  acyclicSchema_characterizations triangle triangle_distinct triangle_nonempty

example : ¬ HasJoinTree triangle := fun h => triangle_not_gyo ((triangle_tfae.out 3 4).1 h)

example : ¬ HasFullReducer triangle := fun h => triangle_not_gyo ((triangle_tfae.out 2 4).1 h)

example : ∃ I, Expr.Conforms triangle I ∧ PairwiseConsistent triangle I ∧
    ¬ GloballyConsistent triangle I := by
  by_contra h
  push Not at h
  exact triangle_not_gyo ((triangle_tfae.out 1 4).1 fun I hI hp => h I hI hp)

end CSLibExtTest.ComputerScience.AcyclicDatabaseSchemas
