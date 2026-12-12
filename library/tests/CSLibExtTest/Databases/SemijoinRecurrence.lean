/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.AcyclicSchema.SemijoinRecurrence
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! A two-node join tree with an empty separator, duplicate atom scopes, repeated variables
and a constant. The child has no variables, but its relation can still eliminate all root rows. -/

namespace Cslib.Databases.AcyclicSchema.SemijoinTests

open ConjunctiveQueries (DB)
open ConjunctiveQueries.WithConstants

private def q : Query := ⟨[], [(0, [.var 0, .var 0, .const 7]), (1, [.var 0]), (2, [.const 9])]⟩
private def sch : Fin 2 → Finset Unit := ![{()}, ∅]
private def label (_ : Unit) : ℕ := 0
private def kids : Fin 2 → List (Fin 2) := ![[1], []]
private noncomputable def loc (D : DB) (s : Fin 2) :=
  joinTreeAnswers D (joinTreeQuery q sch label s {s}) (sch s) label
private noncomputable def result (D : DB) := runSemijoins sch [(0, 1)] (loc D) 0

private theorem truth (D : DB) : [] ∈ answers D q ↔ (result D).Nonempty := by
  let T := SimpleGraph.pathGraph 2
  have atoms : ∀ a ∈ q.body, ∃ s, (a.2.flatMap Term.vars).toFinset = (sch s).image label := by
    decide
  have nodes : ∀ s, ∃ a ∈ q.body, (a.2.flatMap Term.vars).toFinset = (sch s).image label := by
    decide
  have running : ∀ i j (p : T.Walk i j), p.IsPath →
      ∀ k ∈ p.support, sch i ∩ sch j ⊆ sch k := by
    intro i j p hp k hk
    by_cases same : i = j
    · subst j; obtain rfl := (SimpleGraph.Walk.isPath_iff_nil.mp hp).eq_nil
      have same : k = i := List.mem_singleton.mp hk; subst k; exact Finset.inter_subset_left
    · fin_cases i <;> fin_cases j <;> simp_all [sch]
  have reduction := semijoin_recurrence_along_join_tree q D sch label
    (fun _ _ _ => Subsingleton.elim _ _)
    (by decide : Function.Injective sch) rfl atoms nodes T
    (SimpleGraph.isTree_pathGraph_add_one 1) running
    0 (fun _ => 0) rfl (fun _ => ⟨1, rfl⟩) (by decide) kids (by decide) (by decide)
    [1, 0] (by decide) (by decide) (by decide)
  exact reduction.2.2.2.2

private def db (child accepted : Bool) : DB
  | 0 => if accepted then {[2, 2, 7]} else {[1, 2, 7], [2, 2, 8], [3, 3, 7]}
  | 1 => {[2]}
  | 2 => if child then {[9]} else ∅
  | _ => ∅

-- No variables are shared with the child; a true nullary-scope test is still essential.
example : (result (db true true)).Nonempty := by
  apply (truth _).mp
  refine ⟨fun _ => 2, ?_, rfl⟩
  intro a ha; simp [q] at ha
  rcases ha with rfl | rfl | rfl <;> decide

example : ¬ (result (db false true)).Nonempty := by
  intro h; obtain ⟨σ, sat, _⟩ := (truth _).mpr h
  have bad := sat (2, [.const 9]) (by decide)
  exact (by decide : [9] ∉ (∅ : Finset (List ℕ))) bad

-- None of the three ternary rows works: one breaks the equality of the two variable
-- occurrences, one has the wrong constant, and one disagrees with the unary root atom.
example : ¬ (result (db true false)).Nonempty := by
  intro h; obtain ⟨σ, sat, _⟩ := (truth _).mpr h
  have unary := sat (1, [.var 0]) (by decide)
  have tern := sat (0, [.var 0, .var 0, .const 7]) (by decide)
  change [σ 0] ∈ ({[2]} : Finset (List ℕ)) at unary
  have eq : σ 0 = 2 := (List.cons.inj (Finset.mem_singleton.mp unary)).1
  change [σ 0, σ 0, 7] ∈ ({[1, 2, 7], [2, 2, 8], [3, 3, 7]} : Finset (List ℕ)) at tern
  rw [eq] at tern
  exact (by decide : [2, 2, 7] ∉ ({[1, 2, 7], [2, 2, 8], [3, 3, 7]} : Finset (List ℕ))) tern

-- A child can initially match the root and then lose its matching row when it is
-- reduced by its own child. Running the same two commands in reverse order is wrong.
private def chain : Fin 3 → Finset (Fin 2) := ![{0}, {0, 1}, {1}]
private def extents : Fin 3 → Finset (Tuple (Fin 2) ℕ) :=
  ![{![some 0, none]}, {![some 0, some 0], ![some 1, some 1]}, {![none, some 1]}]

example : runSemijoins chain [(1, 2), (0, 1)] extents 0 = ∅ ∧
    runSemijoins chain [(0, 1), (1, 2)] extents 0 = extents 0 ∧
    runSemijoins chain [(1, 2), (0, 1)] extents 1 = {![some 1, some 1]} := by decide

-- Two leaf rows each have a matching parent row, but not the *same* one. Intersecting
-- the two semijoin filters gives an empty root in either child order.
private def fork : Fin 3 → Finset (Fin 3) := ![{0}, {0, 1}, {0, 2}]
private def forkRows : Fin 3 → Finset (Tuple (Fin 3) ℕ) :=
  ![{![some 0, none, none], ![some 1, none, none]},
    {![some 0, some 4, none]}, {![some 1, none, some 4]}]

example : (runSemijoins fork [(0, 1)] forkRows 0).Nonempty ∧
    (runSemijoins fork [(0, 2)] forkRows 0).Nonempty ∧
    runSemijoins fork [(0, 1), (0, 2)] forkRows 0 = ∅ ∧
    runSemijoins fork [(0, 2), (0, 1)] forkRows 0 = ∅ := by decide

-- The child schema has no atom in this query. That cannot affect the named answers
-- of the selected root node, or the Boolean root test, because every body atom is at the root.
private def onlyAtRoot : Query := ⟨[], [(0, [.var 0])]⟩
example (D : DB) : [] ∈ answers D onlyAtRoot ↔ (joinTreeAnswers D
    (joinTreeQuery onlyAtRoot sch label 0 {k | ∃ n : ℕ, (fun _ : Fin 2 => 0)^[n] k = 0})
    (sch 0) label).Nonempty := by
  apply nil_mem_answers_iff_root_nonempty (r := (0 : Fin 2)) rfl
  · decide
  · decide
  · intro s; exact ⟨1, rfl⟩

end Cslib.Databases.AcyclicSchema.SemijoinTests
