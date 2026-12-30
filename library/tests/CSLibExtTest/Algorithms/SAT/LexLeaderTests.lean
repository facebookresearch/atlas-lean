/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.SAT.LexLeader
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Tests for lex-leader constraints

* For $6$ variables, the constraint of the rotation by one position keeps $33$ of the $64$
  assignments, and the constraints of all $6$ rotations keep $14$.
* For $4$ variables, the constraints of all permutations keep exactly the nondecreasing assignments,
  and the constraints of the $3$ transpositions of adjacent variables keep $5$ assignments.
* For the property that exactly one of $3$ variables is true, whose symmetries are all
  permutations, some model satisfies the constraints of all permutations, and the orbit of the
  model in which only variable $0$ is true contains exactly one such model.

No example assumes a hypothesis.
-/

namespace CSLibExtTest.Algorithms.SAT.LexLeader

open Cslib.Algorithms.SAT.LexLeader

/-- For $6$ variables, the constraint $a \le a \circ \rho$ of the rotation $\rho$ by one position
keeps $33$ of the $64$ assignments. -/
example : (Finset.univ.filter fun a : Fin 6 → Bool =>
    List.ofFn a ≤ List.ofFn (a ∘ finRotate 6)).card = 33 := by
  decide

/-- For $6$ variables, the constraints of the $6$ rotations keep $14$ assignments. -/
example : (Finset.univ.filter fun a : Fin 6 → Bool =>
    ∀ k : Fin 6, List.ofFn a ≤ List.ofFn (a ∘ ⇑(finRotate 6 ^ (k : ℕ)))).card = 14 := by
  decide

/-- For $4$ variables, the constraints of all permutations keep exactly the nondecreasing
assignments. -/
example : (Finset.univ.filter fun a : Fin 4 → Bool =>
    ∀ σ : Equiv.Perm (Fin 4), List.ofFn a ≤ List.ofFn (a ∘ σ)) =
    Finset.univ.filter fun a : Fin 4 → Bool => a 0 ≤ a 1 ∧ a 1 ≤ a 2 ∧ a 2 ≤ a 3 := by
  decide

/-- For $4$ variables, the constraints of the $3$ transpositions of adjacent variables keep $5$
assignments. -/
example : (Finset.univ.filter fun a : Fin 4 → Bool =>
    List.ofFn a ≤ List.ofFn (a ∘ Equiv.swap 0 1) ∧ List.ofFn a ≤ List.ofFn (a ∘ Equiv.swap 1 2) ∧
      List.ofFn a ≤ List.ofFn (a ∘ Equiv.swap 2 3)).card = 5 := by
  decide

-- Exactly one of three variables is true.
private def exactlyOne (a : Fin 3 → Bool) : Prop :=
  (Finset.univ.filter fun q => a q = true).card = 1

-- The property does not change when the variables are permuted.
private theorem exactlyOne_comp (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → Bool) :
    exactlyOne (a ∘ σ) ↔ exactlyOne a := by
  revert a σ
  unfold exactlyOne
  decide

/-- The property that exactly one of the $3$ variables is true has a model that satisfies the
constraints of all permutations. -/
example : ∃ a, exactlyOne a ∧ IsLexLeader Set.univ a :=
  (exists_isLexLeader_iff exactlyOne Set.univ fun σ _ a => exactlyOne_comp σ a).2
    ⟨![true, false, false], by unfold exactlyOne; decide⟩

/-- The orbit of the model in which only variable $0$ is true, under all permutations, contains
exactly one model that satisfies the constraints of all permutations. -/
example : ∃! b, (∃ σ ∈ (⊤ : Subgroup (Equiv.Perm (Fin 3))), b = ![true, false, false] ∘ σ) ∧
    exactlyOne b ∧ IsLexLeader (⊤ : Subgroup (Equiv.Perm (Fin 3))) b :=
  existsUnique_isLexLeader exactlyOne ⊤ (fun σ _ a => exactlyOne_comp σ a) _
    (by unfold exactlyOne; decide)

end CSLibExtTest.Algorithms.SAT.LexLeader
