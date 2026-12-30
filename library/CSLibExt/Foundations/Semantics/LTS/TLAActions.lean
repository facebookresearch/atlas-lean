/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.Fairness
public import Mathlib.ModelTheory.Semantics

/-!
# Actions in the temporal logic of actions

We use first-order terms and formulas to model the expression semantics. An interpretation
of the language supplies constants, data operations and relations. A state expression has
free names in `I ⊕ R`, for flexible and rigid names respectively. An action has two copies
of `I`, one for each state, and still just one copy of `R`.

Bound variables of first-order formulas occupy separate slots indexed by `Fin n`. Each
slot holds one rigid value throughout a step. Relabeling the free names of a state
expression to use the second copy of `I` primes it without changing any rigid value.
-/

@[expose] public section

namespace Cslib.LTS.TLA

open FirstOrder FirstOrder.Language

/-- **TLA state.** All assignments of data values from `D` to the flexible names in `I`.
The instance `_hI` records the infinite supply of names, independently of the assignment.

Source: [L. Lamport, *The Temporal Logic of Actions* (§§2.1–2.4 and 2.6–2.7, equations
(1)–(3), and §5.6, Figure 4)][lamport1993actions] (not read; unverified). -/
abbrev State (I D : Type*) [_hI : Infinite I] := I → D

variable {I R D : Type*} [Infinite I] {L : Language} [L.Structure D]

/-- **TLA action.** With a fixed assignment `r` of rigid parameters, the formula `A`
defines a relation on states. It reads unprimed flexible names from `s` and primed ones
from `t`. Truth is a proposition, separate from the data values in `D`.

Source: [L. Lamport, *The Temporal Logic of Actions* (§§2.1–2.4 and 2.6–2.7, equations
(1)–(3), and §5.6, Figure 4)][lamport1993actions] (not read; unverified). -/
def Action (A : L.Formula ((I ⊕ I) ⊕ R)) (r : R → D) (s t : State I D) : Prop :=
  A.Realize (Sum.elim (Sum.elim s t) r)

section Quantifiers

variable {Q : Type*}

private theorem rigid_assignment (r : R → D) (s t : State I D) (q : Q → D) :
    Sum.elim (Sum.elim (Sum.elim s t) r) q ∘ (Equiv.sumAssoc (I ⊕ I) R Q).symm =
      Sum.elim (Sum.elim s t) (Sum.elim r q) := by
  funext x
  rcases x with x | (x | x) <;> rfl

variable [Finite Q] (A : L.Formula ((I ⊕ I) ⊕ (R ⊕ Q))) (r : R → D) (s t : State I D)

/-- Universal quantification over a finite block of rigid names tests the action for
every assignment to those names, with both states and all other parameters fixed. -/
theorem action_iAlls :
    Action ((A.relabel (Equiv.sumAssoc _ _ _).symm).iAlls Q) r s t ↔
      ∀ q : Q → D, Action A (Sum.elim r q) s t := by
  simp only [Action, Formula.realize_iAlls, Formula.realize_relabel, rigid_assignment]

/-- Existential quantification over a finite block of rigid names tests the action for
some assignment to those names, with both states and all other parameters fixed. -/
theorem action_iExs :
    Action ((A.relabel (Equiv.sumAssoc _ _ _).symm).iExs Q) r s t ↔
      ∃ q : Q → D, Action A (Sum.elim r q) s t := by
  simp only [Action, Formula.realize_iExs, Formula.realize_relabel, rigid_assignment]

end Quantifiers

/-- **Data terms in TLA.** Evaluate a term in the data domain `D` using one rigid
assignment `r`. The two copies of the flexible names read the states `s` and `t` in order.

Source: [L. Lamport, *The Temporal Logic of Actions* (§§2.1–2.4 and 2.6–2.7, equations
(1)–(3), and §5.6, Figure 4)][lamport1993actions] (not read; unverified). -/
def evalTerm (v : L.Term ((I ⊕ I) ⊕ R)) (r : R → D) (s t : State I D) : D :=
  v.realize (Sum.elim (Sum.elim s t) r)

variable (r : R → D) (s t : State I D)

/-- As an action, a state predicate tests the first state with the given rigid assignment. -/
theorem action_unprimed (P : L.Formula (I ⊕ R)) :
    Action (P.relabel (Sum.map Sum.inl id)) r s t ↔ P.Realize (Sum.elim s r) := by
  rw [Action, Formula.realize_relabel, Sum.elim_comp_map, Sum.elim_comp_inl, Function.comp_id]

/-- Priming a state predicate makes it test the second state with the same rigid assignment. -/
theorem action_primed (P : L.Formula (I ⊕ R)) :
    Action (P.relabel (Sum.map Sum.inr id)) r s t ↔ P.Realize (Sum.elim t r) := by
  rw [Action, Formula.realize_relabel, Sum.elim_comp_map, Sum.elim_comp_inr, Function.comp_id]

/-- An unprimed state function returns its value in the first state. -/
theorem evalTerm_unprimed (v : L.Term (I ⊕ R)) :
    evalTerm (v.relabel (Sum.map Sum.inl id)) r s t = v.realize (Sum.elim s r) := by
  rw [evalTerm, Term.realize_relabel, Sum.elim_comp_map, Sum.elim_comp_inl, Function.comp_id]

/-- A primed state function returns its value in the second state. -/
theorem evalTerm_primed (v : L.Term (I ⊕ R)) :
    evalTerm (v.relabel (Sum.map Sum.inr id)) r s t = v.realize (Sum.elim t r) := by
  rw [evalTerm, Term.realize_relabel, Sum.elim_comp_map, Sum.elim_comp_inr, Function.comp_id]

/-- In the transition system whose labels are action formulas interpreted with `r`,
the singleton class of `A` is enabled at `s` exactly when some target satisfies `A` from `s`.
This is `Set.exists_mem_singleton` applied to the labels of outgoing transitions. -/
theorem actionClassEnabled_singleton_iff (A : L.Formula ((I ⊕ I) ⊕ R)) :
    (LTS.mk fun x B y => Action B r x y).ActionClassEnabled {A} s ↔ ∃ u, Action A r s u :=
  Set.exists_mem_singleton (a := A) (P := fun B => ∃ u, Action B r s u)

end Cslib.LTS.TLA
