/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.LinearHornSafety

/-! # Tests for linear constrained Horn clauses -/

open Cslib FirstOrder FirstOrder.Language

variable {L : Language} (M : (∅ : L.Theory).ModelType)

-- With no variables and no transitions, the empty tuple can already be bad at time zero.
example : ¬ Disjoint
    ((⟨fun _ _ _ => False⟩ : LTS (Fin 0 → M) Unit).reachableFrom Set.univ) Set.univ := by
  have h := (LTS.safety_as_linearHornClauses M (n := 0) ⟨⊤, .top⟩ ⟨⊥, .falsum⟩ ⟨⊤, .top⟩).1
  simp only [Formula.realize_top, Formula.realize_bot] at h
  intro hs
  obtain ⟨P, ⟨hinit, _⟩, hbad⟩ := h.mp hs
  exact hbad Fin.elim0 ⟨hinit Fin.elim0 trivial, trivial⟩

-- Both next coordinates copy the first current coordinate. Swapping the variable blocks
-- would make every pair reachable from some diagonal state, not just the diagonal pairs.
example :
    (⟨fun x _ y => x 0 = y 0 ∧ x 0 = y 1⟩ : LTS (Fin 2 → M) Unit).reachableFrom
      {x | x 0 = x 1} ⊆ {x | x 0 = x 1} := by
  have h := (LTS.safety_as_linearHornClauses M (n := 2)
    ⟨(Term.var 0).equal (Term.var 1), .of_isAtomic (.equal _ _)⟩
    ⟨(Term.var (.inl 0)).equal (Term.var (.inr 0)) ⊓ (Term.var (.inl 0)).equal (Term.var (.inr 1)),
      .inf (.of_isAtomic (.equal _ _)) (.of_isAtomic (.equal _ _))⟩
    ⟨⊥, .falsum⟩).2
  simp only [Formula.realize_inf, Formula.realize_equal, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr] at h
  apply h.2
  exact ⟨fun _ hx => hx, fun _ _ hxy => hxy.2.1.symm.trans hxy.2.2⟩
