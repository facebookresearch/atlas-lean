/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.TermGeneratedGroundInstances
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for term-generated models of ground instances

A constant and a unary negation symbol generate `Bool`. For the two-variable clause
$x \ne 0 \lor x = y$, the substitutions $(0,1)$ and $(1,0)$ have different truth values.
With only the constant for `false`, all ground instances of $x = 0$ hold but its universal
closure fails at `true`.
-/

open FirstOrder FirstOrder.Language
open Cslib.Logic.FOL (model_groundInstances_iff)

namespace CSLibExtTest.Logics.FirstOrder.TermGeneratedGroundInstances

private def groundInstances {L : Language} (N : Set (Σ n : ℕ, L.Formula (Fin n))) : L.Theory :=
  {ψ | ∃ c ∈ N, ∃ σ : Fin c.1 → L.Term Empty, c.2.subst σ = ψ}

private def universalClosures {L : Language} (N : Set (Σ n : ℕ, L.Formula (Fin n))) : L.Theory :=
  (fun c : Σ n : ℕ, L.Formula (Fin n) ↦ (BoundedFormula.relabel Sum.inr c.2).alls) '' N

private def flipLanguage : Language where
  Functions
    | 0 | 1 => Unit
    | _ + 2 => Empty
  Relations _ := Empty

local instance : flipLanguage.Structure Bool where
  funMap {n} f v :=
    match n, f, v with
    | 0, _, _ => false
    | 1, _, v => !v 0
    | _ + 2, f, _ => f.elim
  RelMap r _ := r.elim

private def zeroTerm {α : Type} : flipLanguage.Term α := .func (l := 0) () Fin.elim0

private def oneTerm {α : Type} : flipLanguage.Term α := .func (l := 1) () ![zeroTerm]

private theorem flipLanguage_generated :
    Function.Surjective (fun t : flipLanguage.Term Empty ↦ t.realize (Empty.elim : Empty → Bool)) := by
  intro b
  cases b
  · exact ⟨zeroTerm, rfl⟩
  · exact ⟨oneTerm, rfl⟩

private def mixedClause : flipLanguage.Formula (Fin 2) :=
  ((Term.var 0).equal zeroTerm).not ⊔ (Term.var 0).equal (Term.var 1)

-- At (0,1) both literals are false; at (1,0) the first literal is true.
example : ¬(Bool ⊨ (mixedClause.subst ![zeroTerm, oneTerm] : flipLanguage.Sentence)) := by
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst,
    Formula.boundedFormula_realize_eq_realize, mixedClause,
    Formula.realize_sup, Formula.realize_not, Formula.realize_equal, Formula.realize_equal]
  change ¬(false ≠ false ∨ false = true)
  decide

example : Bool ⊨ (mixedClause.subst ![oneTerm, zeroTerm] : flipLanguage.Sentence) := by
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst,
    Formula.boundedFormula_realize_eq_realize, mixedClause,
    Formula.realize_sup, Formula.realize_not, Formula.realize_equal, Formula.realize_equal]
  change true ≠ false ∨ true = false
  decide

private def coveringClause : flipLanguage.Formula (Fin 1) :=
  (Term.var 0).equal zeroTerm ⊔ (Term.var 0).equal oneTerm

private def coveringClauses : Set (Σ n : ℕ, flipLanguage.Formula (Fin n)) := {⟨1, coveringClause⟩}

private theorem models_covering_closures : Bool ⊨ universalClosures coveringClauses := by
  rw [Theory.model_iff]
  rintro _ ⟨c, hc, rfl⟩
  obtain rfl : c = ⟨1, coveringClause⟩ := Set.mem_singleton_iff.mp hc
  rw [Sentence.Realize, BoundedFormula.realize_alls]
  intro v
  apply (Formula.realize_relabel_sumInr coveringClause).mpr
  rw [coveringClause, Formula.realize_sup, Formula.realize_equal, Formula.realize_equal]
  cases h : v 0
  · exact Or.inl h
  · exact Or.inr h

-- Public API client: specialize the universal clause to its ground instances.
example : Bool ⊨ groundInstances coveringClauses :=
  (model_groundInstances_iff flipLanguage_generated coveringClauses).mpr models_covering_closures

-- There is a ground instance even when the variable context is empty.
example : ¬(Bool ⊨ groundInstances ({⟨0, ⊥⟩} : Set (Σ n : ℕ, flipLanguage.Formula (Fin n)))) := by
  intro h
  exact Sentence.not_realize_bot Bool
    (h.realize_of_mem _ ⟨⟨0, ⊥⟩, Set.mem_singleton _, Fin.elim0, rfl⟩)

example : ¬(Bool ⊨ universalClosures ({⟨0, ⊥⟩} : Set (Σ n : ℕ, flipLanguage.Formula (Fin n)))) := by
  intro h
  exact Sentence.not_realize_bot Bool
    (h.realize_of_mem _ ⟨⟨0, ⊥⟩, Set.mem_singleton _, rfl⟩)

private def oneNameLanguage : Language where
  Functions
    | 0 => Unit
    | _ + 1 => Empty
  Relations _ := Empty

local instance : oneNameLanguage.Structure Bool where
  funMap {n} f v :=
    match n, f, v with
    | 0, _, _ => false
    | _ + 1, f, _ => f.elim
  RelMap r _ := r.elim

private def oneNameClause : oneNameLanguage.Formula (Fin 1) :=
  (Term.var 0).equal (.func (l := 0) () Fin.elim0)

private theorem realize_oneName_ground (t : oneNameLanguage.Term Empty) (v : Empty → Bool) :
    t.realize v = false := by
  cases t with
  | var e => exact e.elim
  | @func n f ts => cases n with
    | zero => rfl
    | succ _ => exact f.elim

private def oneNameClauses : Set (Σ n : ℕ, oneNameLanguage.Formula (Fin n)) := {⟨1, oneNameClause⟩}

example : (Bool ⊨ groundInstances oneNameClauses) ∧ ¬(Bool ⊨ universalClosures oneNameClauses) := by
  simp only [Theory.model_iff]
  constructor
  · rintro _ ⟨c, hc, σ, rfl⟩
    obtain rfl : c = ⟨1, oneNameClause⟩ := Set.mem_singleton_iff.mp hc
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst,
      Formula.boundedFormula_realize_eq_realize]
    exact Formula.realize_equal.mpr (realize_oneName_ground (σ 0) _)
  · intro h
    have hc := h _ ⟨⟨1, oneNameClause⟩, Set.mem_singleton _, rfl⟩
    rw [Sentence.Realize, BoundedFormula.realize_alls] at hc
    exact Bool.noConfusion (Formula.realize_equal.mp
      ((Formula.realize_relabel_sumInr oneNameClause).mp (hc fun _ ↦ true)))

end CSLibExtTest.Logics.FirstOrder.TermGeneratedGroundInstances
