/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.PathInterpolation
import Mathlib.Tactic.FinCases

/-!
# Tests for inductive sequence interpolants

In a small first-order language, the empty theory suffices for interpolation across a copy
step from a unary predicate to its negation. For any theory, two transitions imposing opposite
unary tests on their shared state, with true initial and error conditions, have an explicit
interpolant. Negative examples check a wrong-time variable, a one-sided nullary predicate
and the feasible path with all conditions true over the empty theory.
-/

open FirstOrder FirstOrder.Language Cslib.Logic.FOL

namespace CSLibExtTest.Logics.FirstOrder.PathInterpolation

variable {L : Language.{0, 0}}

-- One transition: P(x₀), x₀ = x₁, ¬P(x₁).
private def copyPath (P : L.Relations 1) : ProgramPath L Unit 0 where
  initial := P.formula₁ (.var ())
  transition _ := (Term.var (.inl ())).equal (.var (.inr ()))
  error := (P.formula₁ (.var ())).not

example (P : L.Relations 1) :
    ∃ I, IsInductiveSequenceInterpolant (∅ : L.Theory) (copyPath P) I := by
  apply exists_inductiveSequenceInterpolant (hasCraigInterpolation_empty _ _)
  have hs : (copyPath P).suffixAt 0 = (copyPath P).transitionAt 0 ⊓
      (copyPath P).suffixAt (Fin.last 1) := by
    exact Fin.reverseInduction_castSucc (0 : Fin 1)
  rw [hs, ProgramPath.suffixAt, Fin.reverseInduction_last, Theory.Imp, Theory.models_formula_iff]
  intro M v
  simp [ProgramPath.prefixAt, ProgramPath.transitionAt, copyPath]
  intro hp he
  rwa [← he]

-- The middle formula uses precisely the post-state of step zero and the pre-state of step one.
private def oppositeTests (P : L.Relations 1) : ProgramPath L Unit 1 where
  initial := ⊤
  transition := ![P.formula (fun _ => .var (.inr ())), (P.formula (fun _ => .var (.inl ()))).not]
  error := ⊤

example (P : L.Relations 1) (T : L.Theory) :
    IsInductiveSequenceInterpolant T (oppositeTests P)
      ![⊤, P.formula (fun _ => .var (1, ())), ⊥] := by
  refine ⟨Theory.imp_top _, ?_, Theory.inf_imp_left _ _, ?_⟩
  · intro j
    fin_cases j
    · exact Theory.inf_imp_right _ _
    · intro M v xs h
      obtain ⟨hp, hn⟩ := BoundedFormula.realize_inf.mp h
      exact hn hp
  · intro i
    fin_cases i
    · change (∅ ∪ ∅ : Set L[[Fin 3 × Unit]].Symbols) ⊆ _
      simp
    · let a : L.Formula (Fin 3 × Unit) := P.formula (fun _ => .var (1, ()))
      change symbolsWithFreeVars a ⊆
        symbolsWithFreeVars (⊤ ⊓ a) ∩ symbolsWithFreeVars (a.not ⊓ ⊤)
      rw [symbolsWithFreeVars_inf, symbolsWithFreeVars_inf, symbolsWithFreeVars_not]
      exact Set.subset_inter Set.subset_union_right Set.subset_union_left
    · exact Set.empty_subset _

-- Initiation, propagation and refutation alone would accept this tuple. The initial cut
-- rejects x₁ = x₁ because only x₀ occurs in the prefix.
example (T : L.Theory) :
    let eq : L.Formula Unit := (Term.var ()).equal (.var ())
    let p : ProgramPath L Unit 0 := ⟨eq, fun _ => ⊥, eq⟩
    ¬ IsInductiveSequenceInterpolant T p ![eq.relabel (Prod.mk 1), ⊥] := by
  intro eq p h
  let future : L[[Fin 2 × Unit]].Symbols := .inl ⟨0, L.con (1, ())⟩
  have occurs : future ∈ symbolsWithFreeVars (eq.relabel (Prod.mk 1)) := Or.inl (Or.inl rfl)
  have hp := (h.2.2.2 0 occurs).1
  let present : L[[Fin 2 × Unit]].Symbols := .inl ⟨0, L.con (0, ())⟩
  have hne : future ≠ present := by
    intro hfp
    have he : L.con ((1 : Fin 2), ()) = L.con (0, ()) :=
      eq_of_heq (Sigma.mk.inj (Sum.inl.inj hfp)).2
    exact (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst (Sum.inr.inj he))
  rcases hp with (hp | hp) | (hp | hp)
  all_goals first | exact hne hp | exact Fin.elim0 (Set.mem_iUnion.mp hp).choose

-- A nullary predicate from the initial condition is not available in a symbol-free suffix.
example (T : L.Theory) (R : L.Relations 0) :
    let a : L.Formula Empty := R.formula Fin.elim0
    let p : ProgramPath L Empty 0 := ⟨a, fun _ => ⊥, ⊤⟩
    ¬ IsInductiveSequenceInterpolant T p ![a.relabel (Prod.mk 0), ⊥] := by
  intro a p h
  let r : L[[Fin 2 × Empty]].Symbols := .inr ⟨0, .inl R⟩
  have occurs : r ∈ symbolsWithFreeVars (a.relabel (Prod.mk 0)) := Or.inl rfl
  have hs := (h.2.2.2 0 occurs).2
  change r ∈ symbolsWithFreeVars ((⊥ : L.Formula (Fin 2 × Empty)) ⊓ ⊤) at hs
  rw [symbolsWithFreeVars_inf] at hs
  exact (show r ∉ (∅ ∪ (∅ ∪ ∅) : Set L[[Fin 2 × Empty]].Symbols) by simp) hs

-- Even with no program variables, a feasible path has no such tuple.
example :
    let p : ProgramPath L Empty 0 := ⟨⊤, fun _ => ⊤, ⊤⟩
    ¬ ∃ I, IsInductiveSequenceInterpolant (∅ : L.Theory) p I := by
  rintro p ⟨I, h⟩
  let M : (∅ : L.Theory).ModelType := default
  have href := h.infeasible M (fun x => x.2.elim) Fin.elim0
  apply href
  change BoundedFormula.Realize ((⊤ : L.Formula (Fin 2 × Empty)) ⊓ (⊤ ⊓ ⊤)) _ _
  simp

end CSLibExtTest.Logics.FirstOrder.PathInterpolation
