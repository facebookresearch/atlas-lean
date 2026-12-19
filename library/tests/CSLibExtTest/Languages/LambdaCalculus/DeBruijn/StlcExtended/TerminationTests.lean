/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.DeBruijn.StlcExtended.Termination

/-!
# Consumers of termination for the extended simply typed lambda calculus

Termination makes the canonical forms of closed values usable for every closed term, not only
for values:
* a closed boolean term evaluates to `tt` or to `ff`;
* a closed term of a sum type evaluates to a left or a right injection of a value;
* a closed term of a product type evaluates to a pair of values;
* a closed term of a function type evaluates to a lambda abstraction.

These four consumers fix the base type to `Unit`; they are general statements about every closed
term of their type shape, not evaluations of concrete programs.

A closed program combining `let`, case analysis on a sum and a conditional evaluates to a
boolean by the first consumer; an explicit reduction sequence shows that its value is `ff`, and
by uniqueness of values it does not evaluate to `tt`. A second closed program takes the right
branch of a case analysis, passes the payload to `λx. (x, tt)` and projects the first component;
an explicit reduction sequence reaches the payload `ff`, not `tt`. An open substitution through
the binder of a right case branch shifts the substituted variable past that binder. The
statements of the termination theorem, of closed reducibility, of the fundamental lemma at the
identity substitution, and of the two substitution laws used at binders are pinned.
-/

@[expose] public section

universe u

namespace Cslib.Languages.LambdaCalculus.StlcExtended.TerminationTests

open Cslib.Languages.LambdaCalculus.StlcExtended
open scoped CslibStlcExtended

/-! ### Canonical results of closed terms -/

/-- A closed boolean term evaluates to `tt` or to `ff`. -/
theorem bool_evaluates (t : Tm (Base := Unit) [] .bool) :
    ∃ v, Steps t v ∧ (v = .tt ∨ v = .ff) := by
  obtain ⟨v, hs, hv⟩ := terminates_closed t
  exact ⟨v, hs, closed_value_bool hv⟩

/-- A closed term of a sum type evaluates to an injection of a value. -/
theorem sum_evaluates {A B : Ty Unit} (s : Tm [] (.sum A B)) :
    ∃ v, Steps s v ∧
      ((∃ a : Tm [] A, Value a ∧ v = .inl a) ∨ (∃ b : Tm [] B, Value b ∧ v = .inr b)) := by
  obtain ⟨v, hs, hv⟩ := terminates_closed s
  exact ⟨v, hs, closed_value_sum hv⟩

/-- A closed term of a product type evaluates to a pair of values. -/
theorem prod_evaluates {A B : Ty Unit} (p : Tm [] (.prod A B)) :
    ∃ v, Steps p v ∧ ∃ (a : Tm [] A) (b : Tm [] B), Value a ∧ Value b ∧ v = .pair a b := by
  obtain ⟨v, hs, hv⟩ := terminates_closed p
  exact ⟨v, hs, closed_value_prod hv⟩

/-- A closed term of a function type evaluates to a lambda abstraction. -/
theorem arr_evaluates {A B : Ty Unit} (f : Tm [] (A ⇒ B)) :
    ∃ v, Steps f v ∧ ∃ body : Tm [A] B, v = .lam body := by
  obtain ⟨v, hs, hv⟩ := terminates_closed f
  exact ⟨v, hs, closed_value_arr hv⟩

/-! ### A closed program -/

/-- `let x = inl tt in case x of inl y => (if y then ff else tt) | inr _ => ff`, with the bound
term of type `bool + unit`. -/
def prog : Tm (Base := Unit) [] .bool :=
  .letIn (.inl .tt : Tm (Base := Unit) [] (.sum .bool .unit))
    (.case (.var .zero) (.ite (.var .zero) .ff .tt) .ff)

/-- The program evaluates to a boolean value, by termination. -/
theorem prog_evaluates : ∃ v, Steps prog v ∧ (v = .tt ∨ v = .ff) :=
  bool_evaluates prog

/-- The program evaluates to `ff`. The proof is a three-step reduction sequence: the `let` step,
the case step on the left injection and the conditional step on `tt`; the statement does not
record the length. -/
theorem prog_steps_ff : Steps prog .ff :=
  .head (.letValue (.inl .tt)) (.head (.caseInl .tt) (.head .iteTt .refl))

/-- Negative check: the program does not evaluate to `tt`, since a term reduces to at most one
value. -/
theorem prog_not_steps_tt : ¬ Steps prog .tt := by
  intro h
  have h' := Steps.value_unique h prog_steps_ff .tt .ff
  cases h'

/-- Negative check: no closed boolean term evaluates both to `tt` and to `ff`. -/
theorem not_steps_tt_and_ff (t : Tm (Base := Unit) [] .bool) :
    ¬ (Steps t .tt ∧ Steps t .ff) := by
  rintro ⟨htt, hff⟩
  have h := Steps.value_unique htt hff .tt .ff
  cases h

/-- `fst ((λx. (x, tt)) (case inr ff of inl _ => tt | inr y => y))`, with the scrutinee of type
`unit + bool`. -/
def progInr : Tm (Base := Unit) [] .bool :=
  .fst (.app (.lam (.pair (.var .zero) .tt))
    (.case (.inr .ff : Tm (Base := Unit) [] (.sum .unit .bool)) .tt (.var .zero)))

/-- The second program evaluates to the payload `ff`: the case step on the right injection, the β
step and the first projection. -/
theorem progInr_steps_ff : Steps progInr .ff :=
  .head (.fst (.appArg (.lam _) (.caseInr .ff)))
    (.head (.fst (.beta .ff)) (.head (.fstPair .ff .tt) .refl))

/-- Negative check: the second program does not evaluate to `tt`, the second component of the
pair. -/
theorem progInr_not_steps_tt : ¬ Steps progInr .tt := by
  intro h
  have h' := Steps.value_unique h progInr_steps_ff .tt .ff
  cases h'

/-! ### Substitution through a case binder -/

/-- In the context `[b, b₁, b₂]` of three booleans, a case analysis whose right branch returns the
pair of its payload and the outer boolean `b`. -/
def openCase : Tm (Base := Unit) [.bool, .bool, .bool] (.prod .bool .bool) :=
  .case (.inr .ff : Tm (Base := Unit) [.bool, .bool, .bool] (.sum .unit .bool))
    (.pair .ff (.var (.succ .zero))) (.pair (.var .zero) (.var (.succ .zero)))

/-- Substituting index `1` of the two-boolean context `[b₁, b₂]` for `b` turns the right branch into
the pair of indices `0` (the payload) and `2` (index `1` shifted past the branch binder). -/
example : openCase.instantiate (.var (.succ .zero)) =
    .case (.inr .ff : Tm (Base := Unit) [.bool, .bool] (.sum .unit .bool))
      (.pair .ff (.var (.succ (.succ .zero))))
      (.pair (.var .zero) (.var (.succ (.succ .zero)))) := by
  rfl

/-! ### Statement pins -/

/-- Pin: every closed term terminates. -/
theorem terminates_closed_pin {Base : Type u} {A : Ty Base} (t : Tm [] A) : Terminates t :=
  terminates_closed t

/-- Pin: every closed term is reducible. -/
theorem reducible_closed_pin {Base : Type u} {A : Ty Base} (t : Tm [] A) : Reducible t :=
  reducible_closed t

/-- Pin: the fundamental lemma at the identity substitution of the empty context. -/
theorem fundamental_id_pin {Base : Type u} {A : Ty Base} (t : Tm [] A) :
    Reducible (Tm.subst Sub.id t) :=
  fundamental t Sub.id (ReducibleSub.empty Sub.id)

/-- Pin: substitution by an extended substitution is lifting followed by instantiation. -/
theorem subst_cons_pin {Base : Type u} {A B : Ty Base} {Γ Δ : List (Ty Base)} (σ : Sub Γ Δ)
    (body : Tm (A :: Γ) B) (a : Tm Δ A) :
    Tm.subst (Sub.cons a σ) body = Tm.instantiate (Tm.subst (Sub.lift σ) body) a :=
  Tm.subst_cons σ body a

/-- Pin: substituting twice is substituting by the composite. -/
theorem subst_subst_pin {Base : Type u} {A : Ty Base} {Γ Δ Ξ : List (Ty Base)} (σ : Sub Γ Δ)
    (τ : Sub Δ Ξ) (t : Tm Γ A) : Tm.subst τ (Tm.subst σ t) = Tm.subst (Sub.comp σ τ) t :=
  Tm.subst_subst σ τ t

end Cslib.Languages.LambdaCalculus.StlcExtended.TerminationTests
