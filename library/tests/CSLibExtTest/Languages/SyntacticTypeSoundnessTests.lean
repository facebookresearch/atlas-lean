/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.SyntacticTypeSoundness

/-!
# Tests for syntactic type soundness

A toy language has a two-step path from `start` to a result and a branch from `start` into
a self-loop. In this nondeterministic system, `start` can run forever but is not divergent
in the theorem's sense, because the result is terminal. The loop itself is divergent.
The separate faulty program `wrong` is untypable, even though it can still step.
-/

set_option autoImplicit false

namespace Cslib.Languages.SyntacticTypeSoundnessTests

open Relation (Preserves ReflTransGen)
open Cslib.Languages.TypeSafety (syntactic_type_soundness)

private inductive Program where
  | start | next | loop | answer | wrong

private inductive Step : Program → Program → Prop where
  | next : Step .start .next
  | finish : Step .next .answer
  | fork : Step .start .loop
  | loop : Step .loop .loop
  | recover : Step .wrong .answer

private abbrev Reaches : Program → Program → Prop := ReflTransGen Step

private def Value (e : Program) : Prop := e = .answer

private def Faulty (e : Program) : Prop := e = .wrong

private def HasType (e : Program) (A : Bool) : Prop := ¬ Faulty e ∧ A = false

private theorem start_reaches_answer : Reaches .start .answer :=
  (ReflTransGen.single Step.next).tail Step.finish

private theorem start_cannot_reach_wrong : ¬ Reaches .start .wrong := by
  have h : ∀ {e}, Reaches .start e → e ≠ .wrong := by
    intro e he
    cases he with
    | refl => simp
    | tail _ hs => cases hs <;> simp
  exact fun hw => h hw rfl

private theorem loop_reaches_only_self {e : Program} (h : Reaches .loop e) : e = .loop := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    cases ih
    cases hs
    rfl

private theorem loop_diverges : ∀ e, Reaches .loop e → ∃ e', Step e e' := by
  intro e he
  rw [loop_reaches_only_self he]
  exact ⟨.loop, .loop⟩

private theorem start_not_divergent : ¬ (∀ e, Reaches .start e → ∃ e', Step e e') := by
  intro h
  obtain ⟨_, hs⟩ := h .answer start_reaches_answer
  cases hs

/- Independent check: `start` reaches a terminal answer of exactly its original type,
never reaches `wrong`, and can reach a self-loop without being divergent. -/
example :
    (∃ e, Reaches .start e ∧ Value e ∧ HasType e false ∧ ¬ HasType e true) ∧
    ¬ Reaches .start .wrong ∧
    (∃ e, Reaches .start e ∧ Step e e) ∧
    ¬ (∀ e, Reaches .start e → ∃ e', Step e e') := by
  exact ⟨⟨.answer, start_reaches_answer, rfl, by simp [HasType, Faulty], by simp [HasType]⟩,
    start_cannot_reach_wrong, ⟨.loop, .single .fork, .loop⟩, start_not_divergent⟩

/- Independent check: all programs reachable from `loop` can step and none is a value or faulty. -/
example : (∀ e, Reaches .loop e → ∃ e', Step e e') ∧
    (∀ e, Reaches .loop e → ¬ Value e ∧ ¬ Faulty e) := by
  refine ⟨loop_diverges, fun e he => ?_⟩
  rw [loop_reaches_only_self he]
  simp [Value, Faulty]

/- Independent check: zero steps suffice at an initial value, while zero steps from `wrong`
already reach a fault (even though it is reducible). -/
example : (Reaches .answer .answer ∧ Value .answer) ∧
    (Reaches .wrong .wrong ∧ Faulty .wrong ∧ Step .wrong .answer) :=
  ⟨⟨.refl, rfl⟩, ⟨.refl, rfl, .recover⟩⟩

private theorem preservation (A : Bool) : Preserves Step (HasType · A) := by
  intro e e' hs he
  cases hs <;> exact ⟨by simp [Faulty], he.2⟩

private theorem uniformEvaluation (e : Program) (h : ∀ f, Reaches e f → ¬ Faulty f) :
    (∀ e', Reaches e e' → ∃ e'', Step e' e'') ∨ ∃ v, Reaches e v ∧ Value v := by
  cases e with
  | start => exact Or.inr ⟨.answer, start_reaches_answer, rfl⟩
  | next => exact Or.inr ⟨.answer, .single .finish, rfl⟩
  | loop => exact Or.inl loop_diverges
  | answer => exact Or.inr ⟨.answer, .refl, rfl⟩
  | wrong => exact (h .wrong .refl rfl).elim

/- Client check: use both conjuncts of the public theorem for the branching program. -/
example : (∃ e, Reaches .start e ∧ Value e ∧ HasType e false) ∧ ¬ Reaches .start .wrong := by
  have ht : HasType .start false := by simp [HasType, Faulty]
  obtain ⟨houtcome, hsafe⟩ := syntactic_type_soundness Step Value Faulty HasType
    preservation uniformEvaluation (fun hf hty => hty.1 hf) ht
  exact ⟨houtcome.resolve_left start_not_divergent, fun h => hsafe .wrong h rfl⟩

end Cslib.Languages.SyntacticTypeSoundnessTests
