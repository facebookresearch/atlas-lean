/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import Std

/-!
# Postconditions of partial exception computations

A successful partial computation satisfies its postcondition. Errors retain
vacuous satisfaction. The bind and map laws express postconditions through
composition, and the successful-return characterization exposes the result.

These helpers originate in SlispCompiler.Correctness.CompilerInvariant. The
implicit type binders are explicit here; every original proposition and proof
body is retained.

Original formalization by Jincheng Guu, aided by Codex.
-/
@[expose] public section
namespace Cslib.Except

/-- A partial computation satisfies `post` whenever it succeeds. -/
def ResultSatisfies {error value : Type _} (result : Except error value)
    (post : value → Prop) : Prop :=
  match result with
  | .error _ => True
  | .ok value => post value

/-- An error satisfies every postcondition. -/
@[simp] theorem resultSatisfies_error {error value : Type}
    (failure : error) (post : value → Prop) :
    ResultSatisfies (.error failure) post := trivial

/-- Throwing a failure satisfies every postcondition. -/
@[simp] theorem resultSatisfies_throw {error value : Type}
    (failure : error) (post : value → Prop) :
    ResultSatisfies (throw failure : Except error value) post := trivial

/-- A successful result satisfies exactly its value's postcondition. -/
@[simp] theorem resultSatisfies_ok {error α : Type} (value : α) (post : α → Prop) :
    ResultSatisfies (.ok value : Except error α) post ↔ post value := Iff.rfl

/-- A pure value satisfies exactly its postcondition. -/
@[simp] theorem resultSatisfies_pure {error α : Type} (value : α) (post : α → Prop) :
    ResultSatisfies (pure value : Except error α) post ↔ post value := Iff.rfl

/-- Every partial result satisfies the constantly true postcondition. -/
@[simp] theorem resultSatisfies_true {error value : Type}
    (result : Except error value) :
    ResultSatisfies result (fun _ => True) := by
  cases result <;> trivial

/-- A bind satisfies its postcondition exactly when each successful value satisfies the
continuation. -/
@[simp] theorem resultSatisfies_bind {error α β : Type} (result : Except error α)
    (next : α → Except error β) (post : β → Prop) :
    ResultSatisfies (result >>= next) post ↔
      ResultSatisfies result (fun value => ResultSatisfies (next value) post) := by
  cases result <;> rfl

/-- Mapping a function pulls the postcondition back along that function. -/
@[simp] theorem resultSatisfies_map {error α β : Type} (transform : α → β)
    (result : Except error α) (post : β → Prop) :
    ResultSatisfies (transform <$> result) post ↔
      ResultSatisfies result (fun value => post (transform value)) := by
  cases result <;> rfl

/-- Conditional satisfaction is equivalent to the corresponding branch implications. -/
@[simp] theorem resultSatisfies_ite {error value : Type} (condition : Prop)
    [Decidable condition] (yes no : Except error value) (post : value → Prop) :
    ResultSatisfies (if condition then yes else no) post ↔
      (condition → ResultSatisfies yes post) ∧
      (¬condition → ResultSatisfies no post) := by
  by_cases holds : condition <;> simp [holds]

/-- A satisfied result that returns `output` establishes its postcondition. -/
theorem resultSatisfies_of_eq_ok {error value : Type}
    {result : Except error value} {output : value}
    {post : value → Prop} (satisfies : ResultSatisfies result post)
    (success : result = .ok output) : post output := by
  rw [success] at satisfies
  exact satisfies

/-- Satisfaction is equivalent to the postcondition at every successful return. -/
theorem resultSatisfies_iff {error value : Type}
    (result : Except error value) (post : value → Prop) :
    ResultSatisfies result post ↔
      ∀ output, result = .ok output → post output := by
  cases result <;> simp [ResultSatisfies]

end Cslib.Except
