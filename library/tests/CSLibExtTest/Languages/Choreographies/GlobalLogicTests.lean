/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.Choreographies.GlobalLogic

/-!
# Tests of the global logic for choreographies
-/

namespace Cslib.GlobalCalculus.LogicTests

open Mech Relation

universe u v

section Quantifiers

variable {E : Type u} {V : Type v}

private def renameAction {P S K L P' S' K' L' : Type} (p : P → P') (s : S → S') (k : K → K')
    (l : L → L') : Action P S K L → Action P' S' K' L'
  | .init A B a h => .init (p A) (p B) (s a) (k h)
  | .com A B h => .com (p A) (p B) (k h)
  | .sel A B h i => .sel (p A) (p B) (k h) (l i)

private def rename {P S K L P' S' K' L' : Type} {X X' : Type u} (p : P → P') (s : S → S')
    (k : K → K') (l : L → L') (x : X → X') : Formula P S K L X → Formula P' S' K' L' X'
  | .exParticipant φ => .exParticipant (rename (Option.map p) s k l x φ)
  | .exService φ => .exService (rename p (Option.map s) k l x φ)
  | .exSession φ => .exSession (rename p s (Option.map k) l x φ)
  | .exBranch φ => .exBranch (rename p s k (Option.map l) x φ)
  | .exExpr φ => .exExpr (rename p s k l (Option.map x) φ)
  | .and φ χ => .and (rename p s k l x φ) (rename p s k l x χ)
  | .not φ => .not (rename p s k l x φ)
  | .dia ℓ φ => .dia (renameAction p s k l ℓ) (rename p s k l x φ)
  | .inactive => .inactive
  | .eq e A f B => .eq (x e) (p A) (x f) (p B)
  | .par φ χ => .par (rename p s k l x φ) (rename p s k l x χ)
  | .eventually φ => .eventually (rename p s k l x φ)

private theorem elim_comp_map {α β γ : Type*} (f : α → β) (g : β → γ) (c : γ) :
    (fun n => Option.elim n c g) ∘ Option.map f = fun n => Option.elim n c (g ∘ f) := by
  funext n; cases n <;> rfl

-- Substitution lemma: a renamed formula holds when the original does under the composed names.
private theorem sat_rename {P S K L P' S' K' L' : Type} {X X' : Type u} (ρ : Evaluation E V)
    (φ : Formula P S K L X) (p : P → P') (s : S → S') (k : K → K') (l : L → L') (x : X → X')
    (v : Assignment E P' S' K' L' X') (c : Config E V) :
    (rename p s k l x φ).Sat ρ v c ↔
      φ.Sat ρ ⟨v.participant ∘ p, v.service ∘ s, v.session ∘ k, v.branch ∘ l, v.expr ∘ x⟩ c := by
  induction φ generalizing P' S' K' L' X' c with
  | exParticipant _ ih | exService _ ih | exSession _ ih | exBranch _ ih | exExpr _ ih =>
    simp only [rename, Formula.Sat, ih, elim_comp_map]
  | and _ _ ih jh | par _ _ ih jh => simp only [rename, Formula.Sat, ih, jh]
  | not _ ih | eventually _ ih => simp only [rename, Formula.Sat, ih]
  | dia ℓ _ ih => cases ℓ <;> simp only [rename, Formula.Sat, ih] <;> rfl
  | inactive | eq => rfl

variable (ρ : Evaluation E V) (σ : GlobalStore ℕ ℕ V) (C : Term E ℕ ℕ)

-- Each quantifier says that the formula holds with some value of its own kind put for the
-- bound name.
example (φ : Formula (Option ℕ) ℕ ℕ ℕ E) :
    Satisfies ρ σ C (.exParticipant φ) ↔
      ∃ A, Satisfies ρ σ C (rename (·.getD A) id id id id φ) :=
  exists_congr fun A => by
    simp only [Satisfies, sat_rename]
    exact iff_of_eq (by congr; funext n; cases n <;> rfl)

example (φ : Formula ℕ (Option ℕ) ℕ ℕ E) :
    Satisfies ρ σ C (.exService φ) ↔ ∃ a, Satisfies ρ σ C (rename id (·.getD a) id id id φ) :=
  exists_congr fun a => by
    simp only [Satisfies, sat_rename]
    exact iff_of_eq (by congr; funext n; cases n <;> rfl)

example (φ : Formula ℕ ℕ (Option ℕ) ℕ E) :
    Satisfies ρ σ C (.exSession φ) ↔ ∃ k, Satisfies ρ σ C (rename id id (·.getD k) id id φ) :=
  exists_congr fun k => by
    simp only [Satisfies, sat_rename]
    exact iff_of_eq (by congr; funext n; cases n <;> rfl)

example (φ : Formula ℕ ℕ ℕ (Option ℕ) E) :
    Satisfies ρ σ C (.exBranch φ) ↔ ∃ l, Satisfies ρ σ C (rename id id id (·.getD l) id φ) :=
  exists_congr fun l => by
    simp only [Satisfies, sat_rename]
    exact iff_of_eq (by congr; funext n; cases n <;> rfl)

example (φ : Formula ℕ ℕ ℕ ℕ (Option E)) :
    Satisfies ρ σ C (.exExpr φ) ↔ ∃ e, Satisfies ρ σ C (rename id id id id (·.getD e) φ) :=
  exists_congr fun e => by
    simp only [Satisfies, sat_rename]
    exact iff_of_eq (by congr; funext n; cases n <;> rfl)

private def or {P S K L : Type} {X : Type u} (φ χ : Formula P S K L X) : Formula P S K L X :=
  .not (.and (.not φ) (.not χ))

-- Quantification over a whole action, by cases on its form.
private def next (φ : Formula ℕ ℕ ℕ ℕ E) : Formula ℕ ℕ ℕ ℕ E :=
  or (.exParticipant <| .exParticipant <| .exService <| .exSession <|
      .dia (.init (some none) none none none) (rename (some ∘ some) some some id id φ)) <|
  or (.exParticipant <| .exParticipant <| .exSession <|
      .dia (.com (some none) none none) (rename (some ∘ some) id some id id φ))
    (.exParticipant <| .exParticipant <| .exSession <| .exBranch <|
      .dia (.sel (some none) none none none) (rename (some ∘ some) id some some id φ))

example (φ : Formula ℕ ℕ ℕ ℕ E) :
    Satisfies ρ σ C (next φ) ↔
      ∃ ℓ σ' C', (lts ρ).Tr (σ, C) ℓ (σ', C') ∧ Satisfies ρ σ' C' φ := by
  have key (c' : Config E V) : Satisfies ρ c'.1 c'.2 φ ↔ φ.Sat ρ ⟨id, id, id, id, id⟩ c' :=
    Iff.rfl
  simp only [next, or, Satisfies, Formula.Sat, sat_rename, not_and_or, not_not]
  constructor
  · rintro (⟨A, B, a, h, c', hc, hφ⟩ | ⟨A, B, k, c', hc, hφ⟩ | ⟨A, B, k, l, c', hc, hφ⟩)
    exacts [⟨_, c'.1, c'.2, hc, hφ⟩, ⟨_, c'.1, c'.2, hc, hφ⟩, ⟨_, c'.1, c'.2, hc, hφ⟩]
  · rintro ⟨ℓ | ℓ | ℓ, σ', C', hc, hφ⟩
    · exact .inl ⟨_, _, _, _, (σ', C'), hc, hφ⟩
    · exact .inr (.inl ⟨_, _, _, (σ', C'), hc, hφ⟩)
    · exact .inr (.inr ⟨_, _, _, _, (σ', C'), hc, hφ⟩)

end Quantifiers

-- Expression `0` has no value. Expression `x + 1` reads the local variable `x`.
private def read : Evaluation ℕ Bool where
  eval s e := e.casesOn none fun x => some (s x)
  bool := Function.Embedding.refl _
  decEq := inferInstance

private def store : GlobalStore ℕ ℕ Bool := fun p x => decide (p = x)

private def send : Term ℕ ℕ ℕ := .com 1 2 7 2 1 .nil

-- Each side of a comparison is evaluated at its own participant.
example : Satisfies read store send (.eq 2 1 3 2) := ⟨true, rfl, rfl⟩
example : ¬Satisfies read store send (.eq 2 1 2 2) := by
  rintro ⟨_, h, h'⟩; cases h; cases h'

-- A comparison fails when neither side has a value, even between equal expressions.
example : ¬Satisfies read store send (.eq 0 1 0 1) := by rintro ⟨_, h, _⟩; cases h

-- The formula after an action is read in the new store: here `1` sends `true` to variable `1`
-- of `2`.
example : ¬Satisfies read store send (.eq 2 1 2 2) ∧
    Satisfies read store send (.dia (.com 1 2 7) (.eq 2 1 2 2)) :=
  ⟨(by rintro ⟨_, h, h'⟩; cases h; cases h'), _, .com rfl, true, rfl, rfl⟩

-- A placeholder ranges over expressions, read in the store of the participant that it is at.
example : Satisfies read store send
    (.exExpr (.and (.eq none 1 (some 2) 1) (.eq none 2 (some 2) 2))) :=
  ⟨2, ⟨true, rfl, rfl⟩, false, rfl, rfl⟩

-- A quantified session channel links the opening of a session to its later use.
example : Satisfies read store (.init 1 2 3 (.com 1 2 none 2 1 .nil))
    (.exSession (.dia (.init 1 2 3 none) (.dia (.com 1 2 none) .inactive))) :=
  ⟨7, _, .init (by simp [Term.Fresh]), _, .com rfl, .refl _⟩

-- The two parts of a spatial conjunction are found up to structural congruence.
example : Satisfies read store send (.par (.dia (.com 1 2 7) .inactive) .inactive) :=
  ⟨send, .nil, .symm (.unit _), ⟨_, .com rfl, .refl _⟩, .refl _⟩

-- The eventually operator needs at least one step: nothing holds eventually at a terminal
-- configuration, not even a formula that holds there.
example (φ : Formula ℕ ℕ ℕ ℕ ℕ) :
    ¬Satisfies read store (.cond 1 2 .nil .nil) (.eventually φ) := by
  rintro ⟨_, h, _⟩
  obtain ⟨_, ⟨ℓ, h⟩, _⟩ := TransGen.head'_iff.mp h
  exact cond_nil_isTerminal read store 1 2 ℓ _ h

example : Satisfies read store (.com 1 2 7 2 1 send) (.eventually .inactive) :=
  ⟨_, .tail (.single ⟨_, .com rfl⟩) ⟨_, .com rfl⟩, .refl _⟩

end Cslib.GlobalCalculus.LogicTests
