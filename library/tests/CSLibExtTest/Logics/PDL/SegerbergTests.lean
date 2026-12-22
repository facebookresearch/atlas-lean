/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.PDL.Segerberg

/-! # Tests for Segerberg derivability -/

open Cslib.PDL

variable {Atom Label : Type*} (α β : Program Atom Label) (φ ψ : Formula Atom Label)

-- Substitute a box into excluded middle, even if there are no propositional atoms.
example : SegerbergDerivable (.imp (.imp (.box α φ) .bot) (.imp (.box α φ) .bot)) :=
  .tautology (.or (.atom ()) (.imp (.atom ()) .falsum)) (fun _ => .box α φ)
    (fun v => Classical.em (v ()))

-- Two distinct variables, one repeated, and a genuinely classical implication.
example : SegerbergDerivable (.imp (.imp (.imp φ ψ) φ) φ) := by
  refine .tautology (.imp (.imp (.imp (.atom true) (.atom false)) (.atom true)) (.atom true))
    (fun b => if b then φ else ψ) ?_
  intro v h
  exact Classical.byContradiction fun hn => hn (h fun hp => (hn hp).elim)

-- Project a conjunct after substituting two different formulas.
example : SegerbergDerivable (.imp (.conj φ ψ) φ) :=
  .tautology (.imp (.and (.atom true) (.atom false)) (.atom true))
    (fun b => if b then φ else ψ) (fun _ h => And.left h)

-- Necessitation and modus ponens lift a proved implication through any program.
example (h : SegerbergDerivable (.imp φ ψ)) : SegerbergDerivable (.imp (.box α φ) (.box α ψ)) :=
  .mp (.gen α h) (.boxImp α φ ψ)

example : SegerbergDerivable (.biimp (.box α (.conj φ ψ)) (.conj (.box α φ) (.box α ψ))) :=
  .boxConj α φ ψ

example : SegerbergDerivable (.biimp (.box (.choice α β) φ) (.conj (.box α φ) (.box β φ))) :=
  .boxChoice α β φ

example : SegerbergDerivable (.biimp (.box (.seq α β) φ) (.box α (.box β φ))) :=
  .boxSeq α β φ

example : SegerbergDerivable (.biimp (.box (.test ψ) φ) (.imp ψ φ)) :=
  .boxTest ψ φ

example : SegerbergDerivable (.biimp (.box (.star α) φ) (.conj φ (.box α (.box (.star α) φ)))) :=
  .starUnfold α φ

example (h : SegerbergDerivable (.conj φ (.box (.star α) (.imp φ (.box α φ))))) :
    SegerbergDerivable (.box (.star α) φ) :=
  .mp h (.starInduction α φ)

-- Check the classical abbreviations against the existing relational semantics.
example {World : Type*} (M : Model World Atom Label) (w : World) :
    Sat M (.biimp φ ψ) w ↔ (Sat M φ w ↔ Sat M ψ w) := by
  change (¬ ((Sat M φ w → Sat M ψ w) → ¬ (Sat M ψ w → Sat M φ w))) ↔ _
  rw [not_imp, not_not]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩
