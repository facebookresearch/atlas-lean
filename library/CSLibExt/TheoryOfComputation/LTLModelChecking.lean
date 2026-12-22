/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.LTL.Basic
public import Cslib.Computability.Automata.NA.Basic
import CSLibExt.Logics.LTL.FullBuchi
import CSLibExt.Logics.LTL.OmegaWordBridge

/-!
# LTL model checking of finite labelled transition systems

`Cslib.LTLModelCheckingWanted.ltl_model_checking_wanted` constructs a Büchi
automaton whose language is exactly the traces of infinite runs from the
given state that violate the formula. Universal satisfaction is equivalent
to emptiness of this language.
-/

@[expose] public section

namespace Cslib.LTLModelCheckingWanted

open Cslib.Automata.NA
open Cslib.Automata.ωAcceptor

variable {State Label Atom Q : Type}

/-- Synchronize the system's transitions with a Büchi automaton reading the current valuation. -/
private def traceProduct (lts : LTS State Label) (valuation : State → Atom → Prop)
    (s : State) (a : Buchi Q (Set Atom)) : Buchi (State × Q) (Set Atom) where
  Tr p letter q :=
    letter = {x | valuation p.1 x} ∧ lts.UnlabelledTr p.1 q.1 ∧ a.Tr p.2 letter q.2
  start := {p | p.1 = s ∧ p.2 ∈ a.start}
  accept := {p | p.2 ∈ a.accept}

private theorem mem_traceProduct_iff (lts : LTS State Label) (valuation : State → Atom → Prop)
    (s : State) (a : Buchi Q (Set Atom)) (w : ωSequence (Set Atom)) :
    w ∈ language (traceProduct lts valuation s a) ↔
      (∃ run : ℕ → State, run 0 = s ∧ lts.OmegaRun run ∧
        ∀ k, w k = {x | valuation (run k) x}) ∧ w ∈ language a := by
  constructor
  · rintro ⟨path, hpath, hacc⟩
    exact ⟨⟨fun k => (path k).1, hpath.start.1, fun k => (hpath.trans k).2.1,
        fun k => (hpath.trans k).1⟩,
      ⟨⟨fun k => (path k).2⟩, ⟨hpath.start.2, fun k => (hpath.trans k).2.2⟩, hacc⟩⟩
  · rintro ⟨⟨run, hstart, hsteps, htrace⟩, path, hpath, hacc⟩
    exact ⟨⟨fun k => (run k, path k)⟩,
      ⟨⟨hstart, hpath.start⟩, fun k => ⟨htrace k, hsteps k, hpath.trans k⟩⟩, hacc⟩

private theorem satisfies_trace_iff (valuation : State → Atom → Prop)
    (run : ℕ → State) (φ : LTL.Formula Atom) {w : ωSequence (Set Atom)}
    (htrace : ∀ k, w k = {x | valuation (run k) x}) :
    LTL.Word.Satisfies (fun letter x => x ∈ letter) w φ ↔ LTL.Satisfies valuation run φ := by
  have hw : w = (⟨run⟩ : ωSequence State).map (fun t => {x | valuation t x}) :=
    ωSequence.ext htrace
  rw [hw, LTL.Word.satisfies_map, LTL.satisfies_iff_word_satisfies valuation φ run]
  rfl

/-- Source: M. Y. Vardi and P. Wolper, "An automata-theoretic approach to
automatic program verification", *Proceedings of LICS 1986*, 332-344 (product
of the system with the automaton for the negated formula, then emptiness). -/
public theorem ltl_model_checking_wanted :
    ∀ {State Label Atom : Type} [Finite State] (lts : Cslib.LTS State Label)
      (valuation : State → Atom → Prop) (s : State) (φ : Cslib.LTL.Formula Atom),
      ∃ (P : Type) (_ : Finite P) (a : Buchi P (Set Atom)),
        language a =
          {w : Cslib.ωSequence (Set Atom) |
            ∃ run : ℕ → State, run 0 = s ∧ lts.OmegaRun run ∧
              (∀ k, w k = {x | valuation (run k) x}) ∧
              ¬ Cslib.LTL.Satisfies valuation run φ} ∧
        (Cslib.LTL.ForallRuns lts valuation s φ ↔ language a = ⊥)
    := by
  intro State Label Atom _ lts valuation s φ
  let a := LTL.Tableau.buchi (fun (letter : Set Atom) x => x ∈ letter) (.not φ)
  have hLanguage : language (traceProduct lts valuation s a) =
      {w : ωSequence (Set Atom) |
        ∃ run : ℕ → State, run 0 = s ∧ lts.OmegaRun run ∧
          (∀ k, w k = {x | valuation (run k) x}) ∧ ¬ LTL.Satisfies valuation run φ} := by
    apply ωLanguage.mem_ext
    intro w
    have hRecognizes : w ∈ language a ↔
        ¬ LTL.Word.Satisfies (fun (letter : Set Atom) x => x ∈ letter) w φ :=
      (LTL.Tableau.mem_buchi_iff _ _ _).trans LTL.Word.Satisfies.not_iff
    rw [mem_traceProduct_iff, hRecognizes]
    constructor
    · rintro ⟨⟨run, hstart, hsteps, htrace⟩, hnot⟩
      exact ⟨run, hstart, hsteps, htrace,
        fun hsat => hnot ((satisfies_trace_iff valuation run φ htrace).mpr hsat)⟩
    · rintro ⟨run, hstart, hsteps, htrace, hnot⟩
      exact ⟨⟨run, hstart, hsteps, htrace⟩,
        fun hsat => hnot ((satisfies_trace_iff valuation run φ htrace).mp hsat)⟩
  refine ⟨_, inferInstance, traceProduct lts valuation s a, hLanguage, ?_⟩
  constructor
  · intro h
    rw [hLanguage]
    apply ωLanguage.mem_ext
    intro w
    exact ⟨fun ⟨run, hstart, hsteps, _, hnot⟩ => hnot (h run hstart hsteps), False.elim⟩
  · intro h run hstart hsteps
    by_contra hnot
    let w : ωSequence (Set Atom) := ⟨fun k => {x | valuation (run k) x}⟩
    have hw : w ∈ language (traceProduct lts valuation s a) := by
      rw [hLanguage]
      exact ⟨run, hstart, hsteps, fun _ => rfl, hnot⟩
    rw [h] at hw
    exact hw

end Cslib.LTLModelCheckingWanted
