/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.LTL.VardiWolper
import Cslib.Computability.Languages.SafetyLiveness
import Cslib.Foundations.Data.OmegaSequence.Temporal

/-!
# Safety automata for the general safety fragment

A Büchi automaton all of whose states are accepting accepts a word exactly when it has an
infinite run on it. `Cslib.LTL.SafetyAutomatonWanted.safety_automaton_wanted` shows that every
formula of the general safety fragment `Cslib.LTL.SafetyExt` (propositional formulas,
conjunction, disjunction, next, and `always` of any formula of the fragment), read over letters
that are sets of atoms, has such an automaton with finitely many states and the same ω-language.

The proof is derived here. It starts from a finite-state Büchi automaton for the formula, given
by `Cslib.LTL.safety_general_buchi`, and uses two facts.

* Every language of the fragment is a safety property, `Cslib.ωLanguage.IsSafety`: it is closed
  in the product topology on ω-words, that is, every word outside it has a finite prefix none of
  whose extensions is in it (`Cslib.ωLanguage.isSafety_iff`). A propositional formula depends on
  the first letter only, and conjunction, disjunction, next and `always` keep a language closed.
* Restrict a Büchi automaton to its productive states, those from which an accepting run starts
  on some word, and make all of them accepting. The new automaton accepts every word that the
  old one accepts, since an accepting run visits only productive states. Every finite prefix of
  a word that it accepts extends to a word that the old automaton accepts. So when the old
  language is a safety property, the two languages are equal.

## References

* O. Kupferman and M. Y. Vardi, Model checking of safety properties, Computer Aided Verification
  (CAV 1999), Lecture Notes in Computer Science, Springer, 1999, 172–183, read in the authors'
  version at https://www.cs.rice.edu/~vardi/papers/cav991.pdf, §1 (first two pages): a bad prefix of
  a language of infinite words is a finite word none of whose infinite extensions is in the
  language, and a safety language is one in which every word outside it has a bad prefix; a formula
  in positive normal form whose only temporal operators are `G` (always) and `X` (next) is a safety
  formula, which they attribute to Sistla (1994). There a safety automaton is any automaton whose
  language is a safety language.
* S. Zhu, L. M. Tabajara, J. Li, G. Pu and M. Y. Vardi, A Symbolic Approach to Safety LTL Synthesis,
  Hardware and Software: Verification and Testing (HVC 2017), Lecture Notes in Computer Science,
  Springer, 2017, 147–162, numbering of arXiv:1709.07495v2 (the version read): Definition 3 (Safety
  LTL, the until-free formulas in negation normal form), Definition 6 (deterministic safety
  automata, with finitely many states and a partial transition function, which accept a word when
  they have an infinite run on it) and Theorem 5 (for a Safety LTL formula, the deterministic safety
  automaton obtained from the automaton of its bad prefixes accepts exactly the words satisfying the
  formula).
-/

@[expose] public section

namespace Cslib.LTL.SafetyAutomatonWanted

open Filter Cslib.Automata Cslib.Automata.NA Cslib.Automata.ωAcceptor Cslib.ωSequence

section Trim

variable {S Symbol : Type*}

/-- A state of `a` is productive when an accepting run of `a` starts from it, on some word. -/
private def Productive (a : Buchi S Symbol) (q : S) : Prop :=
  ∃ (xs : ωSequence Symbol) (ss : ωSequence S), ss 0 = q ∧ a.OmegaExecution ss xs ∧
    ∃ᶠ k in atTop, ss k ∈ a.accept

/-- `a` restricted to its productive states, all of which are accepting. -/
private def trim (a : Buchi S Symbol) : Buchi {q // Productive a q} Symbol where
  Tr p x q := a.Tr p.1 x q.1
  start := {p | p.1 ∈ a.start}
  accept := Set.univ

/-- An accepting run of `a` visits only productive states, so it is a run of `trim a`. -/
private theorem language_le_language_trim (a : Buchi S Symbol) :
    language a ≤ language (trim a) := by
  rintro xs ⟨ss, hrun, hacc⟩
  have hprod : ∀ k, Productive a (ss k) := fun k =>
    ⟨xs.drop k, ss.drop k, by simp [get_drop], fun i => by
      simpa [get_drop, Nat.add_assoc] using hrun.trans (k + i),
      (drop_frequently_iff_frequently k).mpr hacc⟩
  exact ⟨⟨fun k => ⟨ss k, hprod k⟩⟩, ⟨hrun.start, fun k => hrun.trans k⟩,
    Frequently.of_forall fun _ => trivial⟩

/-- If the language of `a` is a safety property, every word accepted by `trim a` is accepted by
`a`: each of its finite prefixes leads `a` to a productive state, so it extends to a word in the
language of `a`. -/
private theorem language_trim_le (a : Buchi S Symbol) (h : (language a).IsSafety) :
    language (trim a) ≤ language a := by
  rintro xs ⟨ss, hrun, -⟩
  by_contra hxa
  obtain ⟨n, hn⟩ := (ωLanguage.isSafety_iff _).mp h xs hxa
  obtain ⟨u, tt, htt0, htt, hacc⟩ := (ss n).2
  let rr : ωSequence S := ⟨fun k => (ss k).1⟩
  have hrr : a.OmegaExecution rr xs := fun k => hrun.trans k
  have hmtr := hrr.extract_mTr (Nat.zero_le n)
  rw [extract_eq_take] at hmtr
  obtain ⟨ss', hexec, h0, -, hdrop⟩ := LTS.OmegaExecution.append hmtr htt htt0
  refine hn u ⟨ss', ⟨?_, hexec⟩, ?_⟩
  · rw [h0]
    exact hrun.start
  · rw [← drop_frequently_iff_frequently (xs.take n).length, hdrop]
    exact hacc

/-- When the language of `a` is a safety property, `trim a` has the same language. -/
private theorem language_trim (a : Buchi S Symbol) (h : (language a).IsSafety) :
    language (trim a) = language a :=
  le_antisymm (language_trim_le a h) (language_le_language_trim a)

end Trim

section Closed

variable {α : Type*}

private theorem continuous_drop (k : ℕ) : Continuous (fun w : ωSequence α => w.drop k) := by
  rw [← ωSequence.homeomorph.comp_continuous_iff]
  exact continuous_pi fun i => (continuous_apply (i + k)).comp ωSequence.homeomorph.continuous

private theorem isClosed_head (p : α → Prop) : IsClosed {w : ωSequence α | p (w 0)} :=
  (isClosed_discrete {x : WithDiscreteTopology α | p x.ofTopology}).preimage
    ((continuous_apply 0).comp ωSequence.homeomorph.continuous)

/-- The words satisfying a formula of the general safety fragment form a closed set. -/
private theorem isClosed_satisfies {Atom : Type*} (ψ : SafetyExt Atom) :
    IsClosed {w : ωSequence (Set Atom) | Word.Satisfies (fun s a => a ∈ s) w ψ.toLTL} := by
  induction ψ with
  | prop φ =>
    simp only [SafetyExt.toLTL, satisfies_toLTL]
    exact isClosed_head _
  | and ψ ρ ihψ ihρ => exact ihψ.inter ihρ
  | or ψ ρ ihψ ihρ =>
    simp only [SafetyExt.toLTL, Word.Satisfies.or_iff, Set.ofPred_or]
    exact ihψ.union ihρ
  | next ψ ih => exact ih.preimage (continuous_drop 1)
  | always ψ ih =>
    simp only [SafetyExt.toLTL, Word.Satisfies.always_iff, Set.ofPred_forall]
    exact isClosed_iInter fun k => ih.preimage (continuous_drop k)

end Closed

/-- **Safety automata for the general safety fragment.** Every general safety
formula has a safety automaton (all states accepting) with finitely many
states and the same ω-language. -/
public theorem safety_automaton_wanted :
    ∀ {Atom : Type*} (ψ : SafetyExt Atom),
      ∃ (S : Type) (_ : Finite S) (a : Cslib.Automata.NA.Buchi S (Set Atom)),
        Cslib.Automata.ωAcceptor.language a =
            Word.language (fun s a => a ∈ s) ψ.toLTL ∧ a.accept = Set.univ := by
  intro Atom ψ
  obtain ⟨S, hS, a, ha⟩ := safety_general_buchi ψ
  refine ⟨{q // Productive a q}, inferInstance, trim a, ?_, rfl⟩
  rw [language_trim a (by rw [ha]; exact isClosed_satisfies ψ), ha]

end Cslib.LTL.SafetyAutomatonWanted
