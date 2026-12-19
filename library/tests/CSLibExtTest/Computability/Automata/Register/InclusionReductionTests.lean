/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Register.InclusionReductionDecision
public meta import CSLibExt.Computability.Automata.Register.InclusionReductionDecision

/-!
# Tests for the reduction of containment to universality

The `#guard` checks run the computable procedures `decideContainment` and `decideEquivalence`
(the reduction composed with the universality procedure `FinRA.decideUniversal`) on concrete
automata over the atoms `ℕ`, and run concrete words through the automata and their reductions
with the executable acceptance check `acceptsB`, proved equivalent to membership in the language.
The `example`s check the same instances through the correctness theorems.
-/

namespace Cslib.Automata.Register.InclusionReductionTests

open Cslib.Automata.Register InclusionReduction RegisterAutomaton UniversalDecision

/-! ### Concrete register automata over the equality atoms `ℕ` -/

/-- Example 1 of the paper (Section 3): words whose first atom occurs again later, recognized by a
deterministic automaton with one register and three control states. -/
private def firstAgain : ListDesc eqSig Unit (Fin 3) 1 where
  init := {0}
  accept := {2}
  rules := [⟨0, (), .top, some 0, 1⟩, ⟨1, (), .eq none (some 0), none, 2⟩,
    ⟨1, (), .neg (.eq none (some 0)), none, 1⟩, ⟨2, (), .top, none, 2⟩]

/-- A one-state automaton accepting every word. -/
private def univLang : ListDesc eqSig Unit (Fin 1) 0 := ⟨{0}, {0}, [⟨0, (), .top, none, 0⟩]⟩

/-- A two-state automaton accepting every word. -/
private def univTwo : ListDesc eqSig Unit (Fin 2) 0 :=
  ⟨{0}, {0, 1}, [⟨0, (), .top, none, 1⟩, ⟨1, (), .top, none, 0⟩]⟩

/-- Words of even length. -/
private def evenLen : ListDesc eqSig Unit (Fin 2) 0 :=
  ⟨{0}, {0}, [⟨0, (), .top, none, 1⟩, ⟨1, (), .top, none, 0⟩]⟩

/-- An automaton with no accepting state: the empty language. -/
private def emptyLang : ListDesc eqSig Unit (Fin 1) 0 := ⟨{0}, ∅, []⟩

/-- An automaton accepting only the empty word. -/
private def epsOnly : ListDesc eqSig Unit (Fin 1) 0 := ⟨{0}, {0}, []⟩

/-- A rule whose guard reads a register that is never written: the guard fails on the empty
register, so the language is empty. -/
private def undefGuard : ListDesc eqSig Unit (Fin 2) 1 :=
  ⟨{0}, {1}, [⟨0, (), .eq none (some 0), none, 1⟩]⟩

/-! ### The reduction is computed on finite descriptions -/

-- The reduction is a computable function of the two descriptions: the kernel evaluates the size
-- of its output.
set_option maxRecDepth 100000 in
example : (reduce firstAgain firstAgain).init.card = 2 := by decide

set_option maxRecDepth 100000 in
example : (reduce firstAgain emptyLang).rules.length = 125 := by decide

-- One register, one rule, no `B`-rules: 9 source states and 23 rules, among them a rule that sends
-- the annotation of the undefined-register guard to the accepting sink.
set_option maxRecDepth 100000 in
example : (reduce undefGuard emptyLang).rules.length = 23 := by decide

-- From the initial state of the deterministic component, where no register is defined, the
-- annotated rule cannot fire: its only successor is the accepting sink. Once register `0` is marked
-- as defined, the guard is checked: success records the annotation, failure goes to the sink.
example : (rulesFrom undefGuard emptyLang (.bad none (fun _ => false) false)
    (some ⟨0, by decide⟩)).map (·.dst) = [.sink] := by
  decide

example : (rulesFrom undefGuard emptyLang (.bad none (fun _ => true) false)
    (some ⟨0, by decide⟩)).map (·.dst) =
      [.bad (some ⟨0, by decide⟩) (fun _ => true) true, .sink] := by
  decide

-- The simulating component has no rule for this annotation once it is in an unreachable `A`-state
-- (rule `0` must start in an initial state).
example : rulesFrom undefGuard emptyLang (.good (some ⟨0, by decide⟩) false 0)
    (some ⟨0, by decide⟩) = [] := by
  decide

/-! ### Unambiguity of the inputs -/

private theorem firstAgain_isDeterministic :
    (firstAgain.toRA (eqStructure ℕ)).IsDeterministic := by
  refine ⟨⟨0, by simp [firstAgain], fun q hq => by simpa [firstAgain] using hq⟩, ?_⟩
  intro t₁ ht₁ t₂ ht₂ hsrc _ hsat
  simp only [ListDesc.mem_toRA_rules, firstAgain, List.mem_cons, List.not_mem_nil,
    or_false] at ht₁ ht₂
  rcases ht₁ with rfl | rfl | rfl | rfl <;> rcases ht₂ with rfl | rfl | rfl | rfl <;>
    first
    | exact ⟨rfl, rfl⟩
    | exact absurd hsrc (by decide)
    | (obtain ⟨_, _, h₁, h₂⟩ := hsat; exact absurd h₁ h₂)
    | (obtain ⟨_, _, h₁, h₂⟩ := hsat; exact absurd h₂ h₁)

private theorem firstAgain_isUnambiguous : (firstAgain.toRA (eqStructure ℕ)).IsUnambiguous :=
  firstAgain_isDeterministic.isUnambiguous

private theorem emptyLang_isUnambiguous : (emptyLang.toRA (eqStructure ℕ)).IsUnambiguous :=
  IsDeterministic.isUnambiguous
    ⟨⟨0, by simp [emptyLang], fun q _ => Subsingleton.elim q 0⟩, fun _ ht => by
      simp [emptyLang] at ht⟩

/-! ### Languages of the inputs -/

private theorem not_mem_emptyLang (w : List (Unit × ℕ)) :
    w ∉ (emptyLang.toRA (eqStructure ℕ)).language := by
  rw [mem_language_iff]
  rintro ⟨_, _, _, _, hacc⟩
  simp [emptyLang] at hacc

/-- `5 5` has its first atom again at the second position. -/
private theorem mem_firstAgain :
    [((), 5), ((), 5)] ∈ (firstAgain.toRA (eqStructure ℕ)).language := by
  rw [mem_language_iff_annot]
  refine ⟨[(⟨0, by decide⟩, 5), (⟨1, by decide⟩, 5)], rfl, ?_⟩
  simp [AnnotOK, SrcOK, StartOK, AccOK, ruleA, firstAgain, QFFormula.evalPartial,
    QFFormula.usedRegs, QFFormula.evalTotal, QFFormula.evalVar, Config.update]

/-- With no register written, the guard `x = x₁` fails: the language is empty. -/
private theorem not_mem_undefGuard (w : List (Unit × ℕ)) :
    w ∉ (undefGuard.toRA (eqStructure ℕ)).language := by
  rw [mem_language_iff_annot]
  rintro ⟨v, -, h⟩
  match v, h with
  | [], h => simp [AnnotOK, AccOK, undefGuard] at h
  | (k, x) :: _, h =>
    obtain ⟨-, hg, -⟩ := h
    have hk : k = ⟨0, by decide⟩ := Fin.ext (by have := k.isLt; simp [undefGuard] at this; omega)
    subst hk
    have := hg.1 0 (by simp [ruleA, undefGuard, QFFormula.usedRegs])
    simp at this

/-! ### Correctness of the reduction on examples -/

-- `L(A) ⊆ L(A)`: the reduction of an automaton against itself is universal and, as the automaton is
-- unambiguous, unambiguous.
example : ((reduce firstAgain firstAgain).toRA (eqStructure ℕ)).language = Set.univ :=
  reduce_universal_iff.mpr le_rfl

example : ((reduce firstAgain firstAgain).toRA (eqStructure ℕ)).IsUnambiguous :=
  reduce_isUnambiguous firstAgain_isUnambiguous

-- `L(firstAgain) ⊄ ∅`: the reduction is not universal ...
example : ((reduce firstAgain emptyLang).toRA (eqStructure ℕ)).language ≠ Set.univ := by
  intro h
  rw [reduce_universal_iff] at h
  exact not_mem_emptyLang _ (h mem_firstAgain)

-- ... and it rejects exactly the code of the accepting run of `firstAgain` on `5 5`.
example : enc [((⟨0, by decide⟩ : Fin firstAgain.rules.length), 5), (⟨1, by decide⟩, 5)] ∉
    ((reduce firstAgain emptyLang).toRA (eqStructure ℕ)).language := by
  rw [mem_language_reduce]
  rintro (h | ⟨_, -, -, hb⟩)
  · apply h
    refine ⟨[(⟨0, by decide⟩, 5), (⟨1, by decide⟩, 5)], rfl, ?_⟩
    simp [AnnotOK, SrcOK, StartOK, AccOK, ruleA, firstAgain, QFFormula.evalPartial,
      QFFormula.usedRegs, QFFormula.evalTotal, QFFormula.evalVar, Config.update]
  · exact not_mem_emptyLang _ hb

-- Words that are not codes are accepted: a copy letter with no annotated letter before it ...
example : [((none : Option (Fin firstAgain.rules.length)), 3)] ∈
    ((reduce firstAgain emptyLang).toRA (eqStructure ℕ)).language := by
  rw [mem_language_reduce]
  exact Or.inl fun ⟨_, hv, _⟩ => enc_ne_none_cons hv

-- ... and a copy letter carrying a different atom.
example : [(some (⟨0, by decide⟩ : Fin firstAgain.rules.length), 3), (none, 4)] ∈
    ((reduce firstAgain emptyLang).toRA (eqStructure ℕ)).language := by
  rw [mem_language_reduce]
  refine Or.inl fun ⟨v, hv, _⟩ => ?_
  obtain ⟨v', -, h⟩ := enc_eq_some_cons hv
  simp at h

-- A guard reading an empty register fails, as in the paper's semantics; the deterministic
-- component recognizes this, so containment of the empty language holds and the reduction is
-- universal.
example : ((reduce undefGuard emptyLang).toRA (eqStructure ℕ)).language = Set.univ :=
  reduce_universal_iff.mpr fun w hw => absurd hw (not_mem_undefGuard w)

-- The empty word: `ε ∈ L(epsOnly)` but `ε ∉ ∅`, and the reduction rejects `ε`.
example : ([] : List (Option (Fin epsOnly.rules.length) × ℕ)) ∉
    ((reduce epsOnly emptyLang).toRA (eqStructure ℕ)).language := by
  rw [mem_language_reduce]
  rintro (h | ⟨_, -, -, hb⟩)
  · exact h ⟨[], rfl, ⟨0, by simp [epsOnly], by simp [epsOnly]⟩⟩
  · exact not_mem_emptyLang _ hb

/-! ### Executable acceptance of words -/

/-- Executable acceptance: the configurations reachable along `w`, computed with `FinRA.next`,
contain an accepting one. -/
private def acceptsB {S Q : Type} [DecidableEq S] [DecidableEq Q] {r : ℕ} (A : FinRA S Q r)
    (w : List (S × ℕ)) : Bool :=
  decide (∃ c ∈ w.foldl (fun cs p => cs.biUnion fun c => A.next c p)
    (A.init.image Config.init), c.state ∈ A.accept)

private theorem mem_foldl_next_iff {S Q : Type} [DecidableEq S] [DecidableEq Q] {r : ℕ}
    (A : FinRA S Q r) (w : List (S × ℕ)) (cs : Finset (Config Q ℕ r)) (c' : Config Q ℕ r) :
    c' ∈ w.foldl (fun cs p => cs.biUnion fun c => A.next c p) cs ↔
      ∃ c ∈ cs, A.toRA.Run c w c' := by
  induction w generalizing cs with
  | nil =>
    simp only [List.foldl_nil]
    constructor
    · exact fun h => ⟨c', h, .nil _⟩
    · rintro ⟨c, hc, hr⟩
      cases hr
      exact hc
  | cons p w ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro ⟨c₁, hc₁, hr⟩
      obtain ⟨c, hc, hs⟩ := Finset.mem_biUnion.mp hc₁
      exact ⟨c, hc, .cons (FinRA.mem_next.mp hs) hr⟩
    · rintro ⟨c, hc, hr⟩
      cases hr with
      | cons hs hr => exact ⟨_, Finset.mem_biUnion.mpr ⟨c, hc, FinRA.mem_next.mpr hs⟩, hr⟩

/-- `acceptsB` decides membership in the language. -/
private theorem acceptsB_iff {S Q : Type} [DecidableEq S] [DecidableEq Q] {r : ℕ}
    (A : FinRA S Q r) (w : List (S × ℕ)) : acceptsB A w = true ↔ w ∈ A.toRA.language := by
  rw [acceptsB, decide_eq_true_iff, mem_language_iff]
  constructor
  · rintro ⟨c, hc, hacc⟩
    obtain ⟨c₀, hc₀, hr⟩ := (mem_foldl_next_iff A w _ c).mp hc
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hc₀
    exact ⟨q₀, hq₀, c, hr, hacc⟩
  · rintro ⟨q₀, hq₀, c, hr, hacc⟩
    exact ⟨c, (mem_foldl_next_iff A w _ c).mpr ⟨_, Finset.mem_image_of_mem _ hq₀, hr⟩, hacc⟩

-- Words of the inputs.
#guard acceptsB firstAgain.toFinRA [((), 5), ((), 5)]
#guard acceptsB firstAgain.toFinRA [((), 5), ((), 6), ((), 5)]
#guard !acceptsB firstAgain.toFinRA [((), 5), ((), 6)]
#guard !acceptsB undefGuard.toFinRA [((), 7)]
#guard acceptsB evenLen.toFinRA [((), 1), ((), 2)]
#guard !acceptsB evenLen.toFinRA [((), 1)]
#guard acceptsB univLang.toFinRA [((), 1)]
#guard !acceptsB emptyLang.toFinRA []

-- Words of the reductions: the code of the accepting run of `firstAgain` on `5 5` (rules `0`, `1`)
-- is rejected against `∅` and accepted against the universal language; words that are not codes
-- (a copy letter first, a copy letter with another atom, a run that cannot fire) are accepted.
#guard !acceptsB (reduce firstAgain emptyLang).toFinRA
  (enc [((⟨0, by decide⟩ : Fin firstAgain.rules.length), 5), (⟨1, by decide⟩, 5)])
#guard acceptsB (reduce firstAgain univLang).toFinRA
  (enc [((⟨0, by decide⟩ : Fin firstAgain.rules.length), 5), (⟨1, by decide⟩, 5)])
#guard acceptsB (reduce firstAgain emptyLang).toFinRA [(none, 3)]
#guard acceptsB (reduce firstAgain emptyLang).toFinRA
  [(some (⟨0, by decide⟩ : Fin firstAgain.rules.length), 3), (none, 4)]
#guard acceptsB (reduce firstAgain emptyLang).toFinRA
  (enc [((⟨1, by decide⟩ : Fin firstAgain.rules.length), 5)])
#guard acceptsB (reduce undefGuard emptyLang).toFinRA
  (enc [((⟨0, by decide⟩ : Fin undefGuard.rules.length), 7)])

example : [((), 5), ((), 6)] ∉ (firstAgain.toRA (eqStructure ℕ)).language := fun h => by
  have := (acceptsB_iff firstAgain.toFinRA _).mpr h
  revert this
  decide

/-! ### Executed decision procedures -/

-- Without registers in the inputs (one-register reductions).
#guard decideContainment emptyLang univLang
#guard !decideContainment univLang emptyLang
#guard decideContainment evenLen univTwo
#guard !decideContainment univTwo evenLen
#guard decideEquivalence univLang univTwo
#guard !decideEquivalence evenLen univTwo
#guard decideContainment epsOnly evenLen
#guard !decideContainment epsOnly emptyLang

-- With a one-register input (two-register reductions).
#guard decideContainment firstAgain univLang
#guard !decideContainment firstAgain emptyLang
#guard !decideContainment univLang firstAgain
#guard decideContainment undefGuard emptyLang
#guard firstAgain.toFinRA.decideContainment univLang.toFinRA
#guard !firstAgain.toFinRA.decideEquivalence univLang.toFinRA

/-! ### Theorem 4 through the universality procedure -/

-- The decision procedures answer correctly on these instances.
example : firstAgain.toFinRA.decideContainment firstAgain.toFinRA = true :=
  (FinRA.decideContainment_iff firstAgain.toFinRA firstAgain.toFinRA
    firstAgain_isUnambiguous).mpr le_rfl

example : firstAgain.toFinRA.decideEquivalence firstAgain.toFinRA = true :=
  (FinRA.decideEquivalence_iff firstAgain.toFinRA firstAgain.toFinRA firstAgain_isUnambiguous
    firstAgain_isUnambiguous).mpr rfl

example : firstAgain.toFinRA.decideContainment emptyLang.toFinRA = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [FinRA.decideContainment_iff firstAgain.toFinRA emptyLang.toFinRA emptyLang_isUnambiguous] at h
  exact not_mem_emptyLang _ (h mem_firstAgain)

-- Containment does not require the left-hand automaton to be unambiguous.
example : undefGuard.toFinRA.decideContainment emptyLang.toFinRA = true :=
  (FinRA.decideContainment_iff undefGuard.toFinRA emptyLang.toFinRA emptyLang_isUnambiguous).mpr
    fun w hw =>
    absurd hw (not_mem_undefGuard w)

-- The `Decidable` instances built from the procedures.
example : Decidable (firstAgain.toFinRA.toRA.language ≤ emptyLang.toFinRA.toRA.language) :=
  FinRA.decidableLanguageLe firstAgain.toFinRA emptyLang.toFinRA emptyLang_isUnambiguous

example : Decidable (firstAgain.toFinRA.toRA.language = firstAgain.toFinRA.toRA.language) :=
  FinRA.decidableLanguageEq firstAgain.toFinRA firstAgain.toFinRA firstAgain_isUnambiguous
    firstAgain_isUnambiguous

end Cslib.Automata.Register.InclusionReductionTests
