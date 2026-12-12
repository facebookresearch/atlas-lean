/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.Guessing
public import CSLibExt.Computability.Automata.Register.RepeatedLetter

/-!
# Example 3 with guessing, and the failure of Theorem 1 with guessing

Example 3 of Klin, Lasota, and Toruńczyk (FoSSaCS 2021) is the complement `lastRepeatedᶜ` of
Example 2: the words whose last atom does not occur earlier, including the empty word and all
one-letter words. Over equality atoms it is not recognized by any register automaton without
guessing (`not_isNRARecognizable_compl_lastRepeated`), but it is recognized with guessing. Section 4
concludes that Theorem 1 fails for automata with guessing.

This module builds an explicit one-register automaton with guessing, in the syntax of
`CSLibExt.Computability.Automata.Register.Guessing`, with three states:

* `start` (initial and accepting, for the empty word);
* on the first letter `x`, either go to `fin` (the word has one letter), or guess an atom `y ≠ x`
  into the register and go to `wait` (`y` is the announced last letter);
* in `wait` with register `x₁`, stay on `x ≠ x₁` and move to `fin` on `x = x₁`;
* `fin` (accepting) has no outgoing rule, so the letter `x = x₁` must be the last one.

All guards are equality formulas over the input `x`, the old register `x₁`, and the guessed
atom `y`, so the automaton is defined over every relational structure.

## Main results

* `lastFreshGNRA_language`: the automaton recognizes exactly `lastRepeatedᶜ`.
* `isOneGuessingNRARecognizable_compl_lastRepeated`: Example 3 with guessing and one register.
* `isGuessingNRARecognizable_compl_lastRepeated_and_not_isNRARecognizable`: over equality atoms,
  guessing recognizes a language that no automaton without guessing recognizes.
* `not_isDRARecognizable_of_guessing_and_coGuessing`: Example 2 and its complement are both
  recognized by one-register automata with guessing (Example 2 even without guessing), yet neither
  is recognized by a deterministic register automaton.
* `not_forall_guessing_and_coGuessing_imp_dra`: the statement of Theorem 1 with guessing in both
  hypotheses is false over equality atoms.
* `isGuessingNRARecognizable_reverse_compl_lastRepeated`: the reversal of Example 3 is recognized
  with guessing (even deterministically without guessing). This is the instance of reversal used
  by the paper's remark; general closure of automata with guessing under reversal, cited from
  Kaminski and Zeitlin, is not formalized.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Example 3 and Section 4.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal

/-! ### The guard `x ≠ y` on the input and the guessed atom -/

section Guards

variable {Sig : ℕ → Type*} {Atom : Type*} {M : RelStructure Sig Atom}

/-- The guard `x ≠ y` for one register: the input atom differs from the guessed atom. -/
def guessNeInputGuard (Sig : ℕ → Type*) : QFFormula Sig 2 :=
  .neg (.eq none (some (Fin.last 1)))

theorem evalPartial_guessNeInputGuard {a : Fin 1 → Option Atom} {x y : Atom} :
    QFFormula.evalPartial M (QFFormula.guessVal a y) x (guessNeInputGuard Sig) ↔ x ≠ y := by
  simp [QFFormula.evalPartial, QFFormula.evalTotal, QFFormula.evalVar, guessNeInputGuard,
    QFFormula.usedRegs, QFFormula.guessVal_one]

end Guards

/-! ### The automaton -/

/-- Control states of the guessing automaton for Example 3. -/
inductive LastFreshState
  /-- Nothing has been read yet. -/
  | start
  /-- A guessed atom is stored; it has not been read yet. -/
  | wait
  /-- The last letter has been read; no further letter is allowed. -/
  | fin
  deriving DecidableEq

/-- Encoding of the control states as `Fin 3`. -/
def LastFreshState.toFin : LastFreshState → Fin 3
  | .start => 0
  | .wait => 1
  | .fin => 2

instance : Finite LastFreshState :=
  Finite.of_injective LastFreshState.toFin (by
    intro x y h
    cases x <;> cases y <;> first | rfl | exact absurd h (by decide))

section Automaton

variable {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom) (S : Type*) [Finite S]

/-- The one-register automaton with guessing for Example 3. -/
def lastFreshGNRA : GuessingAutomaton M S LastFreshState 1 where
  init := {.start}
  accept := {.start, .fin}
  rules := ⋃ s : S,
    {⟨.start, s, .top, none, none, .fin⟩, ⟨.start, s, guessNeInputGuard Sig, none, some 0, .wait⟩,
      ⟨.wait, s, (regNeGuard Sig).liftRegs, none, none, .wait⟩,
      ⟨.wait, s, (regEqGuard Sig).liftRegs, none, none, .fin⟩}
  rules_finite := Set.finite_iUnion fun _ =>
    (((Set.finite_singleton _).insert _).insert _).insert _

variable {M S}

theorem mem_lastFreshGNRA_rules {t : GuessingRule LastFreshState S Sig 1} :
    t ∈ (lastFreshGNRA M S).rules ↔ ∃ s : S,
      t = ⟨.start, s, .top, none, none, .fin⟩ ∨
        t = ⟨.start, s, guessNeInputGuard Sig, none, some 0, .wait⟩ ∨
        t = ⟨.wait, s, (regNeGuard Sig).liftRegs, none, none, .wait⟩ ∨
        t = ⟨.wait, s, (regEqGuard Sig).liftRegs, none, none, .fin⟩ := by
  simp [lastFreshGNRA]

/-! #### The four kinds of steps -/

/-- From `start`, read a letter and stop. -/
theorem lastFreshGNRA_step_start_fin (regs : Fin 1 → Option Atom) (p : S × Atom) :
    (lastFreshGNRA M S).Step ⟨.start, regs⟩ p ⟨.fin, regs⟩ :=
  ⟨_, mem_lastFreshGNRA_rules.mpr ⟨p.1, Or.inl rfl⟩, rfl, rfl, rfl, p.2,
    QFFormula.evalPartial_top _ _, rfl⟩

/-- From `start`, read a letter `x` and guess the last letter `y ≠ x`. -/
theorem lastFreshGNRA_step_start_guess (regs : Fin 1 → Option Atom) (p : S × Atom) {y : Atom}
    (hy : p.2 ≠ y) :
    (lastFreshGNRA M S).Step ⟨.start, regs⟩ p ⟨.wait, fun _ => some y⟩ :=
  ⟨_, mem_lastFreshGNRA_rules.mpr ⟨p.1, Or.inr (Or.inl rfl)⟩, rfl, rfl, rfl, y,
    evalPartial_guessNeInputGuard.mpr hy, (update_some_zero _ _).symm⟩

/-- In `wait`, read a letter other than the guessed one. -/
theorem lastFreshGNRA_step_wait_ne {b : Atom} (p : S × Atom) (hp : p.2 ≠ b) :
    (lastFreshGNRA M S).Step ⟨.wait, fun _ => some b⟩ p ⟨.wait, fun _ => some b⟩ :=
  ⟨_, mem_lastFreshGNRA_rules.mpr ⟨p.1, Or.inr (Or.inr (Or.inl rfl))⟩, rfl, rfl, rfl, b,
    (QFFormula.evalPartial_liftRegs M _ b p.2 _).mpr (evalPartial_regNeGuard.mpr hp), rfl⟩

/-- In `wait`, read the guessed letter and stop. -/
theorem lastFreshGNRA_step_wait_eq {b : Atom} (p : S × Atom) (hp : p.2 = b) :
    (lastFreshGNRA M S).Step ⟨.wait, fun _ => some b⟩ p ⟨.fin, fun _ => some b⟩ :=
  ⟨_, mem_lastFreshGNRA_rules.mpr ⟨p.1, Or.inr (Or.inr (Or.inr rfl))⟩, rfl, rfl, rfl, b,
    (QFFormula.evalPartial_liftRegs M _ b p.2 _).mpr (evalPartial_regEqGuard.mpr hp), rfl⟩

/-! #### Runs -/

/-- No letter can be read in `fin`. -/
theorem lastFreshGNRA_run_fin {regs : Fin 1 → Option Atom} {w : List (S × Atom)}
    {c : Config LastFreshState Atom 1} (h : (lastFreshGNRA M S).Run ⟨.fin, regs⟩ w c) :
    w = [] ∧ c = ⟨.fin, regs⟩ := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hs _ =>
    obtain ⟨t, ht, hsrc, -⟩ := hs
    obtain ⟨s, rfl | rfl | rfl | rfl⟩ := mem_lastFreshGNRA_rules.mp ht <;> cases hsrc

/-- From `wait` with guessed atom `b`, a word is accepted iff it ends with `b` and `b` does not
occur before its last letter. -/
theorem lastFreshGNRA_wait_iff (b : Atom) (w : List (S × Atom)) :
    (∃ c, (lastFreshGNRA M S).Run ⟨.wait, fun _ => some b⟩ w c ∧
        c.state ∈ (lastFreshGNRA M S).accept) ↔
      ∃ t q, w = t ++ [q] ∧ q.2 = b ∧ b ∉ t.map Prod.snd := by
  induction w with
  | nil =>
    constructor
    · rintro ⟨c, hr, hc⟩
      cases hr
      simp [lastFreshGNRA] at hc
    · rintro ⟨t, q, h, -⟩
      simp at h
  | cons p u ih =>
    constructor
    · rintro ⟨c, hr, hc⟩
      cases hr with
      | @cons _ c₁ _ _ _ hs hr =>
        obtain ⟨t, ht, hsrc, -, hdst, y, hg, hregs⟩ := hs
        obtain ⟨s, rfl | rfl | rfl | rfl⟩ := mem_lastFreshGNRA_rules.mp ht
        · cases hsrc
        · cases hsrc
        · have hne : p.2 ≠ b := evalPartial_regNeGuard.mp
            ((QFFormula.evalPartial_liftRegs M _ y p.2 _).mp hg)
          have hc₁ : c₁ = ⟨.wait, fun _ => some b⟩ := Config.ext hdst.symm hregs
          subst hc₁
          obtain ⟨t, q, rfl, hq, hb⟩ := ih.mp ⟨c, hr, hc⟩
          refine ⟨p :: t, q, rfl, hq, ?_⟩
          simp only [List.map_cons, List.mem_cons, not_or]
          exact ⟨Ne.symm hne, hb⟩
        · have heq : p.2 = b := evalPartial_regEqGuard.mp
            ((QFFormula.evalPartial_liftRegs M _ y p.2 _).mp hg)
          have hc₁ : c₁ = ⟨.fin, fun _ => some b⟩ := Config.ext hdst.symm hregs
          subst hc₁
          obtain ⟨rfl, -⟩ := lastFreshGNRA_run_fin hr
          exact ⟨[], p, rfl, heq, by simp⟩
    · rintro ⟨t, q, h, hq, hb⟩
      cases t with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact ⟨_, .cons (lastFreshGNRA_step_wait_eq _ hq) (.nil _), by simp [lastFreshGNRA]⟩
      | cons p' t =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        simp only [List.map_cons, List.mem_cons, not_or] at hb
        obtain ⟨c, hr, hc⟩ := ih.mpr ⟨t, q, rfl, hq, hb.2⟩
        exact ⟨c, .cons (lastFreshGNRA_step_wait_ne _ (Ne.symm hb.1)) hr, hc⟩

omit [Finite S] in
/-- A nonempty word lies in Example 3 iff it has one letter, or its last atom differs from its
first atom and does not occur in between. -/
theorem cons_mem_compl_lastRepeated_iff {p : S × Atom} {u : List (S × Atom)} :
    p :: u ∈ (lastRepeated : Language (S × Atom))ᶜ ↔
      u = [] ∨ ∃ t q, u = t ++ [q] ∧ p.2 ≠ q.2 ∧ q.2 ∉ t.map Prod.snd := by
  rw [mem_compl_lastRepeated_iff]
  constructor
  · rintro (h | ⟨t, q, h, hq⟩)
    · cases h
    · cases t with
      | nil =>
        obtain ⟨-, rfl⟩ := List.cons.inj h
        exact Or.inl rfl
      | cons p' t =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        simp only [List.map_cons, List.mem_cons, not_or] at hq
        exact Or.inr ⟨t, q, rfl, Ne.symm hq.1, hq.2⟩
  · rintro (rfl | ⟨t, q, rfl, hpq, hq⟩)
    · exact Or.inr ⟨[], p, rfl, by simp⟩
    · refine Or.inr ⟨p :: t, q, rfl, ?_⟩
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨Ne.symm hpq, hq⟩

/-- **Example 3**: the automaton `lastFreshGNRA` with guessing recognizes exactly the complement
of Example 2. -/
theorem lastFreshGNRA_language :
    (lastFreshGNRA M S).language = (lastRepeated : Language (S × Atom))ᶜ := by
  ext w
  rw [GuessingAutomaton.mem_language_iff]
  cases w with
  | nil =>
    refine ⟨fun _ => nil_notMem_lastRepeated, fun _ => ⟨.start, rfl, _, .nil _, by
      simp [lastFreshGNRA, Config.init]⟩⟩
  | cons p u =>
    rw [cons_mem_compl_lastRepeated_iff]
    constructor
    · rintro ⟨q₀, hq₀, c, hr, hc⟩
      change q₀ = .start at hq₀
      subst hq₀
      cases hr with
      | @cons _ c₁ _ _ _ hs hr =>
        obtain ⟨t, ht, hsrc, -, hdst, y, hg, hregs⟩ := hs
        obtain ⟨s, rfl | rfl | rfl | rfl⟩ := mem_lastFreshGNRA_rules.mp ht
        · have hc₁ : c₁ = ⟨.fin, fun _ => none⟩ := Config.ext hdst.symm hregs
          subst hc₁
          exact Or.inl (lastFreshGNRA_run_fin hr).1
        · have hy : p.2 ≠ y := evalPartial_guessNeInputGuard.mp hg
          have hc₁ : c₁ = ⟨.wait, fun _ => some y⟩ :=
            Config.ext hdst.symm (hregs.trans (update_some_zero _ _))
          subst hc₁
          obtain ⟨t, q, rfl, hq, hb⟩ := (lastFreshGNRA_wait_iff y u).mp ⟨c, hr, hc⟩
          subst hq
          exact Or.inr ⟨t, q, rfl, hy, hb⟩
        · cases hsrc
        · cases hsrc
    · rintro (rfl | ⟨t, q, rfl, hpq, hq⟩)
      · exact ⟨.start, rfl, _, .cons (lastFreshGNRA_step_start_fin _ _) (.nil _), by
          simp [lastFreshGNRA]⟩
      · obtain ⟨c, hr, hc⟩ := (lastFreshGNRA_wait_iff (M := M) q.2 (t ++ [q])).mpr
          ⟨t, q, rfl, rfl, hq⟩
        exact ⟨.start, rfl, c, .cons (lastFreshGNRA_step_start_guess _ _ hpq) hr, hc⟩

/-- **Example 3**: the complement of Example 2 is recognized by a one-register automaton with
guessing, over every relational structure. -/
theorem isOneGuessingNRARecognizable_compl_lastRepeated :
    IsOneGuessingNRARecognizable M (lastRepeated : Language (S × Atom))ᶜ :=
  ⟨LastFreshState, inferInstance, lastFreshGNRA M S, lastFreshGNRA_language⟩

theorem isGuessingNRARecognizable_compl_lastRepeated :
    IsGuessingNRARecognizable M (lastRepeated : Language (S × Atom))ᶜ :=
  isOneGuessingNRARecognizable_compl_lastRepeated.toGuessingNRA

/-- Example 2 itself is recognized by a one-register automaton with guessing (one that never
guesses). -/
theorem isOneGuessingNRARecognizable_lastRepeated :
    IsOneGuessingNRARecognizable M (lastRepeated : Language (S × Atom)) :=
  isOneNRARecognizable_lastRepeated.toGuessing

end Automaton

/-! ### Consequences over equality atoms -/

section EqualityAtoms

variable {Atom S : Type*}

/-- **Example 3**: over equality atoms (infinitely many atoms, a finite nonempty label alphabet),
the complement of Example 2 is recognized by a register automaton with guessing but by no register
automaton without guessing. -/
theorem isGuessingNRARecognizable_compl_lastRepeated_and_not_isNRARecognizable [Infinite Atom]
    [Finite S] [Nonempty S] :
    IsGuessingNRARecognizable (eqStructure Atom) (lastRepeated : Language (S × Atom))ᶜ ∧
      ¬IsNRARecognizable (eqStructure Atom) (lastRepeated : Language (S × Atom))ᶜ :=
  ⟨isGuessingNRARecognizable_compl_lastRepeated, not_isNRARecognizable_compl_lastRepeated⟩

/-- **Section 4** (Klin, Lasota, and Toruńczyk, FoSSaCS 2021): Theorem 1 fails with guessing.
Over equality atoms, Example 2 and its complement are both recognized by one-register automata
with guessing, but neither is recognized by a deterministic register automaton. -/
theorem not_isDRARecognizable_of_guessing_and_coGuessing [Infinite Atom] [Finite S]
    [Nonempty S] :
    IsOneGuessingNRARecognizable (eqStructure Atom) (lastRepeated : Language (S × Atom)) ∧
      IsOneGuessingNRARecognizable (eqStructure Atom) (lastRepeated : Language (S × Atom))ᶜ ∧
      ¬IsDRARecognizable (eqStructure Atom) (lastRepeated : Language (S × Atom)) ∧
      ¬IsDRARecognizable (eqStructure Atom) (lastRepeated : Language (S × Atom))ᶜ := by
  refine ⟨isOneGuessingNRARecognizable_lastRepeated,
    isOneGuessingNRARecognizable_compl_lastRepeated, not_isDRARecognizable_lastRepeated,
    fun h => not_isDRARecognizable_lastRepeated (Atom := Atom) (S := S) ?_⟩
  simpa using h.compl

/-- **Section 4**: the statement of Theorem 1 with automata with guessing in both hypotheses is
false over equality atoms. -/
theorem not_forall_guessing_and_coGuessing_imp_dra [Infinite Atom] [Finite S] [Nonempty S] :
    ¬∀ L : Language (S × Atom), IsGuessingNRARecognizable (eqStructure Atom) L →
      IsGuessingNRARecognizable (eqStructure Atom) Lᶜ → IsDRARecognizable (eqStructure Atom) L :=
  fun h => by
    obtain ⟨h₁, h₂, h₃, -⟩ :=
      not_isDRARecognizable_of_guessing_and_coGuessing (Atom := Atom) (S := S)
    exact h₃ (h _ h₁.toGuessingNRA h₂.toGuessingNRA)

/-- The reversal of Example 3 is recognized by a register automaton with guessing, over every
relational structure (finite label alphabet). -/
theorem isGuessingNRARecognizable_reverse_compl_lastRepeated {Sig : ℕ → Type*}
    {M : RelStructure Sig Atom} [Finite S] :
    IsGuessingNRARecognizable M (lastRepeated : Language (S × Atom))ᶜ.reverse :=
  isDRARecognizable_reverse_compl_lastRepeated.toNRA.toGuessing

end EqualityAtoms

end Cslib.Automata.Register
