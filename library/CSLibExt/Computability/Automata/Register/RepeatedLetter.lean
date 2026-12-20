/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.Determinization
public import Mathlib.Data.Set.Finite.Lattice

import CSLibExt.Computability.Automata.Register.EffectiveSynthesisDecide

/-!
# Repeated-letter examples for register automata

This module formalizes Examples 1–3 of Section 3 of Klin, Lasota, and Toruńczyk (FoSSaCS 2021).
The labels in `S` are carried along but ignored by the languages; the paper takes `S` to be a
singleton.

* **Example 1** (`firstRepeated`): words whose first atom occurs again at a later position. It is
  recognized by a deterministic automaton with one register and three states
  (`firstRepeatedDRA`).
* **Example 2** (`lastRepeated`): words whose last atom occurs at an earlier position. It is the
  reversal of Example 1 (`lastRepeated_eq_reverse_firstRepeated`) and is recognized by a
  nondeterministic automaton with one register and three states (`lastRepeatedNRA`), but by no
  deterministic register automaton over equality atoms (`not_isDRARecognizable_lastRepeated`).
* **Example 3** (`lastRepeatedᶜ`): the complement of Example 2. Over equality atoms it is not
  recognized by any nondeterministic register automaton without guessing
  (`not_isNRARecognizable_compl_lastRepeated`, using Theorem 1), while its reversal is
  deterministically recognizable (`isDRARecognizable_reverse_compl_lastRepeated`).

The negative result for Example 2 is proved directly: a deterministic automaton with `r`
registers that has read `r + 1` distinct atoms has forgotten one of them, and an automorphism
fixing the stored atoms moves that atom without changing the configuration. The general criterion
`not_isDRARecognizable_lastRepeated_of_forget` is stated for an arbitrary relational structure so
that it also applies to ordered atoms.

Register automata with guessing are not formalized here, so the statements of Example 3 about
guessing are not covered.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Section 3 (Examples 1–3) and Section 4.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal
open scoped Pointwise

/-! ### The languages -/

section Languages

variable {S Atom : Type*}

/-- **Words whose first atom repeats.** The data words whose first atom occurs again at some later
position.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §3, Example 1, for equality atoms and a
singleton label alphabet; carrying an arbitrary label type `S` is derived here. -/
def firstRepeated : Language (S × Atom) :=
  {w | ∃ p t, w = p :: t ∧ p.2 ∈ t.map Prod.snd}

/-- **Words whose last atom repeats.** The data words whose last atom occurs at some earlier
position.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §3, Example 2, for equality atoms and a
singleton label alphabet; carrying an arbitrary label type `S` is derived here. -/
def lastRepeated : Language (S × Atom) :=
  {w | ∃ t q, w = t ++ [q] ∧ q.2 ∈ t.map Prod.snd}

theorem mem_firstRepeated {w : List (S × Atom)} :
    w ∈ (firstRepeated : Language (S × Atom)) ↔ ∃ p t, w = p :: t ∧ p.2 ∈ t.map Prod.snd :=
  Iff.rfl

theorem mem_lastRepeated {w : List (S × Atom)} :
    w ∈ (lastRepeated : Language (S × Atom)) ↔ ∃ t q, w = t ++ [q] ∧ q.2 ∈ t.map Prod.snd :=
  Iff.rfl

@[simp]
theorem nil_notMem_firstRepeated : ([] : List (S × Atom)) ∉ (firstRepeated : Language _) := by
  rintro ⟨p, t, h, -⟩
  cases h

@[simp]
theorem nil_notMem_lastRepeated : ([] : List (S × Atom)) ∉ (lastRepeated : Language _) := by
  rintro ⟨t, q, h, -⟩
  cases t <;> cases h

@[simp]
theorem cons_mem_firstRepeated {p : S × Atom} {t : List (S × Atom)} :
    p :: t ∈ (firstRepeated : Language (S × Atom)) ↔ p.2 ∈ t.map Prod.snd := by
  constructor
  · rintro ⟨p', t', h, hp⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact hp
  · exact fun h => ⟨p, t, rfl, h⟩

@[simp]
theorem append_singleton_mem_lastRepeated {t : List (S × Atom)} {q : S × Atom} :
    t ++ [q] ∈ (lastRepeated : Language (S × Atom)) ↔ q.2 ∈ t.map Prod.snd := by
  constructor
  · rintro ⟨t', q', h, hq⟩
    obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp h
    exact hq
  · exact fun h => ⟨t, q, rfl, h⟩

/-- Example 2 is the reversal of Example 1. -/
theorem lastRepeated_eq_reverse_firstRepeated :
    (lastRepeated : Language (S × Atom)) = (firstRepeated : Language (S × Atom)).reverse := by
  ext w
  change w ∈ lastRepeated ↔ w.reverse ∈ firstRepeated
  constructor
  · rintro ⟨t, q, rfl, hq⟩
    simpa using hq
  · rintro ⟨p, t, h, hp⟩
    have hw : w = t.reverse ++ [p] := by
      simpa using congrArg List.reverse h
    subst hw
    simpa using hp

/-- Given at least one label and two distinct atoms, the first-repetition and last-repetition
languages are different. -/
theorem firstRepeated_ne_lastRepeated (s : S) {a b : Atom} (hab : a ≠ b) :
    (firstRepeated : Language (S × Atom)) ≠ lastRepeated := by
  intro h
  have hmem : [(s, a), (s, a), (s, b)] ∈ (firstRepeated : Language (S × Atom)) := by simp
  rw [h] at hmem
  have hw : [(s, a), (s, a), (s, b)] = [(s, a), (s, a)] ++ [(s, b)] := rfl
  rw [hw, append_singleton_mem_lastRepeated] at hmem
  simp [hab.symm] at hmem

end Languages

/-! ### Guards and register bookkeeping for one-register automata -/

section Guards

variable {Sig : ℕ → Type*} {Atom : Type*} {M : RelStructure Sig Atom}

/-- The guard `x = x₁`: the current atom equals the content of the only register. -/
def regEqGuard (Sig : ℕ → Type*) : QFFormula Sig 1 :=
  .eq none (some 0)

/-- The guard `x ≠ x₁`. -/
def regNeGuard (Sig : ℕ → Type*) : QFFormula Sig 1 :=
  .neg (regEqGuard Sig)

theorem QFFormula.evalPartial_top {r : ℕ} (a : Fin r → Option Atom) (x : Atom) :
    QFFormula.evalPartial M a x .top :=
  ⟨fun _ h => absurd h (Finset.notMem_empty _), trivial⟩

theorem evalPartial_regEqGuard {b x : Atom} :
    QFFormula.evalPartial M (fun _ => some b) x (regEqGuard Sig) ↔ x = b := by
  simp [QFFormula.evalPartial, QFFormula.evalTotal, QFFormula.evalVar, regEqGuard]

theorem evalPartial_regNeGuard {b x : Atom} :
    QFFormula.evalPartial M (fun _ => some b) x (regNeGuard Sig) ↔ x ≠ b := by
  simp [QFFormula.evalPartial, QFFormula.evalTotal, QFFormula.evalVar, regEqGuard, regNeGuard,
    QFFormula.usedRegs]

theorem update_some_zero (a : Fin 1 → Option Atom) (x : Atom) :
    Config.update a (some 0) x = fun _ => some x := by
  funext i
  rw [Subsingleton.elim i 0]
  simp [Config.update]

end Guards

/-! ### Example 1: a one-register deterministic automaton -/

section Example1

/-- The first-repetition states are `start`, `wait` and `found`. -/
inductive FirstRepeatedState
  /-- Nothing has been read yet. -/
  | start
  /-- The first atom is stored and has not reappeared yet. -/
  | wait
  /-- The first atom has reappeared. -/
  | found
  deriving DecidableEq

/-- Encode `start`, `wait`, `found` as `0`, `1`, `2` respectively. -/
def FirstRepeatedState.toFin : FirstRepeatedState → Fin 3
  | .start => 0
  | .wait => 1
  | .found => 2

instance : Finite FirstRepeatedState :=
  Finite.of_injective FirstRepeatedState.toFin (by
    intro x y h
    cases x <;> cases y <;> first | rfl | exact absurd h (by decide))

variable {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom) (S : Type*) [Finite S]

/-- The automaton of Example 1: store the first atom, wait until it is read again, then accept
forever. Its guards only use equality, so it is defined over every relational structure. -/
def firstRepeatedDRA : RegisterAutomaton M S FirstRepeatedState 1 where
  init := {.start}
  accept := {.found}
  rules := ⋃ s : S,
    {⟨.start, s, .top, some 0, .wait⟩, ⟨.wait, s, regNeGuard Sig, none, .wait⟩,
      ⟨.wait, s, regEqGuard Sig, none, .found⟩, ⟨.found, s, .top, none, .found⟩}
  rules_finite := Set.finite_iUnion fun _ =>
    (((Set.finite_singleton _).insert _).insert _).insert _

variable {M S}

theorem mem_firstRepeatedDRA_rules {t : TransitionRule FirstRepeatedState S Sig 1} :
    t ∈ (firstRepeatedDRA M S).rules ↔ ∃ s : S,
      t = ⟨.start, s, .top, some 0, .wait⟩ ∨ t = ⟨.wait, s, regNeGuard Sig, none, .wait⟩ ∨
        t = ⟨.wait, s, regEqGuard Sig, none, .found⟩ ∨ t = ⟨.found, s, .top, none, .found⟩ := by
  simp [firstRepeatedDRA]

/-- From the accepting state, every word can be read while staying accepting. -/
theorem firstRepeatedDRA_found_total (regs : Fin 1 → Option Atom) (w : List (S × Atom)) :
    ∃ c, (firstRepeatedDRA M S).Run ⟨.found, regs⟩ w c ∧ c.state = .found := by
  induction w with
  | nil => exact ⟨_, .nil _, rfl⟩
  | cons p w ih =>
    obtain ⟨c, hr, hc⟩ := ih
    exact ⟨c, .cons ⟨_, mem_firstRepeatedDRA_rules.mpr ⟨p.1, Or.inr (Or.inr (Or.inr rfl))⟩,
      rfl, rfl, rfl, QFFormula.evalPartial_top _ _, rfl⟩ hr, hc⟩

/-- From the waiting state with stored atom `b`, a word leads to acceptance iff it contains
`b`. -/
theorem firstRepeatedDRA_wait_iff (b : Atom) (w : List (S × Atom)) :
    (∃ c, (firstRepeatedDRA M S).Run ⟨.wait, fun _ => some b⟩ w c ∧ c.state = .found) ↔
      b ∈ w.map Prod.snd := by
  induction w with
  | nil =>
    constructor
    · rintro ⟨c, hr, hc⟩
      cases hr
      cases hc
    · intro h
      simp at h
  | cons p w ih =>
    constructor
    · rintro ⟨c, hr, hc⟩
      cases hr with
      | cons hs hr =>
        obtain ⟨t, ht, hsrc, -, hdst, hg, hregs⟩ := hs
        obtain ⟨s, rfl | rfl | rfl | rfl⟩ := mem_firstRepeatedDRA_rules.mp ht
        · cases hsrc
        · have hne := evalPartial_regNeGuard.mp hg
          rename_i c₁
          have hc₁ : c₁ = ⟨.wait, fun _ => some b⟩ := Config.ext hdst.symm hregs
          subst hc₁
          exact List.mem_cons_of_mem _ (ih.mp ⟨c, hr, hc⟩)
        · have heq := evalPartial_regEqGuard.mp hg
          simp [heq]
        · cases hsrc
    · intro h
      by_cases hp : p.2 = b
      · obtain ⟨c, hr, hc⟩ := firstRepeatedDRA_found_total (M := M) (fun _ => some b) w
        exact ⟨c, .cons (c₁ := ⟨.found, fun _ => some b⟩)
          ⟨_, mem_firstRepeatedDRA_rules.mpr ⟨p.1, Or.inr (Or.inr (Or.inl rfl))⟩,
          rfl, rfl, rfl, evalPartial_regEqGuard.mpr hp, rfl⟩ hr, hc⟩
      · have hw : b ∈ w.map Prod.snd := by
          simp only [List.map_cons, List.mem_cons] at h
          exact h.resolve_left (Ne.symm hp)
        obtain ⟨c, hr, hc⟩ := ih.mpr hw
        exact ⟨c, .cons ⟨_, mem_firstRepeatedDRA_rules.mpr ⟨p.1, Or.inr (Or.inl rfl)⟩,
          rfl, rfl, rfl, evalPartial_regNeGuard.mpr hp, rfl⟩ hr, hc⟩

/-- **Language of the first-repetition automaton.** Over every relational structure and every finite
label alphabet, the one-register deterministic automaton `firstRepeatedDRA` recognizes
`firstRepeated`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §3, Example 1, for equality atoms and a
singleton label alphabet. The extension to arbitrary relational structures and finite label
alphabets is derived here. -/
theorem firstRepeatedDRA_language :
    (firstRepeatedDRA M S).language = (firstRepeated : Language (S × Atom)) := by
  ext w
  rw [RegisterAutomaton.mem_language_iff]
  constructor
  · rintro ⟨q₀, hq₀, c, hr, hc⟩
    change q₀ = .start at hq₀
    subst hq₀
    change c.state = .found at hc
    cases hr with
    | nil => cases hc
    | @cons _ c₁ _ p t hs hr =>
      obtain ⟨t', ht, hsrc, -, hdst, -, hregs⟩ := hs
      obtain ⟨s, rfl | rfl | rfl | rfl⟩ := mem_firstRepeatedDRA_rules.mp ht
      · have hc₁ : c₁ = ⟨.wait, fun _ => some p.2⟩ :=
          Config.ext hdst.symm (hregs.trans (update_some_zero _ _))
        subst hc₁
        exact cons_mem_firstRepeated.mpr ((firstRepeatedDRA_wait_iff p.2 t).mp ⟨c, hr, hc⟩)
      all_goals cases hsrc
  · intro hw
    obtain ⟨p, t, rfl, hp⟩ := hw
    obtain ⟨c, hr, hc⟩ := (firstRepeatedDRA_wait_iff (M := M) p.2 t).mpr hp
    refine ⟨.start, rfl, c, .cons ⟨_, mem_firstRepeatedDRA_rules.mpr ⟨p.1, Or.inl rfl⟩,
      rfl, rfl, rfl, QFFormula.evalPartial_top _ _, ?_⟩ hr, hc⟩
    exact (update_some_zero _ _).symm

/-- The automaton of Example 1 is deterministic. -/
theorem firstRepeatedDRA_isDeterministic : (firstRepeatedDRA M S).IsDeterministic := by
  refine ⟨⟨.start, rfl, fun _ h => h⟩, ?_⟩
  intro t₁ ht₁ t₂ ht₂ hsrc _ hsat
  obtain ⟨s₁, rfl | rfl | rfl | rfl⟩ := mem_firstRepeatedDRA_rules.mp ht₁ <;>
    obtain ⟨s₂, rfl | rfl | rfl | rfl⟩ := mem_firstRepeatedDRA_rules.mp ht₂
  all_goals first
    | exact ⟨rfl, rfl⟩
    | (cases hsrc; done)
    | (obtain ⟨reg, x, h⟩ := hsat
       simp [QFFormula.evalTotal, regEqGuard, regNeGuard] at h)

/-- **First repetition is deterministically recognizable.** For finite labels, first repetition is
deterministically recognizable over every relational structure.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §3, Example 1, for equality atoms and a
singleton label alphabet. The generalization to arbitrary structures and finite labels is derived
here. -/
theorem isDRARecognizable_firstRepeated :
    IsDRARecognizable M (firstRepeated : Language (S × Atom)) :=
  firstRepeatedDRA_language (M := M) (S := S) ▸
    isDRARecognizable_of_finite Nat.zero_lt_one _ firstRepeatedDRA_isDeterministic

end Example1

/-! ### Example 2: a one-register nondeterministic automaton -/

section Example2

/-- The last-repetition states are `idle`, `wait` and `done`. -/
inductive LastRepeatedState
  /-- No atom has been stored yet. -/
  | idle
  /-- An atom is stored. It was just chosen, or the most recent subsequent input differs from it. -/
  | wait
  /-- An atom is stored and the last atom read equals it. -/
  | done
  deriving DecidableEq

/-- Encode `idle`, `wait`, `done` as `0`, `1`, `2` respectively. -/
def LastRepeatedState.toFin : LastRepeatedState → Fin 3
  | .idle => 0
  | .wait => 1
  | .done => 2

instance : Finite LastRepeatedState :=
  Finite.of_injective LastRepeatedState.toFin (by
    intro x y h
    cases x <;> cases y <;> first | rfl | exact absurd h (by decide))

variable {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom) (S : Type*) [Finite S]

/-- The automaton of Example 2: guess a position, store its atom, and then track whether the
last atom read equals the stored one. Its guards only use equality, so it is defined over every
relational structure. -/
def lastRepeatedNRA : RegisterAutomaton M S LastRepeatedState 1 where
  init := {.idle}
  accept := {.done}
  rules := ⋃ s : S,
    {⟨.idle, s, .top, none, .idle⟩, ⟨.idle, s, .top, some 0, .wait⟩,
      ⟨.wait, s, regNeGuard Sig, none, .wait⟩, ⟨.wait, s, regEqGuard Sig, none, .done⟩,
      ⟨.done, s, regEqGuard Sig, none, .done⟩, ⟨.done, s, regNeGuard Sig, none, .wait⟩}
  rules_finite := Set.finite_iUnion fun _ =>
    (((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert _

variable {M S}

theorem mem_lastRepeatedNRA_rules {t : TransitionRule LastRepeatedState S Sig 1} :
    t ∈ (lastRepeatedNRA M S).rules ↔ ∃ s : S,
      t = ⟨.idle, s, .top, none, .idle⟩ ∨ t = ⟨.idle, s, .top, some 0, .wait⟩ ∨
        t = ⟨.wait, s, regNeGuard Sig, none, .wait⟩ ∨
        t = ⟨.wait, s, regEqGuard Sig, none, .done⟩ ∨
        t = ⟨.done, s, regEqGuard Sig, none, .done⟩ ∨
        t = ⟨.done, s, regNeGuard Sig, none, .wait⟩ := by
  simp [lastRepeatedNRA]

/-- The idle state can loop on every word. -/
theorem lastRepeatedNRA_idle_run (w : List (S × Atom)) :
    (lastRepeatedNRA M S).Run (Config.init .idle) w (Config.init .idle) := by
  induction w with
  | nil => exact .nil _
  | cons p w ih =>
    exact .cons ⟨_, mem_lastRepeatedNRA_rules.mpr ⟨p.1, Or.inl rfl⟩, rfl, rfl, rfl,
      QFFormula.evalPartial_top _ _, rfl⟩ ih

/-- Once an atom `b` is stored, every word can be read, ending in a tracking state that still
stores `b`. -/
theorem lastRepeatedNRA_track_total (b : Atom) (w : List (S × Atom)) {st : LastRepeatedState}
    (hst : st ≠ .idle) :
    ∃ c, (lastRepeatedNRA M S).Run ⟨st, fun _ => some b⟩ w c ∧ c.state ≠ .idle ∧
      c.regs = fun _ => some b := by
  induction w generalizing st with
  | nil => exact ⟨_, .nil _, hst, rfl⟩
  | cons p w ih =>
    have hnext : ∃ st', st' ≠ .idle ∧
        (lastRepeatedNRA M S).Step ⟨st, fun _ => some b⟩ p ⟨st', fun _ => some b⟩ := by
      by_cases hp : p.2 = b
      · refine ⟨.done, by decide, ?_⟩
        cases st with
        | idle => exact absurd rfl hst
        | wait =>
          exact ⟨_, mem_lastRepeatedNRA_rules.mpr ⟨p.1, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩,
            rfl, rfl, rfl, evalPartial_regEqGuard.mpr hp, rfl⟩
        | done =>
          exact ⟨_, mem_lastRepeatedNRA_rules.mpr
            ⟨p.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩,
            rfl, rfl, rfl, evalPartial_regEqGuard.mpr hp, rfl⟩
      · refine ⟨.wait, by decide, ?_⟩
        cases st with
        | idle => exact absurd rfl hst
        | wait =>
          exact ⟨_, mem_lastRepeatedNRA_rules.mpr ⟨p.1, Or.inr (Or.inr (Or.inl rfl))⟩,
            rfl, rfl, rfl, evalPartial_regNeGuard.mpr hp, rfl⟩
        | done =>
          exact ⟨_, mem_lastRepeatedNRA_rules.mpr
            ⟨p.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩,
            rfl, rfl, rfl, evalPartial_regNeGuard.mpr hp, rfl⟩
    obtain ⟨st', hst', hs⟩ := hnext
    obtain ⟨c, hr, hc⟩ := ih hst'
    exact ⟨c, .cons hs hr, hc⟩

/-- Invariant of the runs of `lastRepeatedNRA` from its initial configuration: either the control
state is `idle`, or the stored atom occurs in the word read so far, and in the accepting state the
word read so far belongs to `lastRepeated`. -/
theorem lastRepeatedNRA_run_inv {w : List (S × Atom)} {c : Config LastRepeatedState Atom 1}
    (hr : (lastRepeatedNRA M S).Run (Config.init .idle) w c) :
    c.state = .idle ∨ ∃ b, c.regs = (fun _ => some b) ∧ b ∈ w.map Prod.snd ∧
      (c.state = .done → w ∈ (lastRepeated : Language (S × Atom))) := by
  induction w using List.reverseRecOn generalizing c with
  | nil =>
    cases hr
    exact Or.inl rfl
  | append_singleton w x ih =>
    obtain ⟨c₁, h₁, h₂⟩ := RegisterAutomaton.run_append_iff.mp hr
    cases h₂ with
    | cons hs hnil =>
      cases hnil
      obtain ⟨t, ht, hsrc, -, hdst, hg, hregs⟩ := hs
      have hmem : ∀ {b : Atom}, b ∈ w.map Prod.snd → b ∈ (w ++ [x]).map Prod.snd := fun h => by
        simp only [List.map_append, List.mem_append]
        exact Or.inl h
      obtain ⟨s, rfl | rfl | rfl | rfl | rfl | rfl⟩ := mem_lastRepeatedNRA_rules.mp ht
      · exact Or.inl hdst.symm
      · refine Or.inr ⟨x.2, hregs.trans (update_some_zero _ _), by simp, ?_⟩
        intro h
        rw [← hdst] at h
        cases h
      all_goals
        rcases ih h₁ with hidle | ⟨b, hb, hbw, -⟩
        · rw [← hsrc] at hidle
          cases hidle
      · refine Or.inr ⟨b, hregs.trans hb, hmem hbw, ?_⟩
        intro h
        rw [← hdst] at h
        cases h
      · rw [hb] at hg
        have hxb := evalPartial_regEqGuard.mp hg
        exact Or.inr ⟨b, hregs.trans hb, hmem hbw, fun _ =>
          append_singleton_mem_lastRepeated.mpr (hxb ▸ hbw)⟩
      · rw [hb] at hg
        have hxb := evalPartial_regEqGuard.mp hg
        exact Or.inr ⟨b, hregs.trans hb, hmem hbw, fun _ =>
          append_singleton_mem_lastRepeated.mpr (hxb ▸ hbw)⟩
      · refine Or.inr ⟨b, hregs.trans hb, hmem hbw, ?_⟩
        intro h
        rw [← hdst] at h
        cases h

/-- **Language of the last-repetition automaton.** Over every relational structure and every finite
label alphabet, the one-register nondeterministic automaton `lastRepeatedNRA` recognizes
`lastRepeated`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §3, Example 2, for equality atoms and a
singleton label alphabet. The extension to arbitrary relational structures and finite label
alphabets is derived here. -/
theorem lastRepeatedNRA_language :
    (lastRepeatedNRA M S).language = (lastRepeated : Language (S × Atom)) := by
  ext w
  rw [RegisterAutomaton.mem_language_iff]
  constructor
  · rintro ⟨q₀, hq₀, c, hr, hc⟩
    change q₀ = .idle at hq₀
    subst hq₀
    change c.state = .done at hc
    rcases lastRepeatedNRA_run_inv hr with hidle | ⟨b, -, -, hdone⟩
    · rw [hc] at hidle
      cases hidle
    · exact hdone hc
  · rintro ⟨t, q, rfl, hq⟩
    obtain ⟨x, hx, hxq⟩ := List.mem_map.mp hq
    obtain ⟨t₁, t₂, rfl⟩ := List.mem_iff_append.mp hx
    obtain ⟨c, hr, hcs, hcr⟩ := lastRepeatedNRA_track_total (M := M) (S := S) x.2 t₂
      (st := .wait) (by decide)
    have hstore : (lastRepeatedNRA M S).Step (Config.init .idle) x ⟨.wait, fun _ => some x.2⟩ :=
      ⟨_, mem_lastRepeatedNRA_rules.mpr ⟨x.1, Or.inr (Or.inl rfl)⟩, rfl, rfl, rfl,
        QFFormula.evalPartial_top _ _, (update_some_zero _ _).symm⟩
    have hlast : (lastRepeatedNRA M S).Step c q ⟨.done, fun _ => some x.2⟩ := by
      obtain ⟨st, regs⟩ := c
      change regs = _ at hcr
      subst hcr
      have hg : QFFormula.evalPartial M (fun _ => some x.2) q.2 (regEqGuard Sig) :=
        evalPartial_regEqGuard.mpr hxq.symm
      cases st with
      | idle => exact absurd rfl hcs
      | wait =>
        exact ⟨_, mem_lastRepeatedNRA_rules.mpr ⟨q.1, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩,
          rfl, rfl, rfl, hg, rfl⟩
      | done =>
        exact ⟨_, mem_lastRepeatedNRA_rules.mpr
          ⟨q.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩, rfl, rfl, rfl, hg, rfl⟩
    refine ⟨.idle, rfl, ⟨.done, fun _ => some x.2⟩, ?_, rfl⟩
    have hrun := (lastRepeatedNRA_idle_run (M := M) t₁).append
      (.cons hstore (hr.append (.cons hlast (.nil _))))
    simpa only [List.append_assoc, List.cons_append] using hrun

/-- **One register recognizes last repetition nondeterministically.** For finite labels,
`lastRepeated` is recognized by a one-register nondeterministic automaton over every relational
structure.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §3, Example 2, for equality atoms and a
singleton label alphabet. The generalization to arbitrary structures and finite labels is derived
here. -/
theorem isOneNRARecognizable_lastRepeated :
    IsOneNRARecognizable M (lastRepeated : Language (S × Atom)) :=
  ⟨LastRepeatedState, inferInstance, lastRepeatedNRA M S, lastRepeatedNRA_language⟩

theorem isNRARecognizable_lastRepeated :
    IsNRARecognizable M (lastRepeated : Language (S × Atom)) :=
  lastRepeatedNRA_language (M := M) (S := S) ▸
    isNRARecognizable_of_finite Nat.zero_lt_one (lastRepeatedNRA M S)

end Example2

/-! ### Example 2 is not deterministically recognizable -/

section NotDRA

variable {Sig : ℕ → Type*} {Atom S Q : Type*} {M : RelStructure Sig Atom} {r : ℕ}

theorem Config.update_eq_some {a : Fin r → Option Atom} {st : Option (Fin r)} {x y : Atom}
    {i : Fin r} (h : Config.update a st x i = some y) : y = x ∨ a i = some y := by
  cases st with
  | none => exact Or.inr h
  | some j =>
    by_cases hij : i = j
    · subst hij
      simp only [Config.update, Function.update_self, Option.some.injEq] at h
      exact Or.inl h.symm
    · simp only [Config.update, Function.update_of_ne hij] at h
      exact Or.inr h

/-- Without guessing, every atom stored along a run was read from the input or was already
stored. -/
theorem RegisterAutomaton.mem_atoms_of_run [DecidableEq Atom] {A : RegisterAutomaton M S Q r}
    {c c' : Config Q Atom r} {w : List (S × Atom)} (h : A.Run c w c') {y : Atom}
    (hy : y ∈ c'.atoms) : y ∈ c.atoms ∨ y ∈ w.map Prod.snd := by
  induction h with
  | nil => exact Or.inl hy
  | @cons c c₁ c₂ p w hs _ ih =>
    rcases ih hy with h₁ | h₁
    · obtain ⟨t, -, -, -, -, -, hregs⟩ := hs
      obtain ⟨i, hi⟩ := EffectiveSynthesis.Config.mem_atoms.mp h₁
      rw [hregs] at hi
      rcases Config.update_eq_some hi with rfl | h₂
      · exact Or.inr (by simp)
      · exact Or.inl (EffectiveSynthesis.Config.mem_atoms.mpr ⟨i, h₂⟩)
    · exact Or.inr (by simp [h₁])

/-- **Unbounded histories criterion.** Assume the label alphabet `S` is nonempty, and suppose that
for every `r` there is a list of atoms `w` such that for every set `F` of at most `r` atoms of `w`,
some atom `a` of `w` can be moved off `w` by an automorphism fixing `F` pointwise. Then
`lastRepeated` is not recognized by any deterministic register automaton. -/
theorem not_isDRARecognizable_lastRepeated_of_forget (s₀ : S)
    (h : ∀ r : ℕ, ∃ w : List Atom, ∀ F : Finset Atom, F.card ≤ r → (∀ x ∈ F, x ∈ w) →
      ∃ a ∈ w, ∃ π : RelAut M, (∀ x ∈ F, π • x = x) ∧ a ∉ w.map (π • ·)) :
    ¬IsDRARecognizable M (lastRepeated : Language (S × Atom)) := by
  classical
  rintro ⟨r, -, Q, _, A, hdet, hA⟩
  obtain ⟨w, hw⟩ := h r
  let lift : List Atom → List (S × Atom) := fun v => v.map fun a => (s₀, a)
  have hsnd : ∀ v, (lift v).map Prod.snd = v := fun v => by simp [lift]
  have hkey : ∀ v a, lift v ++ [(s₀, a)] ∈ A.language ↔ a ∈ v := fun v a => by
    rw [hA, append_singleton_mem_lastRepeated, hsnd]
  have hsplit : ∀ {v a}, lift v ++ [(s₀, a)] ∈ A.language →
      ∃ c ∈ A.reachable (lift v), ∃ c', A.Run c [(s₀, a)] c' ∧ c'.state ∈ A.accept := by
    intro v a hmem
    obtain ⟨q₀, hq₀, c', hr, hacc⟩ := (A.mem_language_iff _).mp hmem
    obtain ⟨c, h₁, h₂⟩ := RegisterAutomaton.run_append_iff.mp hr
    exact ⟨c, ⟨q₀, hq₀, h₁⟩, c', h₂, hacc⟩
  obtain ⟨a₀, ha₀, -⟩ := hw ∅ (by simp) (by simp)
  obtain ⟨c, hc, -⟩ := hsplit ((hkey w a₀).mpr ha₀)
  have hcw : ∀ x ∈ c.atoms, x ∈ w := by
    intro x hx
    obtain ⟨q₀, -, hr⟩ := hc
    rcases RegisterAutomaton.mem_atoms_of_run hr hx with h₀ | h₀
    · obtain ⟨i, hi⟩ := EffectiveSynthesis.Config.mem_atoms.mp h₀
      cases hi
    · rwa [hsnd] at h₀
  obtain ⟨a, ha, π, hπ, ha'⟩ := hw c.atoms c.card_atoms_le hcw
  obtain ⟨c₁, hc₁, c', hrun, hacc⟩ := hsplit ((hkey w a).mpr ha)
  have hc₁c : c₁ = c := RegisterAutomaton.reachable_subsingleton_of_isDeterministic hdet _ hc₁ hc
  subst hc₁c
  have hfix : π • c₁ = c₁ := by
    refine Config.ext rfl (funext fun i => ?_)
    change π • c₁.regs i = c₁.regs i
    cases hci : c₁.regs i with
    | none => rfl
    | some y =>
      rw [Option.smul_some, hπ y (EffectiveSynthesis.Config.mem_atoms.mpr ⟨i, hci⟩)]
  have hmove : actWord π (lift w) = lift (w.map (π • ·)) := by
    simp [lift, actWord, actLetter]
  have hreach : c₁ ∈ A.reachable (lift (w.map (π • ·))) := by
    rw [← hmove, RegisterAutomaton.reachable_actWord, ← hfix]
    exact Set.smul_mem_smul_set hc₁
  obtain ⟨q₀, hq₀, hr⟩ := hreach
  have hacc' : lift (w.map (π • ·)) ++ [(s₀, a)] ∈ A.language :=
    (A.mem_language_iff _).mpr ⟨q₀, hq₀, c', hr.append hrun, hacc⟩
  exact ha' ((hkey _ a).mp hacc')

/-- **No deterministic recognizer for last repetition over infinite equality atoms.** Over equality
atoms on an infinite type with a nonempty label alphabet, `lastRepeated` is not recognized by any
deterministic register automaton.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §3, Example 2, for a singleton label
alphabet. -/
theorem not_isDRARecognizable_lastRepeated [Infinite Atom] [Nonempty S] :
    ¬IsDRARecognizable (eqStructure Atom) (lastRepeated : Language (S × Atom)) := by
  classical
  refine not_isDRARecognizable_lastRepeated_of_forget (Classical.arbitrary S) fun r => ?_
  let f := Infinite.natEmbedding Atom
  refine ⟨(List.range (r + 1)).map f, fun F hF hFw => ?_⟩
  have hcard : F.card < ((List.range (r + 1)).map f).toFinset.card := by
    rw [List.toFinset_card_of_nodup (List.nodup_range.map f.injective)]
    simp only [List.length_map, List.length_range]
    omega
  obtain ⟨a, ha, haF⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset ((List.range (r + 1)).map f).toFinset
  rw [List.mem_toFinset] at ha hb
  refine ⟨a, ha, (RelAut.eqAutEquivPerm Atom).symm (Equiv.swap a b), fun x hx => ?_, ?_⟩
  · change Equiv.swap a b x = x
    exact Equiv.swap_apply_of_ne_of_ne (fun h => haF (h ▸ hx)) (fun h => hb (h ▸ hFw x hx))
  · intro hmem
    obtain ⟨y, hy, hya⟩ := List.mem_map.mp hmem
    change Equiv.swap a b y = a at hya
    have hyb : y = b := by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at hya
      exact hya
    exact hb (hyb ▸ hy)

end NotDRA

/-! ### Example 3: the complement of Example 2 -/

section Example3

variable {Atom S : Type*}

theorem mem_compl_lastRepeated_iff {w : List (S × Atom)} :
    w ∈ (lastRepeated : Language (S × Atom))ᶜ ↔
      w = [] ∨ ∃ t q, w = t ++ [q] ∧ q.2 ∉ t.map Prod.snd := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨fun _ => Or.inl rfl, fun _ => nil_notMem_lastRepeated⟩
  | append_singleton t q =>
    change t ++ [q] ∉ lastRepeated ↔ _
    rw [append_singleton_mem_lastRepeated]
    constructor
    · exact fun h => Or.inr ⟨t, q, rfl, h⟩
    · rintro (h | ⟨t', q', h, hq'⟩)
      · simp at h
      · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp h
        exact hq'

/-- **No nonguessing recognizer for last non-repetition over infinite equality atoms.** Over
equality atoms on an infinite type with a finite and nonempty label alphabet, `lastRepeatedᶜ` is
not recognized by any nondeterministic register automaton without guessing.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §3, Example 3, for a singleton label
alphabet. -/
theorem not_isNRARecognizable_compl_lastRepeated [Infinite Atom] [Finite S] [Nonempty S] :
    ¬IsNRARecognizable (eqStructure Atom) (lastRepeated : Language (S × Atom))ᶜ := fun h =>
  not_isDRARecognizable_lastRepeated
    (nra_and_coNra_imp_dra isNRARecognizable_lastRepeated h).1

/-- **Reversing last non-repetition.** The reversal of the complement of last repetition is the
complement of first repetition.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §3, Example 3, for equality atoms and a
singleton label alphabet. -/
theorem reverse_compl_lastRepeated :
    (lastRepeated : Language (S × Atom))ᶜ.reverse = (firstRepeated : Language (S × Atom))ᶜ := by
  ext w
  change w.reverse ∉ lastRepeated ↔ w ∉ firstRepeated
  rw [lastRepeated_eq_reverse_firstRepeated]
  change w.reverse.reverse ∉ firstRepeated ↔ _
  rw [List.reverse_reverse]

/-- For a finite label alphabet, the reversed complement `(lastRepeatedᶜ).reverse` is
deterministically recognizable over every relational structure. -/
theorem isDRARecognizable_reverse_compl_lastRepeated {Sig : ℕ → Type*} {M : RelStructure Sig Atom}
    [Finite S] : IsDRARecognizable M (lastRepeated : Language (S × Atom))ᶜ.reverse := by
  rw [reverse_compl_lastRepeated]
  exact isDRARecognizable_firstRepeated.compl

end Example3

end Cslib.Automata.Register
