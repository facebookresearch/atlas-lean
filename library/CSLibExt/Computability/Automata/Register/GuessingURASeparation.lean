/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.RepeatedLetter

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-!
# Register automata with guessing: unambiguity and separation

This module introduces register automata with guessing whose guards relate the current input atom,
the old register contents and the new register contents (`GuessingRA`), in the style of Kaminski
and Zeitlin, Colcombet, and Mottet and Quaas, adapted to the partial registers of Klin, Lasota and
Toruńczyk. Each rule also fixes, register by register, whether the register keeps its content, is
cleared, or receives some atom (constrained only by the guard). The `keep` mode makes the
embedding of automata without guessing exact, so unambiguity is preserved.

## Main definitions

* `Cslib.Automata.Register.GuessRule`, `Cslib.Automata.Register.GuessingRA`: the syntax.
* `GuessingRA.Step`, `GuessingRA.Run`, `GuessingRA.language`, `GuessingRA.IsRunTrace`,
  `GuessingRA.IsAcceptingRunTrace`, `GuessingRA.IsUnambiguous`: the semantics.
* `Cslib.Automata.Register.IsGRARecognizable`, `Cslib.Automata.Register.IsGURARecognizable`.
* `Cslib.Automata.Register.RegisterAutomaton.toGuessingRA`: the embedding of automata without
  guessing.

## Main results

* `GuessingRA.isAcceptingRunTrace_smul`: accepting run traces are equivariant.
* `GuessingRA.mem_wordAtoms_of_isUnambiguous`: over equality atoms, an unambiguous automaton with
  guessing stores only atoms of the input word along an accepting run trace.
* `RegisterAutomaton.language_toGuessingRA`, `RegisterAutomaton.isUnambiguous_toGuessingRA`.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Sections 2, 4 and 9.
* M. Kaminski and D. Zeitlin, *Finite-memory automata with non-deterministic reassignment*,
  International Journal of Foundations of Computer Science 21 (2010).
* T. Colcombet, *Unambiguity in automata theory*, DCFS 2015.
* A. Mottet and K. Quaas, *The containment problem for unambiguous register automata*,
  STACS 2019.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal
open scoped Pointwise

/-! ### Generic traces of a step relation -/

section StepTrace

variable {α β : Type*}

/-- `AccTrace step acc c w cs`: `cs` lists the configurations visited from `c` along `w` under
`step`, starting with `c`, and the last one satisfies `acc`. -/
inductive AccTrace (step : β → α → β → Prop) (acc : β → Prop) : β → List α → List β → Prop
  | nil {c : β} : acc c → AccTrace step acc c [] [c]
  | cons {c c₁ : β} {p : α} {w : List α} {cs : List β} :
      step c p c₁ → AccTrace step acc c₁ w cs → AccTrace step acc c (p :: w) (c :: cs)

theorem AccTrace.length_eq {step : β → α → β → Prop} {acc : β → Prop} {c : β} {w : List α}
    {cs : List β} (h : AccTrace step acc c w cs) : cs.length = w.length + 1 := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Index form of accepting traces. -/
theorem accTrace_iff {step : β → α → β → Prop} {acc : β → Prop} {c : β} {w : List α}
    {cs : List β} :
    AccTrace step acc c w cs ↔
      (∃ hlen : cs.length = w.length + 1, cs[0]'(by omega) = c ∧
        ∀ (i : ℕ) (hi : i < w.length), step (cs[i]'(by omega)) (w[i]'hi) (cs[i + 1]'(by omega)))
        ∧ ∃ h : 0 < cs.length, acc (cs[cs.length - 1]'(by omega)) := by
  induction w generalizing c cs with
  | nil =>
    constructor
    · rintro ⟨hc⟩
      exact ⟨⟨rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, Nat.one_pos, hc⟩
    · rintro ⟨⟨hlen, h0, -⟩, hpos, hacc⟩
      match cs, hlen with
      | [d], _ =>
        simp only [List.getElem_cons_zero] at h0
        subst h0
        exact .nil hacc
  | cons p w ih =>
    constructor
    · rintro (_ | ⟨hs, ht⟩)
      rename_i c₁ cs'
      obtain ⟨⟨hlen, h0, hsteps⟩, hpos, hacc⟩ := ih.mp ht
      obtain ⟨d', cs'', rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < cs'.length)
      refine ⟨⟨by simp only [List.length_cons] at hlen ⊢; omega, rfl, fun i hi => ?_⟩,
        by simp, ?_⟩
      · cases i with
        | zero => simpa [h0] using hs
        | succ i => exact hsteps i (by simp only [List.length_cons] at hi; omega)
      · exact hacc
    · rintro ⟨⟨hlen, h0, hsteps⟩, hpos, hacc⟩
      match cs, hlen with
      | d :: cs', hlen' =>
        simp only [List.getElem_cons_zero] at h0
        subst h0
        have hlen'' : cs'.length = w.length + 1 := by simpa using hlen'
        obtain ⟨d', cs'', rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < cs'.length)
        refine .cons (hsteps 0 (by simp)) (ih.mpr ⟨⟨hlen'', rfl, fun i hi => ?_⟩, by simp, ?_⟩)
        · exact hsteps (i + 1) (by simp only [List.length_cons]; omega)
        · exact hacc

/-- Accepting traces are unique when every step whose target can still reach acceptance on the
remaining word is determined. -/
theorem AccTrace.unique {step : β → α → β → Prop} {acc : β → Prop}
    (hdet : ∀ {c c₁ c₂ : β} {p : α} {v : List α} {cs₁ cs₂ : List β}, step c p c₁ → step c p c₂ →
      AccTrace step acc c₁ v cs₁ → AccTrace step acc c₂ v cs₂ → c₁ = c₂)
    {c : β} {w : List α} {cs₁ cs₂ : List β} (h₁ : AccTrace step acc c w cs₁)
    (h₂ : AccTrace step acc c w cs₂) : cs₁ = cs₂ := by
  induction h₁ generalizing cs₂ with
  | nil => cases h₂; rfl
  | cons hs ht ih =>
    cases h₂ with
    | cons hs' ht' =>
      have := hdet hs hs' ht ht'
      subst this
      rw [ih ht']

/-- Mapping an accepting trace along a step-preserving map. -/
theorem AccTrace.map {step : β → α → β → Prop} {acc : β → Prop} (f : β → β) (g : α → α)
    (hstep : ∀ {c p c'}, step c p c' → step (f c) (g p) (f c'))
    (hacc : ∀ {c}, acc c → acc (f c)) {c : β} {w : List α} {cs : List β}
    (h : AccTrace step acc c w cs) : AccTrace step acc (f c) (w.map g) (cs.map f) := by
  induction h with
  | nil hc => exact .nil (hacc hc)
  | cons hs _ ih => exact .cons (hstep hs) ih

/-- Acceptance from a configuration, witnessed by an accepting trace. -/
def AccFrom (step : β → α → β → Prop) (acc : β → Prop) (c : β) (w : List α) : Prop :=
  ∃ cs, AccTrace step acc c w cs

theorem accFrom_nil_iff {step : β → α → β → Prop} {acc : β → Prop} {c : β} :
    AccFrom step acc c [] ↔ acc c := by
  constructor
  · rintro ⟨cs, h⟩
    cases h with
    | nil hc => exact hc
  · exact fun h => ⟨_, .nil h⟩

theorem accFrom_cons_iff {step : β → α → β → Prop} {acc : β → Prop} {c : β} {p : α}
    {w : List α} :
    AccFrom step acc c (p :: w) ↔ ∃ c₁, step c p c₁ ∧ AccFrom step acc c₁ w := by
  constructor
  · rintro ⟨cs, h⟩
    cases h with
    | cons hs ht => exact ⟨_, hs, _, ht⟩
  · rintro ⟨c₁, hs, cs, ht⟩
    exact ⟨_, .cons hs ht⟩

theorem AccFrom.cons {step : β → α → β → Prop} {acc : β → Prop} {c c₁ : β} {p : α}
    {w : List α} (hs : step c p c₁) (h : AccFrom step acc c₁ w) : AccFrom step acc c (p :: w) :=
  accFrom_cons_iff.mpr ⟨c₁, hs, h⟩

theorem AccFrom.nil {step : β → α → β → Prop} {acc : β → Prop} {c : β} (h : acc c) :
    AccFrom step acc c [] :=
  accFrom_nil_iff.mpr h

/-- Acceptance from a state that loops on `Pcont` letters and otherwise leaves through `Exit`. -/
theorem accFrom_loop_iff {step : β → α → β → Prop} {acc : β → Prop} {T : β}
    {Pcont : α → Prop} {Exit : α → β → Prop} (hacc : ¬acc T)
    (hstep : ∀ p c', step T p c' ↔ (Pcont p ∧ c' = T) ∨ Exit p c') {v : List α} :
    AccFrom step acc T v ↔
      ∃ u p c' v', v = u ++ p :: v' ∧ (∀ x ∈ u, Pcont x) ∧ Exit p c' ∧
        AccFrom step acc c' v' := by
  induction v with
  | nil =>
    refine ⟨fun h => absurd (accFrom_nil_iff.mp h) hacc, ?_⟩
    rintro ⟨u, p, c', v', h, -⟩
    simp at h
  | cons p v ih =>
    rw [accFrom_cons_iff]
    constructor
    · rintro ⟨c₁, hs, h⟩
      rcases (hstep p c₁).mp hs with ⟨hp, rfl⟩ | hex
      · obtain ⟨u, p', c', v', rfl, hu, hex, h'⟩ := ih.mp h
        refine ⟨p :: u, p', c', v', rfl, fun x hx => ?_, hex, h'⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hp
        · exact hu x hx
      · exact ⟨[], p, c₁, v, rfl, fun x hx => by simp at hx, hex, h⟩
    · rintro ⟨u, p', c', v', h, hu, hex, h'⟩
      cases u with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact ⟨c', (hstep _ _).mpr (Or.inr hex), h'⟩
      | cons x u =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact ⟨T, (hstep _ _).mpr (Or.inl ⟨hu _ List.mem_cons_self, rfl⟩),
          ih.mpr ⟨u, p', c', v', rfl, fun y hy => hu y (List.mem_cons_of_mem _ hy), hex, h'⟩⟩

/-- Acceptance from a state without outgoing steps. -/
theorem accFrom_stuck_iff {step : β → α → β → Prop} {acc : β → Prop} {T : β}
    (hacc : acc T) (hstep : ∀ p c', ¬step T p c') {v : List α} :
    AccFrom step acc T v ↔ v = [] := by
  cases v with
  | nil => exact ⟨fun _ => rfl, fun _ => AccFrom.nil hacc⟩
  | cons p v =>
    rw [accFrom_cons_iff]
    exact ⟨fun ⟨c₁, hs, _⟩ => absurd hs (hstep p c₁), fun h => by simp at h⟩

/-- Acceptance from an accepting state that only loops on `Pcont` letters. -/
theorem accFrom_safe_iff {step : β → α → β → Prop} {acc : β → Prop} {T : β}
    {Pcont : α → Prop} (hacc : acc T) (hstep : ∀ p c', step T p c' ↔ Pcont p ∧ c' = T)
    {v : List α} : AccFrom step acc T v ↔ ∀ x ∈ v, Pcont x := by
  induction v with
  | nil => exact ⟨fun _ x hx => by simp at hx, fun _ => AccFrom.nil hacc⟩
  | cons p v ih =>
    rw [accFrom_cons_iff]
    constructor
    · rintro ⟨c₁, hs, h⟩
      obtain ⟨hp, rfl⟩ := (hstep p c₁).mp hs
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hp
      · exact ih.mp h x hx
    · intro h
      exact ⟨T, (hstep p T).mpr ⟨h p List.mem_cons_self, rfl⟩,
        ih.mpr fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

end StepTrace

/-! ### Syntax of register automata with guessing -/

/-- How a guessing rule updates one register. -/
inductive RegUpdate
  /-- The register keeps its content (defined or not). -/
  | keep
  /-- The register becomes empty. -/
  | clear
  /-- The register receives some atom, constrained only by the guard. -/
  | write
  deriving DecidableEq

/-- The relation between old and new content of a register imposed by an update mode. -/
def RegUpdate.Holds {Atom : Type*} : RegUpdate → Option Atom → Option Atom → Prop
  | .keep, a, b => b = a
  | .clear, _, b => b = none
  | .write, _, b => b.isSome

/-- A rule `(p, s, φ, μ, q)` of a register automaton with guessing and `r` registers. The guard `φ`
is a quantifier-free formula whose register variables `Fin.castAdd r i` are the old registers and
`Fin.natAdd r i` the new registers, and whose distinguished variable is the input atom. -/
structure GuessRule (Q S : Type*) (Sig : ℕ → Type*) (r : ℕ) where
  /-- Source control state. -/
  src : Q
  /-- Input label. -/
  label : S
  /-- Guard over the input atom, the old registers and the new registers. -/
  guard : QFFormula Sig (r + r)
  /-- Update mode of each register. -/
  update : Fin r → RegUpdate
  /-- Target control state. -/
  dst : Q

/-- A register automaton with guessing over `M`, labels `S`, states `Q` and `r` registers. -/
structure GuessingRA {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom)
    (S Q : Type*) (r : ℕ) where
  /-- Initial control states. -/
  init : Set Q
  /-- Accepting control states. -/
  accept : Set Q
  /-- Set of transition rules. -/
  rules : Set (GuessRule Q S Sig r)
  /-- Finiteness of the rule set. -/
  rules_finite : rules.Finite

namespace GuessingRA

variable {Sig : ℕ → Type*} {Atom S Q : Type*} {M : RelStructure Sig Atom} {r : ℕ}

/-- One step `c --(s, x)--> c'`: some rule applies to the old and new register contents. -/
def Step (A : GuessingRA M S Q r) (c : Config Q Atom r) (p : S × Atom)
    (c' : Config Q Atom r) : Prop :=
  ∃ t ∈ A.rules, t.src = c.state ∧ t.label = p.1 ∧ t.dst = c'.state ∧
    (∀ i, (t.update i).Holds (c.regs i) (c'.regs i)) ∧
    QFFormula.evalPartial M (Fin.append c.regs c'.regs) p.2 t.guard

/-- Multi-step run. -/
inductive Run (A : GuessingRA M S Q r) :
    Config Q Atom r → List (S × Atom) → Config Q Atom r → Prop
  | nil (c : Config Q Atom r) : Run A c [] c
  | cons {c c₁ c₂ : Config Q Atom r} {p : S × Atom} {w : List (S × Atom)} :
      Step A c p c₁ → Run A c₁ w c₂ → Run A c (p :: w) c₂

theorem Run.append {A : GuessingRA M S Q r} {c₁ c₂ c₃ : Config Q Atom r}
    {u v : List (S × Atom)} (h₁ : A.Run c₁ u c₂) (h₂ : A.Run c₂ v c₃) :
    A.Run c₁ (u ++ v) c₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hs _ ih => exact .cons hs (ih h₂)

theorem run_append_iff {A : GuessingRA M S Q r} {c₁ c₃ : Config Q Atom r}
    {u v : List (S × Atom)} :
    A.Run c₁ (u ++ v) c₃ ↔ ∃ c₂, A.Run c₁ u c₂ ∧ A.Run c₂ v c₃ := by
  constructor
  · intro h
    induction u generalizing c₁ with
    | nil => exact ⟨c₁, .nil _, h⟩
    | cons p u ih =>
      cases h with
      | cons hs hr =>
        obtain ⟨c₂, h₁, h₂⟩ := ih hr
        exact ⟨c₂, .cons hs h₁, h₂⟩
  · rintro ⟨c₂, h₁, h₂⟩
    exact h₁.append h₂

/-- Language of `A`. -/
def language (A : GuessingRA M S Q r) : Language (S × Atom) :=
  {w | ∃ q₀ ∈ A.init, ∃ c, A.Run (Config.init q₀) w c ∧ c.state ∈ A.accept}

theorem mem_language_iff (A : GuessingRA M S Q r) (w : List (S × Atom)) :
    w ∈ A.language ↔ ∃ q₀ ∈ A.init, ∃ c, A.Run (Config.init q₀) w c ∧ c.state ∈ A.accept :=
  Iff.rfl

/-- Explicit run trace `c₀, c₁, …, cₙ` along a word of length `n`. -/
def IsRunTrace (A : GuessingRA M S Q r) (w : List (S × Atom))
    (cs : List (Config Q Atom r)) : Prop :=
  ∃ hlen : cs.length = w.length + 1,
    (∃ q₀ ∈ A.init, cs[0]'(by omega) = Config.init q₀) ∧
    ∀ (i : ℕ) (hi : i < w.length),
      A.Step (cs[i]'(by omega)) (w[i]'hi) (cs[i + 1]'(by omega))

/-- Accepting run trace along `w`. -/
def IsAcceptingRunTrace (A : GuessingRA M S Q r) (w : List (S × Atom))
    (cs : List (Config Q Atom r)) : Prop :=
  A.IsRunTrace w cs ∧ ∃ h : 0 < cs.length, (cs[cs.length - 1]'(by omega)).state ∈ A.accept

/-- An automaton with guessing is unambiguous if every word has at most one accepting run trace.
-/
def IsUnambiguous (A : GuessingRA M S Q r) : Prop :=
  ∀ w cs₁ cs₂, A.IsAcceptingRunTrace w cs₁ → A.IsAcceptingRunTrace w cs₂ → cs₁ = cs₂

theorem isAcceptingRunTrace_iff {A : GuessingRA M S Q r} {w : List (S × Atom)}
    {cs : List (Config Q Atom r)} :
    A.IsAcceptingRunTrace w cs ↔
      ∃ q₀ ∈ A.init, AccTrace A.Step (fun c => c.state ∈ A.accept) (Config.init q₀) w cs := by
  constructor
  · rintro ⟨⟨hlen, ⟨q₀, hq₀, h0⟩, hsteps⟩, hacc⟩
    exact ⟨q₀, hq₀, accTrace_iff.mpr ⟨⟨hlen, h0, hsteps⟩, hacc⟩⟩
  · rintro ⟨q₀, hq₀, ht⟩
    obtain ⟨⟨hlen, h0, hsteps⟩, hacc⟩ := accTrace_iff.mp ht
    exact ⟨⟨hlen, ⟨q₀, hq₀, h0⟩, hsteps⟩, hacc⟩

/-- Unambiguity from future determinism of steps. -/
theorem isUnambiguous_of_step {A : GuessingRA M S Q r}
    (hinit : ∀ q₁ ∈ A.init, ∀ q₂ ∈ A.init, q₁ = q₂)
    (hdet : ∀ {c c₁ c₂ : Config Q Atom r} {p : S × Atom} {v : List (S × Atom)}
      {cs₁ cs₂ : List (Config Q Atom r)}, A.Step c p c₁ → A.Step c p c₂ →
      AccTrace A.Step (fun c => c.state ∈ A.accept) c₁ v cs₁ →
      AccTrace A.Step (fun c => c.state ∈ A.accept) c₂ v cs₂ → c₁ = c₂) :
    A.IsUnambiguous := by
  intro w cs₁ cs₂ h₁ h₂
  obtain ⟨q₁, hq₁, ht₁⟩ := isAcceptingRunTrace_iff.mp h₁
  obtain ⟨q₂, hq₂, ht₂⟩ := isAcceptingRunTrace_iff.mp h₂
  rw [hinit q₁ hq₁ q₂ hq₂] at ht₁
  exact AccTrace.unique hdet ht₁ ht₂

theorem run_accept_iff_accFrom {A : GuessingRA M S Q r} {c : Config Q Atom r}
    {w : List (S × Atom)} :
    (∃ c', A.Run c w c' ∧ c'.state ∈ A.accept) ↔
      AccFrom A.Step (fun c => c.state ∈ A.accept) c w := by
  induction w generalizing c with
  | nil =>
    constructor
    · rintro ⟨c', hr, hc⟩
      cases hr
      exact AccFrom.nil hc
    · intro h
      have hc := accFrom_nil_iff.mp h
      exact ⟨c, .nil _, hc⟩
  | cons p w ih =>
    rw [accFrom_cons_iff]
    constructor
    · rintro ⟨c', hr, hc⟩
      cases hr with
      | cons hs hr => exact ⟨_, hs, ih.mp ⟨c', hr, hc⟩⟩
    · rintro ⟨c₁, hs, h⟩
      obtain ⟨c', hr, hc⟩ := ih.mpr h
      exact ⟨c', .cons hs hr, hc⟩

theorem mem_language_iff_accFrom {A : GuessingRA M S Q r} {w : List (S × Atom)} :
    w ∈ A.language ↔
      ∃ q₀ ∈ A.init, AccFrom A.Step (fun c => c.state ∈ A.accept) (Config.init q₀) w :=
  exists_congr fun _ => and_congr_right fun _ => run_accept_iff_accFrom

/-! ### Equivariance -/

theorem append_smul (π : RelAut M) (a b : Fin r → Option Atom) :
    Fin.append (π • a) (π • b) = π • Fin.append a b := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Pi.smul_apply, Fin.append_left]
  · simp only [Pi.smul_apply, Fin.append_right]

theorem holds_smul (π : RelAut M) (u : RegUpdate) (a b : Option Atom) :
    u.Holds (π • a) (π • b) ↔ u.Holds a b := by
  cases u <;> simp only [RegUpdate.Holds]
  · exact (MulAction.injective π).eq_iff
  · change Option.map (π • ·) b = none ↔ b = none
    simp
  · change (Option.map (π • ·) b).isSome = true ↔ b.isSome = true
    simp

/-- Steps are equivariant under automorphisms of `M`. -/
theorem step_aut (A : GuessingRA M S Q r) (π : RelAut M) {c c' : Config Q Atom r}
    {p : S × Atom} : A.Step (π • c) (actLetter π p) (π • c') ↔ A.Step c p c' := by
  unfold Step
  refine exists_congr fun t => and_congr_right fun _ => ?_
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_)))
  · exact forall_congr' fun i => holds_smul π (t.update i) (c.regs i) (c'.regs i)
  · change QFFormula.evalPartial M (Fin.append (π • c.regs) (π • c'.regs)) (π • p.2) t.guard ↔ _
    rw [append_smul, QFFormula.evalPartial_aut]

theorem run_aut (A : GuessingRA M S Q r) (π : RelAut M) {c c' : Config Q Atom r}
    {w : List (S × Atom)} (h : A.Run c w c') : A.Run (π • c) (actWord π w) (π • c') := by
  induction h with
  | nil c => exact .nil _
  | cons hs _ ih => exact .cons ((A.step_aut π).mpr hs) ih

/-- Languages of automata with guessing are equivariant. -/
theorem language_equivariant (A : GuessingRA M S Q r) :
    IsEquivariantLang (RelAut M) A.language := by
  have key : ∀ (π : RelAut M) (w : List (S × Atom)), w ∈ A.language →
      actWord π w ∈ A.language := by
    rintro π w ⟨q₀, hq₀, c, hr, hacc⟩
    refine ⟨q₀, hq₀, π • c, ?_, hacc⟩
    have h := A.run_aut π hr
    rwa [Config.smul_init] at h
  rw [isEquivariantLang_iff]
  intro π w
  refine ⟨fun h => ?_, key π w⟩
  have h' := key π⁻¹ _ h
  rwa [actWord_inv_cancel] at h'

/-- **Equivariance of accepting run traces.** If `cs` is an accepting run trace on `w`, then
`π • cs` is an accepting run trace on `π • w`. -/
theorem isAcceptingRunTrace_smul (A : GuessingRA M S Q r) (π : RelAut M)
    {w : List (S × Atom)} {cs : List (Config Q Atom r)} (h : A.IsAcceptingRunTrace w cs) :
    A.IsAcceptingRunTrace (actWord π w) (cs.map (π • ·)) := by
  obtain ⟨q₀, hq₀, ht⟩ := isAcceptingRunTrace_iff.mp h
  refine isAcceptingRunTrace_iff.mpr ⟨q₀, hq₀, ?_⟩
  have := AccTrace.map (π • ·) (actLetter π) (fun hs => (A.step_aut π).mpr hs)
    (fun hc => hc) ht
  rwa [Config.smul_init] at this

/-! ### Stored atoms of unambiguous automata over equality atoms -/

/-- The atoms stored along a list of configurations. -/
def traceAtoms [DecidableEq Atom] : List (Config Q Atom r) → Finset Atom
  | [] => ∅
  | c :: cs => c.atoms ∪ traceAtoms cs

theorem mem_traceAtoms [DecidableEq Atom] {cs : List (Config Q Atom r)} {a : Atom} :
    a ∈ traceAtoms cs ↔ ∃ c ∈ cs, a ∈ c.atoms := by
  induction cs with
  | nil => simp [traceAtoms]
  | cons c cs ih => simp [traceAtoms, ih]

theorem mem_atoms_iff [DecidableEq Atom] {c : Config Q Atom r} {a : Atom} :
    a ∈ c.atoms ↔ ∃ i, c.regs i = some a := by
  simp [Config.atoms]

/-- **Pinned guesses.** Over infinite equality atoms, along any accepting run trace of an
unambiguous register automaton with guessing, every stored atom occurs in the input word. -/
theorem mem_wordAtoms_of_isUnambiguous [DecidableEq Atom] [Infinite Atom]
    {A : GuessingRA (eqStructure Atom) S Q r} (hA : A.IsUnambiguous)
    {w : List (S × Atom)} {cs : List (Config Q Atom r)} (hcs : A.IsAcceptingRunTrace w cs)
    {c : Config Q Atom r} (hc : c ∈ cs) {d : Atom} (hd : d ∈ c.atoms) : d ∈ wordAtoms w := by
  by_contra hdw
  obtain ⟨d', hd'⟩ := Infinite.exists_notMem_finset (wordAtoms w ∪ traceAtoms cs)
  rw [Finset.mem_union, not_or] at hd'
  let π : RelAut (eqStructure Atom) := (RelAut.eqAutEquivPerm Atom).symm (Equiv.swap d d')
  have hw : actWord π w = w := actWord_eq_self_of_fix_wordAtoms fun a ha =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hdw (h ▸ ha)) (fun h => hd'.1 (h ▸ ha))
  have h₂ := A.isAcceptingRunTrace_smul π hcs
  rw [hw] at h₂
  have heq : cs.map (π • ·) = cs := hA w _ _ h₂ hcs
  have hmem : π • c ∈ cs := heq ▸ List.mem_map_of_mem hc
  obtain ⟨i, hi⟩ := mem_atoms_iff.mp hd
  have hd'mem : d' ∈ (π • c).atoms := mem_atoms_iff.mpr ⟨i, by
    change Option.map (π • ·) (c.regs i) = some d'
    rw [hi]
    exact congrArg some (Equiv.swap_apply_left d d')⟩
  exact hd'.2 (mem_traceAtoms.mpr ⟨_, hmem, hd'mem⟩)

end GuessingRA

/-! ### Recognizability with guessing -/

/-- Recognizable by a register automaton with guessing. -/
def IsGRARecognizable {Sig : ℕ → Type*} {Atom S : Type*} (M : RelStructure Sig Atom)
    (L : Language (S × Atom)) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (Q : Type) (_ : Finite Q) (A : GuessingRA M S Q r), A.language = L

/-- Recognizable by an unambiguous register automaton with guessing. -/
def IsGURARecognizable {Sig : ℕ → Type*} {Atom S : Type*} (M : RelStructure Sig Atom)
    (L : Language (S × Atom)) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (Q : Type) (_ : Finite Q) (A : GuessingRA M S Q r),
    A.IsUnambiguous ∧ A.language = L

theorem IsGURARecognizable.toGRA {Sig : ℕ → Type*} {Atom S : Type*} {M : RelStructure Sig Atom}
    {L : Language (S × Atom)} (h : IsGURARecognizable M L) : IsGRARecognizable M L := by
  obtain ⟨r, hr, Q, hQ, A, -, hA⟩ := h
  exact ⟨r, hr, Q, hQ, A, hA⟩

/-! ### Automata without guessing embed exactly -/

section Embedding

variable {Sig : ℕ → Type*} {Atom S Q : Type*} {M : RelStructure Sig Atom} {r : ℕ}

namespace QFFormula

/-- Read a guard over `r` registers as a guard over the old registers among `r + r`. -/
def liftOld : QFFormula Sig r → QFFormula Sig (r + r)
  | .top => .top
  | .bot => .bot
  | .eq u v => .eq (u.map (Fin.castAdd r)) (v.map (Fin.castAdd r))
  | .rel R args => .rel R fun j => (args j).map (Fin.castAdd r)
  | .neg φ => .neg φ.liftOld
  | .and φ ψ => .and φ.liftOld ψ.liftOld
  | .or φ ψ => .or φ.liftOld ψ.liftOld

theorem usedRegs_liftOld (φ : QFFormula Sig r) :
    φ.liftOld.usedRegs = φ.usedRegs.map (Fin.castAddEmb r) := by
  induction φ with
  | top => rfl
  | bot => rfl
  | eq u v =>
    cases u <;> cases v <;> simp [liftOld, QFFormula.usedRegs]
  | rel R args =>
    ext i
    simp only [liftOld, QFFormula.usedRegs, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_map]
    constructor
    · rintro ⟨k, hk⟩
      cases h : args k with
      | none => simp [h] at hk
      | some j =>
        simp only [h, Option.map_some, Option.mem_toFinset, Option.mem_def,
          Option.some.injEq] at hk
        exact ⟨j, ⟨k, by simp [h]⟩, hk⟩
    · rintro ⟨j, ⟨k, hk⟩, rfl⟩
      refine ⟨k, ?_⟩
      cases h : args k with
      | none => simp [h] at hk
      | some j' =>
        simp only [h, Option.mem_toFinset, Option.mem_def, Option.some.injEq] at hk
        simp [hk]
  | neg φ ih => exact ih
  | and φ ψ ih₁ ih₂ => simp [liftOld, QFFormula.usedRegs, ih₁, ih₂, Finset.map_union]
  | or φ ψ ih₁ ih₂ => simp [liftOld, QFFormula.usedRegs, ih₁, ih₂, Finset.map_union]

theorem evalTotal_liftOld (M : RelStructure Sig Atom) (reg : Fin (r + r) → Atom) (x : Atom)
    (φ : QFFormula Sig r) :
    QFFormula.evalTotal M reg x φ.liftOld ↔
      QFFormula.evalTotal M (fun i => reg (Fin.castAdd r i)) x φ := by
  have hvar : ∀ v : Option (Fin r), QFFormula.evalVar reg x (v.map (Fin.castAdd r)) =
      QFFormula.evalVar (fun i => reg (Fin.castAdd r i)) x v := fun v => by cases v <;> rfl
  induction φ with
  | top => exact Iff.rfl
  | bot => exact Iff.rfl
  | eq u v => simp only [liftOld, QFFormula.evalTotal, hvar]
  | rel R args => simp only [liftOld, QFFormula.evalTotal, hvar]
  | neg φ ih => exact not_congr ih
  | and φ ψ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or φ ψ ih₁ ih₂ => exact or_congr ih₁ ih₂

/-- A lifted guard reads only the old registers. -/
theorem evalPartial_liftOld (M : RelStructure Sig Atom) (a b : Fin r → Option Atom) (x : Atom)
    (φ : QFFormula Sig r) :
    QFFormula.evalPartial M (Fin.append a b) x φ.liftOld ↔ QFFormula.evalPartial M a x φ := by
  unfold QFFormula.evalPartial
  rw [usedRegs_liftOld, evalTotal_liftOld]
  simp only [Finset.mem_map, Fin.coe_castAddEmb, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Fin.append_left]

end QFFormula

/-- The guard `y_j = x` storing the input atom in new register `j`, or `⊤`. -/
def storeGuard (r : ℕ) : Option (Fin r) → QFFormula Sig (r + r)
  | none => .top
  | some j => .eq (some (Fin.natAdd r j)) none

/-- An ordinary rule as a guessing rule: the stored register is written with the input atom,
all other registers are kept. -/
def TransitionRule.toGuessRule (t : TransitionRule Q S Sig r) : GuessRule Q S Sig r :=
  ⟨t.src, t.label, .and t.guard.liftOld (storeGuard r t.store),
    fun i => if t.store = some i then .write else .keep, t.dst⟩

/-- An automaton without guessing as an automaton with guessing. -/
def RegisterAutomaton.toGuessingRA (A : RegisterAutomaton M S Q r) : GuessingRA M S Q r where
  init := A.init
  accept := A.accept
  rules := TransitionRule.toGuessRule '' A.rules
  rules_finite := A.rules_finite.image _

theorem storeGuard_iff (a b : Fin r → Option Atom) (x : Atom) (st : Option (Fin r)) :
    QFFormula.evalPartial M (Fin.append a b) x (storeGuard (Sig := Sig) r st) ↔
      ∀ j, st = some j → b j = some x := by
  cases st with
  | none =>
    simp [storeGuard, QFFormula.evalPartial, QFFormula.evalTotal, QFFormula.usedRegs]
  | some j =>
    simp only [storeGuard, QFFormula.evalPartial, QFFormula.usedRegs, QFFormula.evalTotal,
      QFFormula.evalVar, Option.toFinset_some, Option.toFinset_none, Finset.union_empty,
      Finset.mem_singleton, forall_eq, Fin.append_right, Option.some.injEq, forall_eq']
    constructor
    · rintro ⟨hs, he⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
      rw [hy] at he ⊢
      simpa using he
    · intro h
      simp [h]

theorem RegisterAutomaton.step_toGuessingRA_iff (A : RegisterAutomaton M S Q r)
    {c c' : Config Q Atom r} {p : S × Atom} :
    A.toGuessingRA.Step c p c' ↔ A.Step c p c' := by
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hsrc, hlab, hdst, hupd, hg⟩
    obtain ⟨hg₁, hg₂⟩ : QFFormula.evalPartial M (Fin.append c.regs c'.regs) p.2 t.guard.liftOld ∧
        QFFormula.evalPartial M (Fin.append c.regs c'.regs) p.2 (storeGuard r t.store) := by
      refine ⟨⟨fun i hi => hg.1 i (Finset.mem_union_left _ hi), hg.2.1⟩,
        ⟨fun i hi => hg.1 i (Finset.mem_union_right _ hi), hg.2.2⟩⟩
    refine ⟨t, ht, hsrc, hlab, hdst, (QFFormula.evalPartial_liftOld M _ _ _ _).mp hg₁, ?_⟩
    have hst := (storeGuard_iff _ _ _ _).mp hg₂
    funext i
    have hi := hupd i
    simp only [TransitionRule.toGuessRule] at hi
    cases hs : t.store with
    | none =>
      simp only [hs, reduceCtorEq, ite_false, RegUpdate.Holds] at hi
      simpa [Config.update, hs] using hi
    | some j =>
      by_cases hij : i = j
      · subst hij
        simp [Config.update, hst i hs]
      · have hne : ¬(some j = some i) := fun h => hij (Option.some.inj h).symm
        simp only [hs, hne, ite_false, RegUpdate.Holds] at hi
        simp [Config.update, Function.update_of_ne hij, hi]
  · rintro ⟨t, ht, hsrc, hlab, hdst, hg, hregs⟩
    refine ⟨t.toGuessRule, ⟨t, ht, rfl⟩, hsrc, hlab, hdst, fun i => ?_, ?_⟩
    · simp only [TransitionRule.toGuessRule]
      rw [hregs]
      cases hs : t.store with
      | none => simp [RegUpdate.Holds, Config.update]
      | some j =>
        by_cases hij : j = i
        · subst hij
          simp [RegUpdate.Holds, Config.update]
        · have hne : ¬(some j = some i) := fun h => hij (Option.some.inj h)
          simp [hne, RegUpdate.Holds, Config.update, Function.update_of_ne (Ne.symm hij)]
    · have h₁ := (QFFormula.evalPartial_liftOld M c.regs c'.regs p.2 t.guard).mpr hg
      have h₂ : QFFormula.evalPartial M (Fin.append c.regs c'.regs) p.2
          (storeGuard (Sig := Sig) r t.store) := by
        refine (storeGuard_iff _ _ _ _).mpr fun j hj => ?_
        rw [hregs, hj]
        simp [Config.update]
      exact ⟨fun i hi => (Finset.mem_union.mp hi).elim (h₁.1 i) (h₂.1 i), h₁.2, h₂.2⟩

theorem RegisterAutomaton.run_toGuessingRA_iff (A : RegisterAutomaton M S Q r)
    {c c' : Config Q Atom r} {w : List (S × Atom)} :
    A.toGuessingRA.Run c w c' ↔ A.Run c w c' := by
  constructor
  · intro h
    induction h with
    | nil c => exact .nil _
    | cons hs _ ih => exact .cons (A.step_toGuessingRA_iff.mp hs) ih
  · intro h
    induction h with
    | nil c => exact .nil _
    | cons hs _ ih => exact .cons (A.step_toGuessingRA_iff.mpr hs) ih

/-- **Conservative embedding: languages.** -/
theorem RegisterAutomaton.language_toGuessingRA (A : RegisterAutomaton M S Q r) :
    A.toGuessingRA.language = A.language := by
  ext w
  rw [GuessingRA.mem_language_iff, RegisterAutomaton.mem_language_iff]
  simp only [run_toGuessingRA_iff]
  rfl

/-- **Conservative embedding: unambiguity.** -/
theorem RegisterAutomaton.isUnambiguous_toGuessingRA {A : RegisterAutomaton M S Q r}
    (hA : A.IsUnambiguous) : A.toGuessingRA.IsUnambiguous := by
  have key : ∀ w cs, A.toGuessingRA.IsAcceptingRunTrace w cs → A.IsAcceptingRunTrace w cs := by
    rintro w cs ⟨⟨hlen, h0, hsteps⟩, hacc⟩
    exact ⟨⟨hlen, h0, fun i hi => A.step_toGuessingRA_iff.mp (hsteps i hi)⟩, hacc⟩
  exact fun w cs₁ cs₂ h₁ h₂ => hA w cs₁ cs₂ (key w cs₁ h₁) (key w cs₂ h₂)

/-- Index-free form of accepting run traces of automata without guessing. -/
theorem RegisterAutomaton.isAcceptingRunTrace_accTrace_iff {A : RegisterAutomaton M S Q r}
    {w : List (S × Atom)} {cs : List (Config Q Atom r)} :
    A.IsAcceptingRunTrace w cs ↔
      ∃ q₀ ∈ A.init, AccTrace A.Step (fun c => c.state ∈ A.accept) (Config.init q₀) w cs := by
  constructor
  · rintro ⟨⟨hlen, ⟨q₀, hq₀, h0⟩, hsteps⟩, hacc⟩
    exact ⟨q₀, hq₀, accTrace_iff.mpr ⟨⟨hlen, h0, hsteps⟩, hacc⟩⟩
  · rintro ⟨q₀, hq₀, ht⟩
    obtain ⟨⟨hlen, h0, hsteps⟩, hacc⟩ := accTrace_iff.mp ht
    exact ⟨⟨hlen, ⟨q₀, hq₀, h0⟩, hsteps⟩, hacc⟩

/-- Unambiguity of automata without guessing from future determinism of steps. -/
theorem RegisterAutomaton.isUnambiguous_of_step {A : RegisterAutomaton M S Q r}
    (hinit : ∀ q₁ ∈ A.init, ∀ q₂ ∈ A.init, q₁ = q₂)
    (hdet : ∀ {c c₁ c₂ : Config Q Atom r} {p : S × Atom} {v : List (S × Atom)}
      {cs₁ cs₂ : List (Config Q Atom r)}, A.Step c p c₁ → A.Step c p c₂ →
      AccTrace A.Step (fun c => c.state ∈ A.accept) c₁ v cs₁ →
      AccTrace A.Step (fun c => c.state ∈ A.accept) c₂ v cs₂ → c₁ = c₂) :
    A.IsUnambiguous := by
  intro w cs₁ cs₂ h₁ h₂
  obtain ⟨q₁, hq₁, ht₁⟩ := isAcceptingRunTrace_accTrace_iff.mp h₁
  obtain ⟨q₂, hq₂, ht₂⟩ := isAcceptingRunTrace_accTrace_iff.mp h₂
  rw [hinit q₁ hq₁ q₂ hq₂] at ht₁
  exact AccTrace.unique hdet ht₁ ht₂

/-- Deterministic register automata are unambiguous. -/
theorem RegisterAutomaton.isUnambiguous_of_isDeterministic {A : RegisterAutomaton M S Q r}
    (hdet : A.IsDeterministic) : A.IsUnambiguous := by
  refine isUnambiguous_of_step (fun q₁ h₁ q₂ h₂ => ?_)
    fun hs₁ hs₂ _ _ => step_unique_of_isDeterministic hdet hs₁ hs₂
  obtain ⟨q₀, -, hu⟩ := hdet.1
  rw [hu q₁ h₁, hu q₂ h₂]

theorem RegisterAutomaton.run_accept_iff_accFrom {A : RegisterAutomaton M S Q r}
    {c : Config Q Atom r} {w : List (S × Atom)} :
    (∃ c', A.Run c w c' ∧ c'.state ∈ A.accept) ↔
      AccFrom A.Step (fun c => c.state ∈ A.accept) c w := by
  induction w generalizing c with
  | nil =>
    constructor
    · rintro ⟨c', hr, hc⟩
      cases hr
      exact AccFrom.nil hc
    · intro h
      have hc := accFrom_nil_iff.mp h
      exact ⟨c, .nil _, hc⟩
  | cons p w ih =>
    rw [accFrom_cons_iff]
    constructor
    · rintro ⟨c', hr, hc⟩
      cases hr with
      | cons hs hr => exact ⟨_, hs, ih.mp ⟨c', hr, hc⟩⟩
    · rintro ⟨c₁, hs, h⟩
      obtain ⟨c', hr, hc⟩ := ih.mpr h
      exact ⟨c', .cons hs hr, hc⟩

theorem RegisterAutomaton.mem_language_iff_accFrom {A : RegisterAutomaton M S Q r}
    {w : List (S × Atom)} :
    w ∈ A.language ↔
      ∃ q₀ ∈ A.init, AccFrom A.Step (fun c => c.state ∈ A.accept) (Config.init q₀) w := by
  rw [RegisterAutomaton.mem_language_iff]
  exact exists_congr fun _ => and_congr_right fun _ => run_accept_iff_accFrom

end Embedding

/-! ### One-register guards over old and new registers -/

namespace GuessingURASeparation

section Guards

variable {Sig : ℕ → Type*} {Atom : Type*} {M : RelStructure Sig Atom}

/-- The guard `x = x₁` on the input and the old register. -/
def gEqOld (Sig : ℕ → Type*) : QFFormula Sig (1 + 1) := .eq none (some (Fin.castAdd 1 0))

/-- The guard `x ≠ x₁` on the input and the old register. -/
def gNeOld (Sig : ℕ → Type*) : QFFormula Sig (1 + 1) := .neg (gEqOld Sig)

/-- The guard `x = x₁'` on the input and the new register. -/
def gEqNew (Sig : ℕ → Type*) : QFFormula Sig (1 + 1) := .eq none (some (Fin.natAdd 1 0))

/-- The guard `x ≠ x₁'` on the input and the new register. -/
def gNeNew (Sig : ℕ → Type*) : QFFormula Sig (1 + 1) := .neg (gEqNew Sig)

theorem evalPartial_gEqOld {a b : Fin 1 → Option Atom} {x : Atom} :
    QFFormula.evalPartial M (Fin.append a b) x (gEqOld Sig) ↔ a 0 = some x := by
  simp only [QFFormula.evalPartial, gEqOld, QFFormula.usedRegs, QFFormula.evalTotal,
    QFFormula.evalVar, Option.toFinset_none, Option.toFinset_some, Finset.empty_union,
    Finset.mem_singleton, forall_eq, Fin.append_left]
  cases h : a 0 with
  | none => simp
  | some y => simp [eq_comm]

theorem evalPartial_gNeOld {a b : Fin 1 → Option Atom} {x : Atom} :
    QFFormula.evalPartial M (Fin.append a b) x (gNeOld Sig) ↔ ∃ y, a 0 = some y ∧ x ≠ y := by
  simp only [QFFormula.evalPartial, gNeOld, gEqOld, QFFormula.usedRegs, QFFormula.evalTotal,
    QFFormula.evalVar, Option.toFinset_none, Option.toFinset_some, Finset.empty_union,
    Finset.mem_singleton, forall_eq, Fin.append_left]
  cases h : a 0 with
  | none => simp
  | some y => simp

theorem evalPartial_gEqNew {a b : Fin 1 → Option Atom} {x : Atom} :
    QFFormula.evalPartial M (Fin.append a b) x (gEqNew Sig) ↔ b 0 = some x := by
  simp only [QFFormula.evalPartial, gEqNew, QFFormula.usedRegs, QFFormula.evalTotal,
    QFFormula.evalVar, Option.toFinset_none, Option.toFinset_some, Finset.empty_union,
    Finset.mem_singleton, forall_eq, Fin.append_right]
  cases h : b 0 with
  | none => simp
  | some y => simp [eq_comm]

theorem evalPartial_gNeNew {a b : Fin 1 → Option Atom} {x : Atom} :
    QFFormula.evalPartial M (Fin.append a b) x (gNeNew Sig) ↔ ∃ y, b 0 = some y ∧ x ≠ y := by
  simp only [QFFormula.evalPartial, gNeNew, gEqNew, QFFormula.usedRegs, QFFormula.evalTotal,
    QFFormula.evalVar, Option.toFinset_none, Option.toFinset_some, Finset.empty_union,
    Finset.mem_singleton, forall_eq, Fin.append_right]
  cases h : b 0 with
  | none => simp
  | some y => simp

theorem evalPartial_top' {n : ℕ} {a : Fin n → Option Atom} {x : Atom} :
    QFFormula.evalPartial M a x .top :=
  ⟨fun _ h => absurd h (Finset.notMem_empty _), trivial⟩

end Guards

/-- One-register valuations are determined by register `0`. -/
theorem fin1_ext {α : Type*} {a b : Fin 1 → α} (h : a 0 = b 0) : a = b :=
  funext fun i => by rw [Subsingleton.elim i 0]; exact h

/-- A permutation fixing the stored atoms fixes the configuration. -/
theorem smul_config_eq_self {Sig : ℕ → Type*} {Atom Q : Type*} [DecidableEq Atom]
    {M : RelStructure Sig Atom} {r : ℕ} (π : RelAut M) (c : Config Q Atom r)
    (h : ∀ a ∈ c.atoms, π • a = a) : π • c = c := by
  refine Config.ext rfl (funext fun i => ?_)
  change Option.map (π • ·) (c.regs i) = c.regs i
  cases hci : c.regs i with
  | none => rfl
  | some a => exact congrArg some (h a (GuessingRA.mem_atoms_iff.mpr ⟨i, hci⟩))

/-- Without guessing, configurations reachable from an initial one store only input atoms. -/
theorem atoms_subset_of_run_init {Sig : ℕ → Type*} {Atom S Q : Type*} [DecidableEq Atom]
    {M : RelStructure Sig Atom} {r : ℕ} {A : RegisterAutomaton M S Q r} {q₀ : Q}
    {w : List (S × Atom)} {c : Config Q Atom r} (h : A.Run (Config.init q₀) w c) {a : Atom}
    (ha : a ∈ c.atoms) : a ∈ w.map Prod.snd := by
  rcases RegisterAutomaton.mem_atoms_of_run h ha with h₀ | h₀
  · obtain ⟨i, hi⟩ := GuessingRA.mem_atoms_iff.mp h₀
    cases hi
  · exact h₀

/-! ### Part 2: the last-fresh language -/

section LastFresh

variable {S Atom : Type*}

/-- **Last atom fresh.** The nonempty words whose last atom does not occur earlier (the language
`L_ad` of Mottet and Quaas). -/
def lastFreshLang : Language (S × Atom) :=
  {w | ∃ t q, w = t ++ [q] ∧ q.2 ∉ t.map Prod.snd}

/-- `lastFreshLang` is the complement of `lastRepeated` among nonempty words. -/
theorem mem_lastFreshLang_iff {w : List (S × Atom)} :
    w ∈ (lastFreshLang : Language (S × Atom)) ↔
      w ≠ [] ∧ w ∉ (lastRepeated : Language (S × Atom)) := by
  constructor
  · rintro ⟨t, q, rfl, hq⟩
    exact ⟨by simp, mem_compl_lastRepeated_iff.mpr (Or.inr ⟨t, q, rfl, hq⟩)⟩
  · rintro ⟨hne, hc⟩
    rcases mem_compl_lastRepeated_iff.mp hc with h | h
    · exact absurd h hne
    · exact h

end LastFresh

/-- Control states of the unambiguous automaton for `lastFreshLang`. -/
inductive LFState
  /-- Nothing has been read. -/
  | start
  /-- A one-letter word has been read. -/
  | single
  /-- The announced last atom is stored. -/
  | track
  /-- The announced last atom has been read. -/
  | done
  deriving DecidableEq

/-- Encoding of the states as `Fin 4`. -/
def LFState.toFin : LFState → Fin 4
  | .start => 0
  | .single => 1
  | .track => 2
  | .done => 3

instance : Finite LFState :=
  Finite.of_injective LFState.toFin (by
    intro x y h
    cases x <;> cases y <;> first | rfl | exact absurd h (by decide))

section LastFreshAutomaton

variable {Atom : Type*} {Sig : ℕ → Type*} (M : RelStructure Sig Atom) (S : Type*) [Finite S]

/-- The one-register automaton with guessing for `lastFreshLang`: on the first letter either stop
(one-letter word) or guess the last atom `y ≠ x`; then wait for `y`, which must be the last letter.
-/
def lastFreshGURA : GuessingRA M S LFState 1 where
  init := {.start}
  accept := {.single, .done}
  rules := ⋃ s : S,
    {⟨.start, s, .top, fun _ => .keep, .single⟩, ⟨.start, s, gNeNew Sig, fun _ => .write, .track⟩,
      ⟨.track, s, gNeOld Sig, fun _ => .keep, .track⟩,
      ⟨.track, s, gEqOld Sig, fun _ => .keep, .done⟩}
  rules_finite := Set.finite_iUnion fun _ =>
    (((Set.finite_singleton _).insert _).insert _).insert _

variable {M S}

theorem mem_lastFreshGURA_rules {t : GuessRule LFState S Sig 1} :
    t ∈ (lastFreshGURA M S).rules ↔ ∃ s : S,
      t = ⟨.start, s, .top, fun _ => .keep, .single⟩ ∨
        t = ⟨.start, s, gNeNew Sig, fun _ => .write, .track⟩ ∨
        t = ⟨.track, s, gNeOld Sig, fun _ => .keep, .track⟩ ∨
        t = ⟨.track, s, gEqOld Sig, fun _ => .keep, .done⟩ := by
  simp [lastFreshGURA]

/-- The possible steps of `lastFreshGURA`. -/
theorem lastFreshGURA_step_cases {c c' : Config LFState Atom 1} {p : S × Atom}
    (h : (lastFreshGURA M S).Step c p c') :
    (c.state = .start ∧ c' = ⟨.single, c.regs⟩) ∨
      (c.state = .start ∧ ∃ y, p.2 ≠ y ∧ c' = ⟨.track, fun _ => some y⟩) ∨
      (c.state = .track ∧ (∃ b, c.regs 0 = some b ∧ p.2 ≠ b) ∧ c' = ⟨.track, c.regs⟩) ∨
      (c.state = .track ∧ c.regs 0 = some p.2 ∧ c' = ⟨.done, c.regs⟩) := by
  obtain ⟨t, ht, hsrc, -, hdst, hupd, hg⟩ := h
  obtain ⟨s, rfl | rfl | rfl | rfl⟩ := mem_lastFreshGURA_rules.mp ht
  · exact Or.inl ⟨hsrc.symm, Config.ext hdst.symm (fin1_ext (hupd 0))⟩
  · obtain ⟨y, hy, hne⟩ := evalPartial_gNeNew.mp hg
    exact Or.inr (Or.inl ⟨hsrc.symm, y, hne, Config.ext hdst.symm (fin1_ext hy)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hsrc.symm, evalPartial_gNeOld.mp hg,
      Config.ext hdst.symm (fin1_ext (hupd 0))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hsrc.symm, evalPartial_gEqOld.mp hg,
      Config.ext hdst.symm (fin1_ext (hupd 0))⟩))

theorem lastFreshGURA_step_start_single (regs : Fin 1 → Option Atom) (p : S × Atom) :
    (lastFreshGURA M S).Step ⟨.start, regs⟩ p ⟨.single, regs⟩ :=
  ⟨_, mem_lastFreshGURA_rules.mpr ⟨p.1, Or.inl rfl⟩, rfl, rfl, rfl, fun _ => rfl,
    evalPartial_top'⟩

theorem lastFreshGURA_step_start_track (regs : Fin 1 → Option Atom) (p : S × Atom) {y : Atom}
    (hy : p.2 ≠ y) :
    (lastFreshGURA M S).Step ⟨.start, regs⟩ p ⟨.track, fun _ => some y⟩ :=
  ⟨_, mem_lastFreshGURA_rules.mpr ⟨p.1, Or.inr (Or.inl rfl)⟩, rfl, rfl, rfl,
    fun _ => rfl, evalPartial_gNeNew.mpr ⟨y, rfl, hy⟩⟩

theorem lastFreshGURA_step_track_ne {b : Atom} (p : S × Atom) (hp : p.2 ≠ b) :
    (lastFreshGURA M S).Step ⟨.track, fun _ => some b⟩ p ⟨.track, fun _ => some b⟩ :=
  ⟨_, mem_lastFreshGURA_rules.mpr ⟨p.1, Or.inr (Or.inr (Or.inl rfl))⟩, rfl, rfl, rfl,
    fun _ => rfl, evalPartial_gNeOld.mpr ⟨b, rfl, hp⟩⟩

theorem lastFreshGURA_step_track_eq {b : Atom} (p : S × Atom) (hp : p.2 = b) :
    (lastFreshGURA M S).Step ⟨.track, fun _ => some b⟩ p ⟨.done, fun _ => some b⟩ :=
  ⟨_, mem_lastFreshGURA_rules.mpr ⟨p.1, Or.inr (Or.inr (Or.inr rfl))⟩, rfl, rfl, rfl,
    fun _ => rfl, evalPartial_gEqOld.mpr (by rw [hp])⟩

/-- No letter can be read in `single` or `done`. -/
theorem lastFreshGURA_no_step {c c' : Config LFState Atom 1} {p : S × Atom}
    (hc : c.state = .single ∨ c.state = .done) : ¬(lastFreshGURA M S).Step c p c' := by
  intro h
  rcases lastFreshGURA_step_cases h with ⟨h₁, -⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩ <;>
    rcases hc with hc | hc <;> rw [hc] at h₁ <;> cases h₁

theorem lastFreshGURA_run_stuck {c c' : Config LFState Atom 1} {w : List (S × Atom)}
    (hc : c.state = .single ∨ c.state = .done) (h : (lastFreshGURA M S).Run c w c') :
    w = [] ∧ c' = c := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hs _ => exact absurd hs (lastFreshGURA_no_step hc)

/-- From `track` with stored atom `b`, a word is accepted iff it ends with `b` and `b` does not
occur before its last letter. -/
theorem lastFreshGURA_track_iff (b : Atom) (w : List (S × Atom)) :
    (∃ c, (lastFreshGURA M S).Run ⟨.track, fun _ => some b⟩ w c ∧
        c.state ∈ (lastFreshGURA M S).accept) ↔
      ∃ t q, w = t ++ [q] ∧ q.2 = b ∧ b ∉ t.map Prod.snd := by
  induction w with
  | nil =>
    constructor
    · rintro ⟨c, hr, hc⟩
      cases hr
      simp [lastFreshGURA] at hc
    · rintro ⟨t, q, h, -⟩
      simp at h
  | cons p u ih =>
    constructor
    · rintro ⟨c, hr, hc⟩
      cases hr with
      | @cons _ c₁ _ _ _ hs hr =>
        rcases lastFreshGURA_step_cases hs with ⟨h₁, -⟩ | ⟨h₁, -⟩ | ⟨-, ⟨b', hb', hne⟩, rfl⟩ |
            ⟨-, heq, rfl⟩
        · cases h₁
        · cases h₁
        · obtain rfl : b' = b := (Option.some.inj hb').symm
          obtain ⟨t, q, rfl, hq, hb⟩ := ih.mp ⟨c, hr, hc⟩
          refine ⟨p :: t, q, rfl, hq, ?_⟩
          simp only [List.map_cons, List.mem_cons, not_or]
          exact ⟨Ne.symm hne, hb⟩
        · obtain ⟨rfl, -⟩ := lastFreshGURA_run_stuck (Or.inr rfl) hr
          exact ⟨[], p, rfl, (Option.some.inj heq).symm, by simp⟩
    · rintro ⟨t, q, h, hq, hb⟩
      cases t with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact ⟨_, .cons (lastFreshGURA_step_track_eq _ hq) (.nil _), by simp [lastFreshGURA]⟩
      | cons p' t =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        simp only [List.map_cons, List.mem_cons, not_or] at hb
        obtain ⟨c, hr, hc⟩ := ih.mpr ⟨t, q, rfl, hq, hb.2⟩
        exact ⟨c, .cons (lastFreshGURA_step_track_ne _ (Ne.symm hb.1)) hr, hc⟩

/-- `lastFreshGURA` recognizes `lastFreshLang`. -/
theorem lastFreshGURA_language :
    (lastFreshGURA M S).language = (lastFreshLang : Language (S × Atom)) := by
  ext w
  rw [GuessingRA.mem_language_iff]
  constructor
  · rintro ⟨q₀, hq₀, c, hr, hc⟩
    change q₀ = .start at hq₀
    subst hq₀
    cases hr with
    | nil => simp [lastFreshGURA, Config.init] at hc
    | @cons _ c₁ _ p u hs hr =>
      rcases lastFreshGURA_step_cases hs with ⟨-, rfl⟩ | ⟨-, y, hy, rfl⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩
      · obtain ⟨rfl, -⟩ := lastFreshGURA_run_stuck (Or.inl rfl) hr
        exact ⟨[], p, rfl, by simp⟩
      · obtain ⟨t, q, rfl, hq, hb⟩ := (lastFreshGURA_track_iff y u).mp ⟨c, hr, hc⟩
        subst hq
        refine ⟨p :: t, q, rfl, ?_⟩
        simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨Ne.symm hy, hb⟩
      · cases h₁
      · cases h₁
  · rintro ⟨t, q, rfl, hq⟩
    cases t with
    | nil =>
      exact ⟨.start, rfl, _, .cons (lastFreshGURA_step_start_single _ _) (.nil _), by
        simp [lastFreshGURA]⟩
    | cons p t =>
      simp only [List.map_cons, List.mem_cons, not_or] at hq
      obtain ⟨c, hr, hc⟩ := (lastFreshGURA_track_iff (M := M) q.2 (t ++ [q])).mpr
        ⟨t, q, rfl, rfl, hq.2⟩
      exact ⟨.start, rfl, c, .cons (lastFreshGURA_step_start_track _ _ (Ne.symm hq.1)) hr, hc⟩

/-- An accepting trace from a stuck state reads nothing. -/
theorem lastFreshGURA_accTrace_stuck {c : Config LFState Atom 1} {v : List (S × Atom)}
    {cs : List (Config LFState Atom 1)} (hc : c.state = .single ∨ c.state = .done)
    (h : AccTrace (lastFreshGURA M S).Step (fun c => c.state ∈ (lastFreshGURA M S).accept) c v
      cs) : v = [] := by
  cases h with
  | nil => rfl
  | cons hs _ => exact absurd hs (lastFreshGURA_no_step hc)

/-- An accepting trace from `track` ends with the stored atom. -/
theorem lastFreshGURA_accTrace_track {regs : Fin 1 → Option Atom} {v : List (S × Atom)}
    {cs : List (Config LFState Atom 1)}
    (h : AccTrace (lastFreshGURA M S).Step (fun c => c.state ∈ (lastFreshGURA M S).accept)
      ⟨.track, regs⟩ v cs) : ∃ t q, v = t ++ [q] ∧ regs 0 = some q.2 := by
  induction v generalizing regs cs with
  | nil =>
    cases h with
    | nil hc => simp [lastFreshGURA] at hc
  | cons p u ih =>
    cases h with
    | cons hs ht =>
      rcases lastFreshGURA_step_cases hs with ⟨h₁, -⟩ | ⟨h₁, -⟩ | ⟨-, -, rfl⟩ | ⟨-, heq, rfl⟩
      · cases h₁
      · cases h₁
      · obtain ⟨t, q, rfl, hq⟩ := ih ht
        exact ⟨p :: t, q, rfl, hq⟩
      · obtain rfl := lastFreshGURA_accTrace_stuck (Or.inr rfl) ht
        exact ⟨[], p, rfl, heq⟩

/-- `lastFreshGURA` is unambiguous: the guessed atom is pinned by the last letter. -/
theorem lastFreshGURA_isUnambiguous : (lastFreshGURA M S).IsUnambiguous := by
  refine GuessingRA.isUnambiguous_of_step (fun q₁ h₁ q₂ h₂ =>
    (Set.mem_singleton_iff.mp h₁).trans (Set.mem_singleton_iff.mp h₂).symm) ?_
  intro c c₁ c₂ p v cs₁ cs₂ hs₁ hs₂ ht₁ ht₂
  rcases lastFreshGURA_step_cases hs₁ with ⟨h₁, rfl⟩ | ⟨h₁, y₁, -, rfl⟩ |
      ⟨h₁, ⟨b₁, hb₁, hne₁⟩, rfl⟩ | ⟨h₁, heq₁, rfl⟩ <;>
    rcases lastFreshGURA_step_cases hs₂ with ⟨h₂, rfl⟩ | ⟨h₂, y₂, -, rfl⟩ |
      ⟨h₂, ⟨b₂, hb₂, hne₂⟩, rfl⟩ | ⟨h₂, heq₂, rfl⟩ <;>
    first
    | rfl
    | (rw [h₁] at h₂; cases h₂)
  · obtain rfl := lastFreshGURA_accTrace_stuck (Or.inl rfl) ht₁
    obtain ⟨t, q, h, -⟩ := lastFreshGURA_accTrace_track ht₂
    simp at h
  · obtain rfl := lastFreshGURA_accTrace_stuck (Or.inl rfl) ht₂
    obtain ⟨t, q, h, -⟩ := lastFreshGURA_accTrace_track ht₁
    simp at h
  · obtain ⟨t₁, q₁, rfl, hq₁⟩ := lastFreshGURA_accTrace_track ht₁
    obtain ⟨t₂, q₂, h, hq₂⟩ := lastFreshGURA_accTrace_track ht₂
    obtain ⟨-, rfl⟩ := List.append_singleton_inj.mp h
    have : y₁ = y₂ := Option.some.inj (hq₁.trans hq₂.symm)
    rw [this]
  · rw [hb₁] at heq₂
    exact absurd (Option.some.inj heq₂).symm hne₁
  · rw [hb₂] at heq₁
    exact absurd (Option.some.inj heq₁).symm hne₂

/-- One-register unambiguous automata with guessing. -/
def IsOneGURARecognizable {Sig : ℕ → Type*} {Atom S : Type*} (M : RelStructure Sig Atom)
    (L : Language (S × Atom)) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : GuessingRA M S Q 1), A.IsUnambiguous ∧ A.language = L

theorem IsOneGURARecognizable.toGURA {Sig : ℕ → Type*} {Atom S : Type*}
    {M : RelStructure Sig Atom} {L : Language (S × Atom)} (h : IsOneGURARecognizable M L) :
    IsGURARecognizable M L := by
  obtain ⟨Q, hQ, A, hA⟩ := h
  exact ⟨1, Nat.one_pos, Q, hQ, A, hA⟩

/-- **`lastFreshLang` is recognized by a one-register unambiguous automaton with guessing**, over
every relational structure and finite label alphabet. -/
theorem isOneRegGURA_lastFreshLang :
    IsOneGURARecognizable M (lastFreshLang : Language (S × Atom)) :=
  ⟨LFState, inferInstance, lastFreshGURA M S, lastFreshGURA_isUnambiguous,
    lastFreshGURA_language⟩

end LastFreshAutomaton

section LastFreshNotNRA

variable {S Atom : Type*}

/-- **`lastFreshLang` is not recognized without guessing.** Over infinite equality atoms and a
nonempty label alphabet, no register automaton without guessing recognizes `lastFreshLang`: after
`r + 1` distinct atoms some atom `aᵢ` is forgotten, and swapping it with a fresh last atom fixes the
configuration. -/
theorem not_isNRARecognizable_lastFreshLang [Infinite Atom] [Nonempty S] :
    ¬IsNRARecognizable (eqStructure Atom) (lastFreshLang : Language (S × Atom)) := by
  classical
  rintro ⟨r, -, Q, _, A, hA⟩
  let s₀ : S := Classical.arbitrary S
  let e := Infinite.natEmbedding Atom
  let u : List (S × Atom) := (List.range (r + 1)).map fun i => (s₀, e i)
  let z : Atom := e (r + 1)
  have hsnd : u.map Prod.snd = (List.range (r + 1)).map e := by simp [u]
  have hz : z ∉ u.map Prod.snd := by
    rw [hsnd]
    intro hmem
    obtain ⟨i, hi, hiz⟩ := List.mem_map.mp hmem
    have := e.injective hiz
    rw [List.mem_range] at hi
    omega
  have hw : u ++ [(s₀, z)] ∈ A.language := by
    rw [hA]
    exact ⟨u, (s₀, z), rfl, hz⟩
  obtain ⟨q₀, hq₀, cf, hr, hacc⟩ := (A.mem_language_iff _).mp hw
  obtain ⟨c, h₁, h₂⟩ := RegisterAutomaton.run_append_iff.mp hr
  have hcu : ∀ a ∈ c.atoms, a ∈ u.map Prod.snd := fun a ha => atoms_subset_of_run_init h₁ ha
  have hlt : c.atoms.card < ((List.range (r + 1)).map e).toFinset.card := by
    rw [List.toFinset_card_of_nodup (List.nodup_range.map e.injective)]
    simp only [List.length_map, List.length_range]
    exact Nat.lt_succ_of_le c.card_atoms_le
  obtain ⟨a, ha, hac⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [List.mem_toFinset] at ha
  have hzc : z ∉ c.atoms := fun h => hz (hcu z h)
  let π : RelAut (eqStructure Atom) := (RelAut.eqAutEquivPerm Atom).symm (Equiv.swap z a)
  have hfix : π • c = c := smul_config_eq_self π c fun b hb =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hzc (h ▸ hb)) (fun h => hac (h ▸ hb))
  have h₂' := (RegisterAutomaton.run_aut A π (c := c) (c' := cf) (w := [(s₀, z)])).mpr h₂
  rw [hfix] at h₂'
  have hact : actWord π [(s₀, z)] = [(s₀, a)] := by
    simp only [actWord_cons, actWord_nil, actLetter]
    congr 2
    exact Equiv.swap_apply_left z a
  rw [hact] at h₂'
  have hmem : u ++ [(s₀, a)] ∈ A.language :=
    (A.mem_language_iff _).mpr ⟨q₀, hq₀, π • cf, h₁.append h₂', hacc⟩
  rw [hA] at hmem
  obtain ⟨t, q, h, hq⟩ := hmem
  obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp h
  exact hq (hsnd ▸ ha)

/-- **Guessing with unambiguity beats nondeterminism without guessing.** Over infinite equality
atoms and a finite nonempty label alphabet, `lastFreshLang` is recognized by a one-register
unambiguous automaton with guessing, but by no register automaton without guessing. -/
theorem isOneRegGURA_and_not_isNRARecognizable_lastFreshLang [Infinite Atom] [Finite S]
    [Nonempty S] :
    IsOneGURARecognizable (eqStructure Atom) (lastFreshLang : Language (S × Atom)) ∧
      ¬IsNRARecognizable (eqStructure Atom) (lastFreshLang : Language (S × Atom)) :=
  ⟨isOneRegGURA_lastFreshLang, not_isNRARecognizable_lastFreshLang⟩

end LastFreshNotNRA

/-! ### Part 3: two queries on two segments -/

/-- Labels of the two-query languages: two colours and two queries. -/
inductive SeqLabel
  /-- A red letter. -/
  | red
  /-- A blue letter. -/
  | blue
  /-- The first query. -/
  | q1
  /-- The second query. -/
  | q2
  deriving DecidableEq

/-- Encoding of the labels as `Fin 4`. -/
def SeqLabel.toFin : SeqLabel → Fin 4
  | .red => 0
  | .blue => 1
  | .q1 => 2
  | .q2 => 3

instance : Finite SeqLabel :=
  Finite.of_injective SeqLabel.toFin (by
    intro x y h
    cases x <;> cases y <;> first | rfl | exact absurd h (by decide))

section LastOf

variable {L Atom : Type*} [DecidableEq Atom]

/-- The label of the last occurrence of the atom `a` in `u`, if `a` occurs in `u`. -/
def lastOf (u : List (L × Atom)) (a : Atom) : Option L :=
  (u.reverse.find? fun p => p.2 = a).map Prod.fst

theorem lastOf_append (u v : List (L × Atom)) (a : Atom) :
    lastOf (u ++ v) a = (lastOf v a).or (lastOf u a) := by
  simp only [lastOf, List.reverse_append, List.find?_append, Option.map_or]

theorem lastOf_eq_none_iff {u : List (L × Atom)} {a : Atom} :
    lastOf u a = none ↔ a ∉ u.map Prod.snd := by
  rw [lastOf, Option.map_eq_none_iff, List.find?_eq_none]
  constructor
  · intro h hmem
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hmem
    exact h y (List.mem_reverse.mpr hy) (by simp)
  · intro h y hy hya
    exact h (List.mem_map.mpr ⟨y, List.mem_reverse.mp hy, of_decide_eq_true hya⟩)

theorem lastOf_eq_some_iff {u : List (L × Atom)} {a : Atom} {c : L} :
    lastOf u a = some c ↔ ∃ u₁ u₂, u = u₁ ++ (c, a) :: u₂ ∧ a ∉ u₂.map Prod.snd := by
  rw [lastOf, Option.map_eq_some_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxa, as, bs, hrev, has⟩ := List.find?_eq_some_iff_append.mp hx
    have hxa : x.2 = a := of_decide_eq_true hxa
    refine ⟨bs.reverse, as.reverse, ?_, ?_⟩
    · have := congrArg List.reverse hrev
      rw [List.reverse_reverse] at this
      rw [this]
      simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [← hxa]
    · intro hmem
      obtain ⟨y, hy, hya⟩ := List.mem_map.mp hmem
      have := has y (List.mem_reverse.mp hy)
      simp [hya] at this
  · rintro ⟨u₁, u₂, rfl, ha⟩
    refine ⟨(c, a), List.find?_eq_some_iff_append.mpr ⟨by simp, u₂.reverse, u₁.reverse, ?_, ?_⟩,
      rfl⟩
    · simp
    · intro y hy
      have hy' : y.2 ≠ a := fun h => ha (List.mem_map.mpr ⟨y, List.mem_reverse.mp hy, h⟩)
      simp [hy']

theorem lastOf_of_forall {u : List (L × Atom)} {a : Atom} {c : L}
    (hu : ∀ p ∈ u, p.1 = c) (ha : a ∈ u.map Prod.snd) : lastOf u a = some c := by
  cases h : u.reverse.find? (fun p => p.2 = a) with
  | none =>
    have hn : lastOf u a = none := by
      unfold lastOf
      rw [h]
      rfl
    exact absurd ha (lastOf_eq_none_iff.mp hn)
  | some x =>
    rw [lastOf, h, Option.map_some, hu x (List.mem_reverse.mp (List.mem_of_find?_eq_some h))]

/-- The last label after one more letter in front. -/
theorem lastOf_cons_eq_some {p : L × Atom} {u : List (L × Atom)} {a : Atom} {c : L} :
    lastOf (p :: u) a = some c ↔
      lastOf u a = some c ∨ (lastOf u a = none ∧ p.2 = a ∧ p.1 = c) := by
  rw [show p :: u = [p] ++ u from rfl, lastOf_append]
  have h₁ : lastOf [p] a = if p.2 = a then some p.1 else none := by
    by_cases h : p.2 = a <;> simp [lastOf, h]
  rw [h₁]
  cases h : lastOf u a with
  | none =>
    by_cases hp : p.2 = a
    · simp [hp]
    · simp [hp]
  | some d => simp

end LastOf

section TwoQueryLanguages

variable {Atom : Type*}

/-- A word of red and blue letters only. -/
def IsColorSeq (u : List (SeqLabel × Atom)) : Prop :=
  ∀ p ∈ u, p.1 = .red ∨ p.1 = .blue

theorem isColorSeq_cons {p : SeqLabel × Atom} {u : List (SeqLabel × Atom)} :
    IsColorSeq (p :: u) ↔ (p.1 = .red ∨ p.1 = .blue) ∧ IsColorSeq u := by
  simp [IsColorSeq]

theorem forall_color_ne_iff {u : List (SeqLabel × Atom)} {y : Atom} :
    (∀ x ∈ u, (x.1 = .red ∨ x.1 = .blue) ∧ x.2 ≠ y) ↔ IsColorSeq u ∧ y ∉ u.map Prod.snd := by
  constructor
  · intro h
    refine ⟨fun x hx => (h x hx).1, fun hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (h x hx).2 rfl
  · rintro ⟨hc, hy⟩ x hx
    exact ⟨hc x hx, fun h => hy (List.mem_map.mpr ⟨x, hx, h⟩)⟩

/-- A colour word followed by a query letter determines its decomposition. -/
theorem query_split_inj {u u' v v' : List (SeqLabel × Atom)} {l : SeqLabel} {a a' : Atom}
    (hl : l ≠ .red ∧ l ≠ .blue) (hu : IsColorSeq u) (hu' : IsColorSeq u')
    (h : u ++ (l, a) :: v = u' ++ (l, a') :: v') : u = u' ∧ a = a' ∧ v = v' := by
  induction u generalizing u' with
  | nil =>
    cases u' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq, true_and] at h
      exact ⟨rfl, h.1, h.2⟩
    | cons p u' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rcases hu' p List.mem_cons_self with hp | hp <;> rw [← h.1] at hp
      · exact absurd hp hl.1
      · exact absurd hp hl.2
  | cons p u ih =>
    cases u' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rcases hu p List.mem_cons_self with hp | hp <;> rw [h.1] at hp
      · exact absurd hp hl.1
      · exact absurd hp hl.2
    | cons p' u' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl, rfl⟩ := ih (fun q hq => hu q (List.mem_cons_of_mem _ hq))
        (fun q hq => hu' q (List.mem_cons_of_mem _ hq)) h
      exact ⟨rfl, rfl, rfl⟩

theorem q1_split_inj {u u' v v' : List (SeqLabel × Atom)} {a a' : Atom}
    (hu : IsColorSeq u) (hu' : IsColorSeq u') (h : u ++ (.q1, a) :: v = u' ++ (.q1, a') :: v') :
    u = u' ∧ a = a' ∧ v = v' :=
  query_split_inj ⟨by decide, by decide⟩ hu hu' h

theorem q2_split_inj {u u' : List (SeqLabel × Atom)} {b b' : Atom}
    (h : u ++ [(.q2, b)] = u' ++ [(.q2, b')]) : u = u' ∧ b = b' := by
  obtain ⟨rfl, hq⟩ := List.append_singleton_inj.mp h
  exact ⟨rfl, (Prod.mk.inj hq).2⟩

variable [DecidableEq Atom]

/-- **Red in one of two segments.** The words `u₁ (q1, a) u₂ (q2, b)` with colour words `u₁, u₂`
in which the last occurrence of `a` in `u₁` is red or the last occurrence of `b` in `u₂` is red.
-/
def seqTwoQueryRedOrLang : Language (SeqLabel × Atom) :=
  {w | ∃ u₁ a u₂ b, w = u₁ ++ (.q1, a) :: (u₂ ++ [(.q2, b)]) ∧ IsColorSeq u₁ ∧ IsColorSeq u₂ ∧
    (lastOf u₁ a = some .red ∨ lastOf u₂ b = some .red)}

/-- **Blue in both segments.** The words `u₁ (q1, a) u₂ (q2, b)` with colour words `u₁, u₂` in
which the last occurrence of `a` in `u₁` and the last occurrence of `b` in `u₂` are blue. -/
def seqTwoQueryBlueAndLang : Language (SeqLabel × Atom) :=
  {w | ∃ u₁ a u₂ b, w = u₁ ++ (.q1, a) :: (u₂ ++ [(.q2, b)]) ∧ IsColorSeq u₁ ∧ IsColorSeq u₂ ∧
    lastOf u₁ a = some .blue ∧ lastOf u₂ b = some .blue}

theorem not_mem_blueAnd_of_mem_redOr {w : List (SeqLabel × Atom)}
    (h : w ∈ (seqTwoQueryRedOrLang : Language (SeqLabel × Atom))) :
    w ∉ (seqTwoQueryBlueAndLang : Language (SeqLabel × Atom)) := by
  obtain ⟨u₁, a, u₂, b, rfl, h₁, h₂, hor⟩ := h
  rintro ⟨u₁', a', u₂', b', h, h₁', -, hb₁, hb₂⟩
  obtain ⟨rfl, rfl, hrest⟩ := q1_split_inj h₁ h₁' h
  obtain ⟨rfl, rfl⟩ := q2_split_inj hrest
  rcases hor with h | h
  · rw [hb₁] at h
    cases h
  · rw [hb₂] at h
    cases h

/-- The two languages are disjoint. -/
theorem disjoint_seqTwoQuery :
    Disjoint (seqTwoQueryRedOrLang : Language (SeqLabel × Atom)) seqTwoQueryBlueAndLang := by
  rw [disjoint_iff_inf_le]
  intro w hw
  exact (not_mem_blueAnd_of_mem_redOr hw.1 hw.2).elim

end TwoQueryLanguages

/-! #### A one-register automaton without guessing for `seqTwoQueryRedOrLang` -/

/-- States of the one-register automaton for `seqTwoQueryRedOrLang`. -/
inductive ROState
  /-- Idle in the first segment. -/
  | i1
  /-- Tracking a red atom of the first segment. -/
  | t1
  /-- Skipping the second segment. -/
  | k2
  /-- Idle in the second segment. -/
  | i2
  /-- Tracking a red atom of the second segment. -/
  | t2
  /-- Both queries have been read. -/
  | fin
  deriving DecidableEq

/-- Encoding of the states as `Fin 6`. -/
def ROState.toFin : ROState → Fin 6
  | .i1 => 0
  | .t1 => 1
  | .k2 => 2
  | .i2 => 3
  | .t2 => 4
  | .fin => 5

instance : Finite ROState :=
  Finite.of_injective ROState.toFin (by
    intro x y h
    cases x <;> cases y <;> first | rfl | exact absurd h (by decide))

section RegGuards

variable {Sig : ℕ → Type*} {Atom : Type*} {M : RelStructure Sig Atom}

theorem evalPartial_regEqGuard' {a : Fin 1 → Option Atom} {x : Atom} :
    QFFormula.evalPartial M a x (regEqGuard Sig) ↔ a 0 = some x := by
  simp only [QFFormula.evalPartial, regEqGuard, QFFormula.usedRegs, QFFormula.evalTotal,
    QFFormula.evalVar, Option.toFinset_none, Option.toFinset_some, Finset.empty_union,
    Finset.mem_singleton, forall_eq]
  cases h : a 0 with
  | none => simp
  | some y => simp [eq_comm]

theorem evalPartial_regNeGuard' {a : Fin 1 → Option Atom} {x : Atom} :
    QFFormula.evalPartial M a x (regNeGuard Sig) ↔ ∃ y, a 0 = some y ∧ x ≠ y := by
  simp only [QFFormula.evalPartial, regNeGuard, regEqGuard, QFFormula.usedRegs,
    QFFormula.evalTotal, QFFormula.evalVar, Option.toFinset_none, Option.toFinset_some,
    Finset.empty_union, Finset.mem_singleton, forall_eq]
  cases h : a 0 with
  | none => simp
  | some y => simp

end RegGuards

section RedOrNRA

variable {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom)

/-- One register without guessing for `seqTwoQueryRedOrLang`: either store a red atom of the first
segment that does not recur before the first query, which must carry it, or skip the first segment
and do the same in the second segment. -/
def redOrNRA : RegisterAutomaton M SeqLabel ROState 1 where
  init := {.i1}
  accept := {.fin}
  rules := {⟨.i1, .red, .top, none, .i1⟩, ⟨.i1, .blue, .top, none, .i1⟩,
    ⟨.i1, .red, .top, some 0, .t1⟩, ⟨.i1, .q1, .top, none, .i2⟩,
    ⟨.t1, .red, regNeGuard Sig, none, .t1⟩, ⟨.t1, .blue, regNeGuard Sig, none, .t1⟩,
    ⟨.t1, .q1, regEqGuard Sig, none, .k2⟩,
    ⟨.k2, .red, .top, none, .k2⟩, ⟨.k2, .blue, .top, none, .k2⟩, ⟨.k2, .q2, .top, none, .fin⟩,
    ⟨.i2, .red, .top, none, .i2⟩, ⟨.i2, .blue, .top, none, .i2⟩,
    ⟨.i2, .red, .top, some 0, .t2⟩,
    ⟨.t2, .red, regNeGuard Sig, none, .t2⟩, ⟨.t2, .blue, regNeGuard Sig, none, .t2⟩,
    ⟨.t2, .q2, regEqGuard Sig, none, .fin⟩}
  rules_finite := Set.toFinite _

variable {M}

theorem redOrNRA_step {q : ROState} {a : Fin 1 → Option Atom} {p : SeqLabel × Atom}
    {c' : Config ROState Atom 1} :
    (redOrNRA M).Step ⟨q, a⟩ p c' ↔
      (q = .i1 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ c' = ⟨.i1, a⟩) ∨
      (q = .i1 ∧ p.1 = .red ∧ c' = ⟨.t1, fun _ => some p.2⟩) ∨
      (q = .i1 ∧ p.1 = .q1 ∧ c' = ⟨.i2, a⟩) ∨
      (q = .t1 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ (∃ y, a 0 = some y ∧ p.2 ≠ y) ∧
        c' = ⟨.t1, a⟩) ∨
      (q = .t1 ∧ p.1 = .q1 ∧ a 0 = some p.2 ∧ c' = ⟨.k2, a⟩) ∨
      (q = .k2 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ c' = ⟨.k2, a⟩) ∨
      (q = .k2 ∧ p.1 = .q2 ∧ c' = ⟨.fin, a⟩) ∨
      (q = .i2 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ c' = ⟨.i2, a⟩) ∨
      (q = .i2 ∧ p.1 = .red ∧ c' = ⟨.t2, fun _ => some p.2⟩) ∨
      (q = .t2 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ (∃ y, a 0 = some y ∧ p.2 ≠ y) ∧
        c' = ⟨.t2, a⟩) ∨
      (q = .t2 ∧ p.1 = .q2 ∧ a 0 = some p.2 ∧ c' = ⟨.fin, a⟩) := by
  constructor
  · rintro ⟨t, ht, hsrc, hlab, hdst, hg, hregs⟩
    simp only [redOrNRA, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    have hu := update_some_zero a p.2
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · exact Or.inl ⟨hsrc.symm, Or.inl hlab.symm, Config.ext hdst.symm hregs⟩
    · exact Or.inl ⟨hsrc.symm, Or.inr hlab.symm, Config.ext hdst.symm hregs⟩
    · exact Or.inr <| Or.inl ⟨hsrc.symm, hlab.symm, Config.ext hdst.symm (hregs.trans hu)⟩
    · exact Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm, hlab.symm, Config.ext hdst.symm hregs⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm, Or.inl hlab.symm,
        evalPartial_regNeGuard'.mp hg, Config.ext hdst.symm hregs⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm, Or.inr hlab.symm,
        evalPartial_regNeGuard'.mp hg, Config.ext hdst.symm hregs⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm, hlab.symm,
        evalPartial_regEqGuard'.mp hg, Config.ext hdst.symm hregs⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm,
        Or.inl hlab.symm, Config.ext hdst.symm hregs⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm,
        Or.inr hlab.symm, Config.ext hdst.symm hregs⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm,
        hlab.symm, Config.ext hdst.symm hregs⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨hsrc.symm, Or.inl hlab.symm, Config.ext hdst.symm hregs⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨hsrc.symm, Or.inr hlab.symm, Config.ext hdst.symm hregs⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inl ⟨hsrc.symm, hlab.symm, Config.ext hdst.symm (hregs.trans hu)⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inl ⟨hsrc.symm, Or.inl hlab.symm, evalPartial_regNeGuard'.mp hg,
          Config.ext hdst.symm hregs⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inl ⟨hsrc.symm, Or.inr hlab.symm, evalPartial_regNeGuard'.mp hg,
          Config.ext hdst.symm hregs⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr ⟨hsrc.symm, hlab.symm, evalPartial_regEqGuard'.mp hg,
          Config.ext hdst.symm hregs⟩
  · rintro (⟨rfl, hp, rfl⟩ | ⟨rfl, hp, rfl⟩ | ⟨rfl, hp, rfl⟩ | ⟨rfl, hp, hg, rfl⟩ |
      ⟨rfl, hp, hg, rfl⟩ | ⟨rfl, hp, rfl⟩ | ⟨rfl, hp, rfl⟩ | ⟨rfl, hp, rfl⟩ | ⟨rfl, hp, rfl⟩ |
      ⟨rfl, hp, hg, rfl⟩ | ⟨rfl, hp, hg, rfl⟩)
    · rcases hp with hp | hp
      · exact ⟨⟨.i1, .red, .top, none, .i1⟩, by simp [redOrNRA], rfl, hp.symm, rfl,
          QFFormula.evalPartial_top _ _, rfl⟩
      · exact ⟨⟨.i1, .blue, .top, none, .i1⟩, by simp [redOrNRA], rfl, hp.symm, rfl,
          QFFormula.evalPartial_top _ _, rfl⟩
    · exact ⟨⟨.i1, .red, .top, some 0, .t1⟩, by simp [redOrNRA], rfl, hp.symm, rfl,
        QFFormula.evalPartial_top _ _, (update_some_zero _ _).symm⟩
    · exact ⟨⟨.i1, .q1, .top, none, .i2⟩, by simp [redOrNRA], rfl, hp.symm, rfl,
        QFFormula.evalPartial_top _ _, rfl⟩
    · rcases hp with hp | hp
      · exact ⟨⟨.t1, .red, regNeGuard Sig, none, .t1⟩, by simp [redOrNRA], rfl, hp.symm, rfl,
          evalPartial_regNeGuard'.mpr hg, rfl⟩
      · exact ⟨⟨.t1, .blue, regNeGuard Sig, none, .t1⟩, by simp [redOrNRA], rfl, hp.symm, rfl,
          evalPartial_regNeGuard'.mpr hg, rfl⟩
    · exact ⟨⟨.t1, .q1, regEqGuard Sig, none, .k2⟩, by simp [redOrNRA], rfl, hp.symm, rfl,
        evalPartial_regEqGuard'.mpr hg, rfl⟩
    · rcases hp with hp | hp
      · exact ⟨⟨.k2, .red, .top, none, .k2⟩, by simp [redOrNRA], rfl, hp.symm, rfl,
          QFFormula.evalPartial_top _ _, rfl⟩
      · exact ⟨⟨.k2, .blue, .top, none, .k2⟩, by simp [redOrNRA], rfl, hp.symm, rfl,
          QFFormula.evalPartial_top _ _, rfl⟩
    · exact ⟨⟨.k2, .q2, .top, none, .fin⟩, by simp [redOrNRA], rfl, hp.symm, rfl,
        QFFormula.evalPartial_top _ _, rfl⟩
    · rcases hp with hp | hp
      · exact ⟨⟨.i2, .red, .top, none, .i2⟩, by simp [redOrNRA], rfl, hp.symm, rfl,
          QFFormula.evalPartial_top _ _, rfl⟩
      · exact ⟨⟨.i2, .blue, .top, none, .i2⟩, by simp [redOrNRA], rfl, hp.symm, rfl,
          QFFormula.evalPartial_top _ _, rfl⟩
    · exact ⟨⟨.i2, .red, .top, some 0, .t2⟩, by simp [redOrNRA], rfl, hp.symm, rfl,
        QFFormula.evalPartial_top _ _, (update_some_zero _ _).symm⟩
    · rcases hp with hp | hp
      · exact ⟨⟨.t2, .red, regNeGuard Sig, none, .t2⟩, by simp [redOrNRA], rfl, hp.symm, rfl,
          evalPartial_regNeGuard'.mpr hg, rfl⟩
      · exact ⟨⟨.t2, .blue, regNeGuard Sig, none, .t2⟩, by simp [redOrNRA], rfl, hp.symm, rfl,
          evalPartial_regNeGuard'.mpr hg, rfl⟩
    · exact ⟨⟨.t2, .q2, regEqGuard Sig, none, .fin⟩, by simp [redOrNRA], rfl, hp.symm, rfl,
        evalPartial_regEqGuard'.mpr hg, rfl⟩

/-- Shorthand for acceptance from a configuration of `redOrNRA`. -/
abbrev ROAcc (M : RelStructure Sig Atom) (c : Config ROState Atom 1)
    (v : List (SeqLabel × Atom)) : Prop :=
  AccFrom (redOrNRA M).Step (fun c => c.state ∈ (redOrNRA M).accept) c v

theorem roAcc_loop {T : Config ROState Atom 1} {Pcont : SeqLabel × Atom → Prop}
    {Exit : SeqLabel × Atom → Config ROState Atom 1 → Prop} (hacc : T.state ≠ .fin)
    (hstep : ∀ p c', (redOrNRA M).Step T p c' ↔ (Pcont p ∧ c' = T) ∨ Exit p c')
    {v : List (SeqLabel × Atom)} :
    ROAcc M T v ↔
      ∃ u p c' v', v = u ++ p :: v' ∧ (∀ x ∈ u, Pcont x) ∧ Exit p c' ∧ ROAcc M c' v' :=
  accFrom_loop_iff (step := (redOrNRA M).Step) (acc := fun c => c.state ∈ (redOrNRA M).accept)
    (T := T) hacc hstep

theorem roAcc_fin {a : Fin 1 → Option Atom} {v : List (SeqLabel × Atom)} :
    ROAcc M ⟨.fin, a⟩ v ↔ v = [] :=
  accFrom_stuck_iff (by simp [redOrNRA]) fun p c' h => by
    rcases redOrNRA_step.mp h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
      ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

/-- From `k2`: a colour word and the second query. -/
theorem roAcc_k2 {a : Fin 1 → Option Atom} {v : List (SeqLabel × Atom)} :
    ROAcc M ⟨.k2, a⟩ v ↔ ∃ u b, v = u ++ [(.q2, b)] ∧ IsColorSeq u := by
  rw [roAcc_loop (T := ⟨.k2, a⟩) (Pcont := fun p => p.1 = .red ∨ p.1 = .blue)
    (Exit := fun p c' => p.1 = .q2 ∧ c' = ⟨.fin, a⟩) (by simp)
    (fun p c' => by rw [redOrNRA_step]; simp)]
  constructor
  · rintro ⟨u, ⟨l, b⟩, c', v', rfl, hu, ⟨hl, rfl⟩, h⟩
    obtain rfl := roAcc_fin.mp h
    obtain rfl : l = .q2 := hl
    exact ⟨u, b, rfl, hu⟩
  · rintro ⟨u, b, rfl, hu⟩
    exact ⟨u, (.q2, b), ⟨.fin, a⟩, [], rfl, hu, ⟨rfl, rfl⟩, roAcc_fin.mpr rfl⟩

/-- From `t2` with stored `y`: a colour word avoiding `y`, then `(q2, y)`. -/
theorem roAcc_t2 {y : Atom} {v : List (SeqLabel × Atom)} :
    ROAcc M ⟨.t2, fun _ => some y⟩ v ↔
      ∃ u, v = u ++ [(.q2, y)] ∧ IsColorSeq u ∧ y ∉ u.map Prod.snd := by
  rw [roAcc_loop (T := ⟨.t2, fun _ => some y⟩)
    (Pcont := fun p => (p.1 = .red ∨ p.1 = .blue) ∧ p.2 ≠ y)
    (Exit := fun p c' => p = (.q2, y) ∧ c' = ⟨.fin, fun _ => some y⟩) (by simp)
    (fun p c' => by
      rw [redOrNRA_step]
      obtain ⟨l, x⟩ := p
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
          ⟨h, -⟩ | ⟨-, hl, ⟨y', hy', hne⟩, rfl⟩ | ⟨-, hl, hx, rfl⟩) <;> try cases h
        · obtain rfl : y = y' := Option.some.inj hy'
          exact Or.inl ⟨⟨hl, hne⟩, rfl⟩
        · obtain rfl : y = x := Option.some.inj hx
          obtain rfl : l = .q2 := hl
          exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨⟨hl, hne⟩, rfl⟩ | ⟨h, rfl⟩)
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr <| Or.inl ⟨rfl, hl, ⟨y, rfl, hne⟩, rfl⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr <| Or.inr ⟨rfl, rfl, rfl, rfl⟩)]
  constructor
  · rintro ⟨u, p, c', v', rfl, hu, ⟨rfl, rfl⟩, h⟩
    obtain rfl := roAcc_fin.mp h
    exact ⟨u, rfl, (forall_color_ne_iff.mp hu).1, (forall_color_ne_iff.mp hu).2⟩
  · rintro ⟨u, rfl, hu, hy⟩
    exact ⟨u, (.q2, y), _, [], rfl, forall_color_ne_iff.mpr ⟨hu, hy⟩, ⟨rfl, rfl⟩,
      roAcc_fin.mpr rfl⟩

/-- From `i2`: a colour word in which the atom of the second query is last red. -/
theorem roAcc_i2 [DecidableEq Atom] {a : Fin 1 → Option Atom} {v : List (SeqLabel × Atom)} :
    ROAcc M ⟨.i2, a⟩ v ↔
      ∃ u b, v = u ++ [(.q2, b)] ∧ IsColorSeq u ∧ lastOf u b = some .red := by
  rw [roAcc_loop (T := ⟨.i2, a⟩) (Pcont := fun p => p.1 = .red ∨ p.1 = .blue)
    (Exit := fun p c' => p.1 = .red ∧ c' = ⟨.t2, fun _ => some p.2⟩) (by simp)
    (fun p c' => by rw [redOrNRA_step]; simp)]
  constructor
  · rintro ⟨u, ⟨l, x⟩, c', v', rfl, hu, ⟨hl, rfl⟩, h⟩
    obtain ⟨u', rfl, hu', hx⟩ := roAcc_t2.mp h
    obtain rfl : l = .red := hl
    refine ⟨u ++ (.red, x) :: u', x, by simp, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hu p hp
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact Or.inl rfl
        · exact hu' p hp
    · exact lastOf_eq_some_iff.mpr ⟨u, u', rfl, hx⟩
  · rintro ⟨u, b, rfl, hu, hlast⟩
    obtain ⟨u₁, u₂, rfl, hb⟩ := lastOf_eq_some_iff.mp hlast
    refine ⟨u₁, (.red, b), _, u₂ ++ [(.q2, b)], by simp, fun p hp => hu p
      (List.mem_append_left _ hp), ⟨rfl, rfl⟩, roAcc_t2.mpr ⟨u₂, rfl, fun p hp => hu p
      (List.mem_append_right _ (List.mem_cons_of_mem _ hp)), hb⟩⟩

/-- From `t1` with stored `y`: a colour word avoiding `y`, the first query `(q1, y)`, then a
colour word and the second query. -/
theorem roAcc_t1 {y : Atom} {v : List (SeqLabel × Atom)} :
    ROAcc M ⟨.t1, fun _ => some y⟩ v ↔
      ∃ u v', v = u ++ (.q1, y) :: v' ∧ IsColorSeq u ∧ y ∉ u.map Prod.snd ∧
        ∃ u₂ b, v' = u₂ ++ [(.q2, b)] ∧ IsColorSeq u₂ := by
  rw [roAcc_loop (T := ⟨.t1, fun _ => some y⟩)
    (Pcont := fun p => (p.1 = .red ∨ p.1 = .blue) ∧ p.2 ≠ y)
    (Exit := fun p c' => p = (.q1, y) ∧ c' = ⟨.k2, fun _ => some y⟩) (by simp)
    (fun p c' => by
      rw [redOrNRA_step]
      obtain ⟨l, x⟩ := p
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hl, ⟨y', hy', hne⟩, rfl⟩ | ⟨-, hl, hx, rfl⟩ |
          ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> try cases h
        · obtain rfl : y = y' := Option.some.inj hy'
          exact Or.inl ⟨⟨hl, hne⟩, rfl⟩
        · obtain rfl : y = x := Option.some.inj hx
          obtain rfl : l = .q1 := hl
          exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨⟨hl, hne⟩, rfl⟩ | ⟨h, rfl⟩)
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, hl, ⟨y, rfl, hne⟩, rfl⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl, rfl⟩)]
  constructor
  · rintro ⟨u, p, c', v', rfl, hu, ⟨rfl, rfl⟩, h⟩
    exact ⟨u, v', rfl, (forall_color_ne_iff.mp hu).1, (forall_color_ne_iff.mp hu).2,
      roAcc_k2.mp h⟩
  · rintro ⟨u, v', rfl, hu, hy, h⟩
    exact ⟨u, (.q1, y), _, v', rfl, forall_color_ne_iff.mpr ⟨hu, hy⟩, ⟨rfl, rfl⟩,
      roAcc_k2.mpr h⟩

/-- From `i1`: the whole language. -/
theorem roAcc_i1 [DecidableEq Atom] {a : Fin 1 → Option Atom} {v : List (SeqLabel × Atom)} :
    ROAcc M ⟨.i1, a⟩ v ↔ v ∈ (seqTwoQueryRedOrLang : Language (SeqLabel × Atom)) := by
  rw [roAcc_loop (T := ⟨.i1, a⟩) (Pcont := fun p => p.1 = .red ∨ p.1 = .blue)
    (Exit := fun p c' => (p.1 = .red ∧ c' = ⟨.t1, fun _ => some p.2⟩) ∨
      (p.1 = .q1 ∧ c' = ⟨.i2, a⟩)) (by simp)
    (fun p c' => by rw [redOrNRA_step]; simp)]
  constructor
  · rintro ⟨u, ⟨l, x⟩, c', v', rfl, hu, (⟨hl, rfl⟩ | ⟨hl, rfl⟩), h⟩
    · obtain rfl : l = .red := hl
      obtain ⟨u', v'', rfl, hu', hx, u₂, b, rfl, hu₂⟩ := roAcc_t1.mp h
      refine ⟨u ++ (.red, x) :: u', x, u₂, b, by simp, ?_, hu₂,
        Or.inl (lastOf_eq_some_iff.mpr ⟨u, u', rfl, hx⟩)⟩
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hu p hp
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact Or.inl rfl
        · exact hu' p hp
    · obtain rfl : l = .q1 := hl
      obtain ⟨u₂, b, rfl, hu₂, hb⟩ := roAcc_i2.mp h
      exact ⟨u, x, u₂, b, rfl, hu, hu₂, Or.inr hb⟩
  · rintro ⟨u₁, x, u₂, b, rfl, hu₁, hu₂, hred | hred⟩
    · obtain ⟨w₁, w₂, rfl, hx⟩ := lastOf_eq_some_iff.mp hred
      refine ⟨w₁, (.red, x), _, w₂ ++ (.q1, x) :: (u₂ ++ [(.q2, b)]), by simp,
        fun p hp => hu₁ p (List.mem_append_left _ hp), Or.inl ⟨rfl, rfl⟩, ?_⟩
      exact roAcc_t1.mpr ⟨w₂, _, rfl, fun p hp => hu₁ p (List.mem_append_right _
        (List.mem_cons_of_mem _ hp)), hx, u₂, b, rfl, hu₂⟩
    · exact ⟨u₁, (.q1, x), _, u₂ ++ [(.q2, b)], rfl, hu₁, Or.inr ⟨rfl, rfl⟩,
        roAcc_i2.mpr ⟨u₂, b, rfl, hu₂, hred⟩⟩

/-- `redOrNRA` recognizes `seqTwoQueryRedOrLang`. -/
theorem redOrNRA_language [DecidableEq Atom] :
    (redOrNRA M).language = (seqTwoQueryRedOrLang : Language (SeqLabel × Atom)) := by
  ext w
  rw [RegisterAutomaton.mem_language_iff_accFrom]
  constructor
  · rintro ⟨q₀, hq₀, h⟩
    change q₀ = .i1 at hq₀
    subst hq₀
    exact roAcc_i1.mp h
  · exact fun h => ⟨.i1, rfl, roAcc_i1.mpr h⟩

/-- **`seqTwoQueryRedOrLang` is recognized by a one-register automaton without guessing.** -/
theorem isOneRegNRA_seqTwoQueryRedOrLang [DecidableEq Atom] :
    IsOneNRARecognizable M (seqTwoQueryRedOrLang : Language (SeqLabel × Atom)) :=
  ⟨ROState, inferInstance, redOrNRA M, redOrNRA_language⟩

end RedOrNRA

/-! #### A one-register unambiguous automaton without guessing for `seqTwoQueryBlueAndLang` -/

theorem SeqLabel.color_ne {l l' : SeqLabel} (hl : l = .red ∨ l = .blue)
    (hl' : l' ≠ .red ∧ l' ≠ .blue) : l ≠ l' := by
  rintro rfl
  rcases hl with hl | hl
  · exact hl'.1 hl
  · exact hl'.2 hl

/-- States of the one-register automaton for `seqTwoQueryBlueAndLang`. -/
inductive BAState
  /-- Idle in the first segment. -/
  | i1
  /-- Tracking a blue atom of the first segment. -/
  | t1
  /-- Idle in the second segment. -/
  | i2
  /-- Tracking a blue atom of the second segment. -/
  | t2
  /-- Both queries have been read. -/
  | fin
  deriving DecidableEq

/-- Encoding of the states as `Fin 5`. -/
def BAState.toFin : BAState → Fin 5
  | .i1 => 0
  | .t1 => 1
  | .i2 => 2
  | .t2 => 3
  | .fin => 4

instance : Finite BAState :=
  Finite.of_injective BAState.toFin (by
    intro x y h
    cases x <;> cases y <;> first | rfl | exact absurd h (by decide))

section BlueAndURA

variable {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom)

/-- One register without guessing for `seqTwoQueryBlueAndLang`: store the atom of the last blue
occurrence of the first query atom, check it at the first query, and reuse the register for the
second segment. -/
def blueAndURA : RegisterAutomaton M SeqLabel BAState 1 where
  init := {.i1}
  accept := {.fin}
  rules := {⟨.i1, .red, .top, none, .i1⟩, ⟨.i1, .blue, .top, none, .i1⟩,
    ⟨.i1, .blue, .top, some 0, .t1⟩,
    ⟨.t1, .red, regNeGuard Sig, none, .t1⟩, ⟨.t1, .blue, regNeGuard Sig, none, .t1⟩,
    ⟨.t1, .q1, regEqGuard Sig, none, .i2⟩,
    ⟨.i2, .red, .top, none, .i2⟩, ⟨.i2, .blue, .top, none, .i2⟩,
    ⟨.i2, .blue, .top, some 0, .t2⟩,
    ⟨.t2, .red, regNeGuard Sig, none, .t2⟩, ⟨.t2, .blue, regNeGuard Sig, none, .t2⟩,
    ⟨.t2, .q2, regEqGuard Sig, none, .fin⟩}
  rules_finite := Set.toFinite _

variable {M}

theorem blueAndURA_step {q : BAState} {a : Fin 1 → Option Atom} {p : SeqLabel × Atom}
    {c' : Config BAState Atom 1} :
    (blueAndURA M).Step ⟨q, a⟩ p c' ↔
      (q = .i1 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ c' = ⟨.i1, a⟩) ∨
      (q = .i1 ∧ p.1 = .blue ∧ c' = ⟨.t1, fun _ => some p.2⟩) ∨
      (q = .t1 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ (∃ y, a 0 = some y ∧ p.2 ≠ y) ∧
        c' = ⟨.t1, a⟩) ∨
      (q = .t1 ∧ p.1 = .q1 ∧ a 0 = some p.2 ∧ c' = ⟨.i2, a⟩) ∨
      (q = .i2 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ c' = ⟨.i2, a⟩) ∨
      (q = .i2 ∧ p.1 = .blue ∧ c' = ⟨.t2, fun _ => some p.2⟩) ∨
      (q = .t2 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ (∃ y, a 0 = some y ∧ p.2 ≠ y) ∧
        c' = ⟨.t2, a⟩) ∨
      (q = .t2 ∧ p.1 = .q2 ∧ a 0 = some p.2 ∧ c' = ⟨.fin, a⟩) := by
  constructor
  · rintro ⟨t, ht, hsrc, hlab, hdst, hg, hregs⟩
    simp only [blueAndURA, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    have hu := update_some_zero a p.2
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hsrc.symm, Or.inl hlab.symm, Config.ext hdst.symm hregs⟩
    · exact Or.inl ⟨hsrc.symm, Or.inr hlab.symm, Config.ext hdst.symm hregs⟩
    · exact Or.inr <| Or.inl ⟨hsrc.symm, hlab.symm, Config.ext hdst.symm (hregs.trans hu)⟩
    · exact Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm, Or.inl hlab.symm,
        evalPartial_regNeGuard'.mp hg, Config.ext hdst.symm hregs⟩
    · exact Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm, Or.inr hlab.symm,
        evalPartial_regNeGuard'.mp hg, Config.ext hdst.symm hregs⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm, hlab.symm,
        evalPartial_regEqGuard'.mp hg, Config.ext hdst.symm hregs⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm, Or.inl hlab.symm,
        Config.ext hdst.symm hregs⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm, Or.inr hlab.symm,
        Config.ext hdst.symm hregs⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm, hlab.symm,
        Config.ext hdst.symm (hregs.trans hu)⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm,
        Or.inl hlab.symm, evalPartial_regNeGuard'.mp hg, Config.ext hdst.symm hregs⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm,
        Or.inr hlab.symm, evalPartial_regNeGuard'.mp hg, Config.ext hdst.symm hregs⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨hsrc.symm,
        hlab.symm, evalPartial_regEqGuard'.mp hg, Config.ext hdst.symm hregs⟩
  · rintro (⟨rfl, hp, rfl⟩ | ⟨rfl, hp, rfl⟩ | ⟨rfl, hp, hg, rfl⟩ | ⟨rfl, hp, hg, rfl⟩ |
      ⟨rfl, hp, rfl⟩ | ⟨rfl, hp, rfl⟩ | ⟨rfl, hp, hg, rfl⟩ | ⟨rfl, hp, hg, rfl⟩)
    · rcases hp with hp | hp
      · exact ⟨⟨.i1, .red, .top, none, .i1⟩, by simp [blueAndURA], rfl, hp.symm, rfl,
          QFFormula.evalPartial_top _ _, rfl⟩
      · exact ⟨⟨.i1, .blue, .top, none, .i1⟩, by simp [blueAndURA], rfl, hp.symm, rfl,
          QFFormula.evalPartial_top _ _, rfl⟩
    · exact ⟨⟨.i1, .blue, .top, some 0, .t1⟩, by simp [blueAndURA], rfl, hp.symm, rfl,
        QFFormula.evalPartial_top _ _, (update_some_zero _ _).symm⟩
    · rcases hp with hp | hp
      · exact ⟨⟨.t1, .red, regNeGuard Sig, none, .t1⟩, by simp [blueAndURA], rfl, hp.symm,
          rfl, evalPartial_regNeGuard'.mpr hg, rfl⟩
      · exact ⟨⟨.t1, .blue, regNeGuard Sig, none, .t1⟩, by simp [blueAndURA], rfl, hp.symm,
          rfl, evalPartial_regNeGuard'.mpr hg, rfl⟩
    · exact ⟨⟨.t1, .q1, regEqGuard Sig, none, .i2⟩, by simp [blueAndURA], rfl, hp.symm, rfl,
        evalPartial_regEqGuard'.mpr hg, rfl⟩
    · rcases hp with hp | hp
      · exact ⟨⟨.i2, .red, .top, none, .i2⟩, by simp [blueAndURA], rfl, hp.symm, rfl,
          QFFormula.evalPartial_top _ _, rfl⟩
      · exact ⟨⟨.i2, .blue, .top, none, .i2⟩, by simp [blueAndURA], rfl, hp.symm, rfl,
          QFFormula.evalPartial_top _ _, rfl⟩
    · exact ⟨⟨.i2, .blue, .top, some 0, .t2⟩, by simp [blueAndURA], rfl, hp.symm, rfl,
        QFFormula.evalPartial_top _ _, (update_some_zero _ _).symm⟩
    · rcases hp with hp | hp
      · exact ⟨⟨.t2, .red, regNeGuard Sig, none, .t2⟩, by simp [blueAndURA], rfl, hp.symm,
          rfl, evalPartial_regNeGuard'.mpr hg, rfl⟩
      · exact ⟨⟨.t2, .blue, regNeGuard Sig, none, .t2⟩, by simp [blueAndURA], rfl, hp.symm,
          rfl, evalPartial_regNeGuard'.mpr hg, rfl⟩
    · exact ⟨⟨.t2, .q2, regEqGuard Sig, none, .fin⟩, by simp [blueAndURA], rfl, hp.symm, rfl,
        evalPartial_regEqGuard'.mpr hg, rfl⟩

/-- Shorthand for acceptance from a configuration of `blueAndURA`. -/
abbrev BAAcc (M : RelStructure Sig Atom) (c : Config BAState Atom 1)
    (v : List (SeqLabel × Atom)) : Prop :=
  AccFrom (blueAndURA M).Step (fun c => c.state ∈ (blueAndURA M).accept) c v

theorem baAcc_loop {T : Config BAState Atom 1} {Pcont : SeqLabel × Atom → Prop}
    {Exit : SeqLabel × Atom → Config BAState Atom 1 → Prop} (hacc : T.state ≠ .fin)
    (hstep : ∀ p c', (blueAndURA M).Step T p c' ↔ (Pcont p ∧ c' = T) ∨ Exit p c')
    {v : List (SeqLabel × Atom)} :
    BAAcc M T v ↔
      ∃ u p c' v', v = u ++ p :: v' ∧ (∀ x ∈ u, Pcont x) ∧ Exit p c' ∧ BAAcc M c' v' :=
  accFrom_loop_iff (step := (blueAndURA M).Step)
    (acc := fun c => c.state ∈ (blueAndURA M).accept) (T := T) hacc hstep

theorem baAcc_fin {a : Fin 1 → Option Atom} {v : List (SeqLabel × Atom)} :
    BAAcc M ⟨.fin, a⟩ v ↔ v = [] :=
  accFrom_stuck_iff (by simp [blueAndURA]) fun p c' h => by
    rcases blueAndURA_step.mp h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
      ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

theorem baAcc_t2 {y : Atom} {v : List (SeqLabel × Atom)} :
    BAAcc M ⟨.t2, fun _ => some y⟩ v ↔
      ∃ u, v = u ++ [(.q2, y)] ∧ IsColorSeq u ∧ y ∉ u.map Prod.snd := by
  rw [baAcc_loop (T := ⟨.t2, fun _ => some y⟩)
    (Pcont := fun p => (p.1 = .red ∨ p.1 = .blue) ∧ p.2 ≠ y)
    (Exit := fun p c' => p = (.q2, y) ∧ c' = ⟨.fin, fun _ => some y⟩) (by simp)
    (fun p c' => by
      rw [blueAndURA_step]
      obtain ⟨l, x⟩ := p
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
          ⟨-, hl, ⟨y', hy', hne⟩, rfl⟩ | ⟨-, hl, hx, rfl⟩) <;> try cases h
        · obtain rfl : y = y' := Option.some.inj hy'
          exact Or.inl ⟨⟨hl, hne⟩, rfl⟩
        · obtain rfl : y = x := Option.some.inj hx
          obtain rfl : l = .q2 := hl
          exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨⟨hl, hne⟩, rfl⟩ | ⟨h, rfl⟩)
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
            ⟨rfl, hl, ⟨y, rfl, hne⟩, rfl⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
            ⟨rfl, rfl, rfl, rfl⟩)]
  constructor
  · rintro ⟨u, p, c', v', rfl, hu, ⟨rfl, rfl⟩, h⟩
    obtain rfl := baAcc_fin.mp h
    exact ⟨u, rfl, (forall_color_ne_iff.mp hu).1, (forall_color_ne_iff.mp hu).2⟩
  · rintro ⟨u, rfl, hu, hy⟩
    exact ⟨u, (.q2, y), _, [], rfl, forall_color_ne_iff.mpr ⟨hu, hy⟩, ⟨rfl, rfl⟩,
      baAcc_fin.mpr rfl⟩

theorem baAcc_i2 [DecidableEq Atom] {a : Fin 1 → Option Atom} {v : List (SeqLabel × Atom)} :
    BAAcc M ⟨.i2, a⟩ v ↔
      ∃ u b, v = u ++ [(.q2, b)] ∧ IsColorSeq u ∧ lastOf u b = some .blue := by
  rw [baAcc_loop (T := ⟨.i2, a⟩) (Pcont := fun p => p.1 = .red ∨ p.1 = .blue)
    (Exit := fun p c' => p.1 = .blue ∧ c' = ⟨.t2, fun _ => some p.2⟩) (by simp)
    (fun p c' => by rw [blueAndURA_step]; simp)]
  constructor
  · rintro ⟨u, ⟨l, x⟩, c', v', rfl, hu, ⟨hl, rfl⟩, h⟩
    obtain ⟨u', rfl, hu', hx⟩ := baAcc_t2.mp h
    obtain rfl : l = .blue := hl
    refine ⟨u ++ (.blue, x) :: u', x, by simp, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hu p hp
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact Or.inr rfl
        · exact hu' p hp
    · exact lastOf_eq_some_iff.mpr ⟨u, u', rfl, hx⟩
  · rintro ⟨u, b, rfl, hu, hlast⟩
    obtain ⟨u₁, u₂, rfl, hb⟩ := lastOf_eq_some_iff.mp hlast
    refine ⟨u₁, (.blue, b), _, u₂ ++ [(.q2, b)], by simp, fun p hp => hu p
      (List.mem_append_left _ hp), ⟨rfl, rfl⟩, baAcc_t2.mpr ⟨u₂, rfl, fun p hp => hu p
      (List.mem_append_right _ (List.mem_cons_of_mem _ hp)), hb⟩⟩

theorem baAcc_t1 [DecidableEq Atom] {y : Atom} {v : List (SeqLabel × Atom)} :
    BAAcc M ⟨.t1, fun _ => some y⟩ v ↔
      ∃ u v', v = u ++ (.q1, y) :: v' ∧ IsColorSeq u ∧ y ∉ u.map Prod.snd ∧
        ∃ u₂ b, v' = u₂ ++ [(.q2, b)] ∧ IsColorSeq u₂ ∧ lastOf u₂ b = some .blue := by
  rw [baAcc_loop (T := ⟨.t1, fun _ => some y⟩)
    (Pcont := fun p => (p.1 = .red ∨ p.1 = .blue) ∧ p.2 ≠ y)
    (Exit := fun p c' => p = (.q1, y) ∧ c' = ⟨.i2, fun _ => some y⟩) (by simp)
    (fun p c' => by
      rw [blueAndURA_step]
      obtain ⟨l, x⟩ := p
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hl, ⟨y', hy', hne⟩, rfl⟩ | ⟨-, hl, hx, rfl⟩ |
          ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> try cases h
        · obtain rfl : y = y' := Option.some.inj hy'
          exact Or.inl ⟨⟨hl, hne⟩, rfl⟩
        · obtain rfl : y = x := Option.some.inj hx
          obtain rfl : l = .q1 := hl
          exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨⟨hl, hne⟩, rfl⟩ | ⟨h, rfl⟩)
        · exact Or.inr <| Or.inr <| Or.inl ⟨rfl, hl, ⟨y, rfl, hne⟩, rfl⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl, rfl⟩)]
  constructor
  · rintro ⟨u, p, c', v', rfl, hu, ⟨rfl, rfl⟩, h⟩
    exact ⟨u, v', rfl, (forall_color_ne_iff.mp hu).1, (forall_color_ne_iff.mp hu).2,
      baAcc_i2.mp h⟩
  · rintro ⟨u, v', rfl, hu, hy, h⟩
    exact ⟨u, (.q1, y), _, v', rfl, forall_color_ne_iff.mpr ⟨hu, hy⟩, ⟨rfl, rfl⟩,
      baAcc_i2.mpr h⟩

theorem baAcc_i1 [DecidableEq Atom] {a : Fin 1 → Option Atom} {v : List (SeqLabel × Atom)} :
    BAAcc M ⟨.i1, a⟩ v ↔ v ∈ (seqTwoQueryBlueAndLang : Language (SeqLabel × Atom)) := by
  rw [baAcc_loop (T := ⟨.i1, a⟩) (Pcont := fun p => p.1 = .red ∨ p.1 = .blue)
    (Exit := fun p c' => p.1 = .blue ∧ c' = ⟨.t1, fun _ => some p.2⟩) (by simp)
    (fun p c' => by rw [blueAndURA_step]; simp)]
  constructor
  · rintro ⟨u, ⟨l, x⟩, c', v', rfl, hu, ⟨hl, rfl⟩, h⟩
    obtain rfl : l = .blue := hl
    obtain ⟨u', v'', rfl, hu', hx, u₂, b, rfl, hu₂, hb⟩ := baAcc_t1.mp h
    refine ⟨u ++ (.blue, x) :: u', x, u₂, b, by simp, ?_, hu₂,
      lastOf_eq_some_iff.mpr ⟨u, u', rfl, hx⟩, hb⟩
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hu p hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact Or.inr rfl
      · exact hu' p hp
  · rintro ⟨u₁, x, u₂, b, rfl, hu₁, hu₂, hx, hb⟩
    obtain ⟨w₁, w₂, rfl, hxw⟩ := lastOf_eq_some_iff.mp hx
    refine ⟨w₁, (.blue, x), _, w₂ ++ (.q1, x) :: (u₂ ++ [(.q2, b)]), by simp,
      fun p hp => hu₁ p (List.mem_append_left _ hp), ⟨rfl, rfl⟩, ?_⟩
    exact baAcc_t1.mpr ⟨w₂, _, rfl, fun p hp => hu₁ p (List.mem_append_right _
      (List.mem_cons_of_mem _ hp)), hxw, u₂, b, rfl, hu₂, hb⟩

/-- `blueAndURA` recognizes `seqTwoQueryBlueAndLang`. -/
theorem blueAndURA_language [DecidableEq Atom] :
    (blueAndURA M).language = (seqTwoQueryBlueAndLang : Language (SeqLabel × Atom)) := by
  ext w
  rw [RegisterAutomaton.mem_language_iff_accFrom]
  constructor
  · rintro ⟨q₀, hq₀, h⟩
    change q₀ = .i1 at hq₀
    subst hq₀
    exact baAcc_i1.mp h
  · exact fun h => ⟨.i1, rfl, baAcc_i1.mpr h⟩

theorem blueAnd_excl_i1 {a : Fin 1 → Option Atom} {x : Atom}
    {v : List (SeqLabel × Atom)} (h₁ : BAAcc M ⟨.i1, a⟩ v)
    (h₂ : BAAcc M ⟨.t1, fun _ => some x⟩ v) : False := by
  classical
  obtain ⟨u₁, a', u₂, b, rfl, hu₁, -, hb₁, -⟩ := baAcc_i1.mp h₁
  obtain ⟨u, v', h, hu, hx, -⟩ := baAcc_t1.mp h₂
  obtain ⟨rfl, rfl, -⟩ := q1_split_inj hu₁ hu h
  rw [lastOf_eq_none_iff.mpr hx] at hb₁
  cases hb₁

theorem blueAnd_excl_i2 {a : Fin 1 → Option Atom} {x : Atom}
    {v : List (SeqLabel × Atom)} (h₁ : BAAcc M ⟨.i2, a⟩ v)
    (h₂ : BAAcc M ⟨.t2, fun _ => some x⟩ v) : False := by
  classical
  obtain ⟨u, b, rfl, -, hb⟩ := baAcc_i2.mp h₁
  obtain ⟨u', h, -, hx⟩ := baAcc_t2.mp h₂
  obtain ⟨rfl, rfl⟩ := q2_split_inj h
  rw [lastOf_eq_none_iff.mpr hx] at hb
  cases hb

/-- `blueAndURA` is unambiguous: the stored positions are the last occurrences of the query
atoms. -/
theorem blueAndURA_isUnambiguous : (blueAndURA M).IsUnambiguous := by
  classical
  refine RegisterAutomaton.isUnambiguous_of_step (fun q₁ h₁ q₂ h₂ =>
    (Set.mem_singleton_iff.mp h₁).trans (Set.mem_singleton_iff.mp h₂).symm) ?_
  rintro ⟨q, a⟩ c₁ c₂ p v cs₁ cs₂ hs₁ hs₂ ht₁ ht₂
  have hA₁ : BAAcc M c₁ v := ⟨cs₁, ht₁⟩
  have hA₂ : BAAcc M c₂ v := ⟨cs₂, ht₂⟩
  rcases blueAndURA_step.mp hs₁ with ⟨rfl, hp₁, rfl⟩ | ⟨rfl, hp₁, rfl⟩ | ⟨rfl, hp₁, -, rfl⟩ |
      ⟨rfl, hp₁, -, rfl⟩ | ⟨rfl, hp₁, rfl⟩ | ⟨rfl, hp₁, rfl⟩ | ⟨rfl, hp₁, -, rfl⟩ |
      ⟨rfl, hp₁, -, rfl⟩ <;>
    rcases blueAndURA_step.mp hs₂ with ⟨h, hp₂, rfl⟩ | ⟨h, hp₂, rfl⟩ | ⟨h, hp₂, -, rfl⟩ |
      ⟨h, hp₂, -, rfl⟩ | ⟨h, hp₂, rfl⟩ | ⟨h, hp₂, rfl⟩ | ⟨h, hp₂, -, rfl⟩ |
      ⟨h, hp₂, -, rfl⟩ <;>
    first
    | rfl
    | exact absurd h (by decide)
    | exact absurd hp₂ (SeqLabel.color_ne hp₁ ⟨by decide, by decide⟩)
    | exact absurd hp₁ (SeqLabel.color_ne hp₂ ⟨by decide, by decide⟩)
    | exact (blueAnd_excl_i1 hA₁ hA₂).elim
    | exact (blueAnd_excl_i1 hA₂ hA₁).elim
    | exact (blueAnd_excl_i2 hA₁ hA₂).elim
    | exact (blueAnd_excl_i2 hA₂ hA₁).elim

/-- One-register unambiguous automata without guessing. -/
def IsOneURARecognizable {Sig : ℕ → Type*} {Atom S : Type*} (M : RelStructure Sig Atom)
    (L : Language (S × Atom)) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : RegisterAutomaton M S Q 1), A.IsUnambiguous ∧ A.language = L

/-- **`seqTwoQueryBlueAndLang` is recognized by a one-register unambiguous automaton without
guessing.** -/
theorem isOneRegURA_seqTwoQueryBlueAndLang [DecidableEq Atom] :
    IsOneURARecognizable M (seqTwoQueryBlueAndLang : Language (SeqLabel × Atom)) :=
  ⟨BAState, inferInstance, blueAndURA M, blueAndURA_isUnambiguous, blueAndURA_language⟩

end BlueAndURA

/-! #### No unambiguous automaton without guessing separates the two languages -/

section NoURASeparator

variable {Atom : Type*}

theorem exists_index_notMem {N r : ℕ} (hN : r < N) {f : Fin N → Atom}
    (hf : Function.Injective f) {F : Finset Atom} (hF : F.card ≤ r) : ∃ k, f k ∉ F := by
  classical
  by_contra h
  have hle : (Finset.univ.image f).card ≤ F.card :=
    Finset.card_le_card fun a ha => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ha
      exact by_contra fun hk => h ⟨k, hk⟩
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin] at hle
  omega

theorem mem_configLang_of_smul_eq {Sig : ℕ → Type*} {M : RelStructure Sig Atom} {S Q : Type*}
    {r : ℕ} (U : RegisterAutomaton M S Q r) {c : Config Q Atom r} (π : RelAut M)
    (hπ : π • c = c) {v : List (S × Atom)} (hv : v ∈ U.configLang c) :
    actWord π v ∈ U.configLang c := by
  obtain ⟨cf, hr, hacc⟩ := hv
  refine ⟨π • cf, ?_, hacc⟩
  have h := (U.run_aut π (c := c) (c' := cf) (w := v)).mpr hr
  rwa [hπ] at h

theorem mem_language_of_configLang {Sig : ℕ → Type*} {M : RelStructure Sig Atom} {S Q : Type*}
    {r : ℕ} (U : RegisterAutomaton M S Q r) {u v : List (S × Atom)} {c : Config Q Atom r}
    (hc : c ∈ U.reachable u) (hv : v ∈ U.configLang c) : u ++ v ∈ U.language := by
  obtain ⟨q₀, hq₀, hr⟩ := hc
  obtain ⟨cf, hr', hacc⟩ := hv
  exact (U.mem_language_iff _).mpr ⟨q₀, hq₀, cf, hr.append hr', hacc⟩

/-- **No unambiguous separator without guessing.** Over infinite equality atoms, no unambiguous
register automaton without guessing (any number of registers, any states) accepts every word of
`seqTwoQueryRedOrLang` and no word of `seqTwoQueryBlueAndLang`.

With `N = 2r + 2` and distinct atoms `xᵢ, yₖ, x'ⱼ, y'ₖ, z₁, z₂`, let `u₁` list the red `xᵢ` then
the blue `yₖ`, and `u₂` the red `x'ⱼ` then the blue `y'ₖ`. On `u₁ (q1, xᵢ) u₂ (q2, z₂)` the
configuration `cᵢ` after `u₁` stores `xᵢ` (otherwise two swaps produce an accepted blue word); on
`u₁ (q1, z₁) u₂ (q2, x'ⱼ)` let `dⱼ` be the configuration after `u₁`. Counting pairs gives `(i, j)`
with `x'ⱼ` not stored after `u₂` on the first word and `xᵢ ∉ dⱼ`, and then `cᵢ ≠ dⱼ` both accept
`(q1, xᵢ) u₂ (q2, x'ⱼ)` after `u₁`, against unambiguity. -/
theorem not_exists_ura_separator_seqTwoQuery [DecidableEq Atom] [Infinite Atom] {Q : Type*}
    {r : ℕ} (U : RegisterAutomaton (eqStructure Atom) SeqLabel Q r) (hU : U.IsUnambiguous)
    (hRed : ∀ w ∈ (seqTwoQueryRedOrLang : Language (SeqLabel × Atom)), w ∈ U.language)
    (hBlue : ∀ w ∈ (seqTwoQueryBlueAndLang : Language (SeqLabel × Atom)), w ∉ U.language) :
    False := by
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * r + 2 := ⟨_, rfl⟩
  let e := Infinite.natEmbedding Atom
  have hne : ∀ {m n : ℕ}, m ≠ n → e m ≠ e n := fun hmn h => hmn (e.injective h)
  let x : Fin N → Atom := fun i => e i
  let y : Fin N → Atom := fun k => e (N + k)
  let x' : Fin N → Atom := fun j => e (2 * N + j)
  let y' : Fin N → Atom := fun k => e (3 * N + k)
  let z₁ : Atom := e (4 * N)
  let z₂ : Atom := e (4 * N + 1)
  have hxinj : Function.Injective x := fun i j h => Fin.ext (e.injective h)
  have hyinj : Function.Injective y := fun i j h => Fin.ext (by
    have := e.injective h
    omega)
  have hy'inj : Function.Injective y' := fun i j h => Fin.ext (by
    have := e.injective h
    omega)
  have hxy : ∀ i k, x i ≠ y k := fun i k => hne (by have := i.isLt; omega)
  have hxx' : ∀ i j, x i ≠ x' j := fun i j => hne (by have := i.isLt; omega)
  have hxy' : ∀ i k, x i ≠ y' k := fun i k => hne (by have := i.isLt; omega)
  have hxz₁ : ∀ i, x i ≠ z₁ := fun i => hne (by have := i.isLt; omega)
  have hxz₂ : ∀ i, x i ≠ z₂ := fun i => hne (by have := i.isLt; omega)
  have hyx' : ∀ k j, y k ≠ x' j := fun k j => hne (by have := k.isLt; omega)
  have hyy' : ∀ k k', y k ≠ y' k' := fun k k' => hne (by have := k.isLt; omega)
  have hyz₁ : ∀ k, y k ≠ z₁ := fun k => hne (by have := k.isLt; omega)
  have hyz₂ : ∀ k, y k ≠ z₂ := fun k => hne (by have := k.isLt; omega)
  have hx'y' : ∀ j k, x' j ≠ y' k := fun j k => hne (by have := j.isLt; omega)
  have hx'z₁ : ∀ j, x' j ≠ z₁ := fun j => hne (by have := j.isLt; omega)
  have hx'z₂ : ∀ j, x' j ≠ z₂ := fun j => hne (by have := j.isLt; omega)
  have hy'z₁ : ∀ k, y' k ≠ z₁ := fun k => hne (by have := k.isLt; omega)
  have hy'z₂ : ∀ k, y' k ≠ z₂ := fun k => hne (by have := k.isLt; omega)
  have hz : z₁ ≠ z₂ := hne (by omega)
  let reds₁ : List (SeqLabel × Atom) := (List.finRange N).map fun i => (.red, x i)
  let blues₁ : List (SeqLabel × Atom) := (List.finRange N).map fun k => (.blue, y k)
  let reds₂ : List (SeqLabel × Atom) := (List.finRange N).map fun j => (.red, x' j)
  let blues₂ : List (SeqLabel × Atom) := (List.finRange N).map fun k => (.blue, y' k)
  let u₁ := reds₁ ++ blues₁
  let u₂ := reds₂ ++ blues₂
  have hsnd : ∀ (f : Fin N → Atom) (l : SeqLabel) (t : Atom),
      t ∈ ((List.finRange N).map fun i => (l, f i)).map Prod.snd ↔ ∃ i, f i = t := by
    intro f l t
    simp
  have hlab : ∀ (f : Fin N → Atom) (l : SeqLabel),
      ∀ p ∈ (List.finRange N).map (fun i => (l, f i)), p.1 = l := by
    intro f l p hp
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
    rfl
  have hu₁ : IsColorSeq u₁ := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact Or.inl (hlab _ _ p hp)
    · exact Or.inr (hlab _ _ p hp)
  have hu₂ : IsColorSeq u₂ := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact Or.inl (hlab _ _ p hp)
    · exact Or.inr (hlab _ _ p hp)
  have hmem₁ : ∀ t, t ∈ u₁.map Prod.snd → (∃ i, x i = t) ∨ ∃ k, y k = t := by
    intro t ht
    rw [List.map_append, List.mem_append] at ht
    rcases ht with ht | ht
    · exact Or.inl ((hsnd x .red t).mp ht)
    · exact Or.inr ((hsnd y .blue t).mp ht)
  have hmem₂ : ∀ t, t ∈ u₂.map Prod.snd → (∃ j, x' j = t) ∨ ∃ k, y' k = t := by
    intro t ht
    rw [List.map_append, List.mem_append] at ht
    rcases ht with ht | ht
    · exact Or.inl ((hsnd x' .red t).mp ht)
    · exact Or.inr ((hsnd y' .blue t).mp ht)
  have hz₁u₁ : z₁ ∉ u₁.map Prod.snd := fun h => by
    rcases hmem₁ _ h with ⟨i, hi⟩ | ⟨k, hk⟩
    · exact hxz₁ i hi
    · exact hyz₁ k hk
  have hz₂u₁ : z₂ ∉ u₁.map Prod.snd := fun h => by
    rcases hmem₁ _ h with ⟨i, hi⟩ | ⟨k, hk⟩
    · exact hxz₂ i hi
    · exact hyz₂ k hk
  have hz₁u₂ : z₁ ∉ u₂.map Prod.snd := fun h => by
    rcases hmem₂ _ h with ⟨j, hj⟩ | ⟨k, hk⟩
    · exact hx'z₁ j hj
    · exact hy'z₁ k hk
  have hz₂u₂ : z₂ ∉ u₂.map Prod.snd := fun h => by
    rcases hmem₂ _ h with ⟨j, hj⟩ | ⟨k, hk⟩
    · exact hx'z₂ j hj
    · exact hy'z₂ k hk
  have hxu₂ : ∀ i, x i ∉ u₂.map Prod.snd := fun i h => by
    rcases hmem₂ _ h with ⟨j, hj⟩ | ⟨k, hk⟩
    · exact hxx' i j hj.symm
    · exact hxy' i k hk.symm
  have hyu₂ : ∀ k, y k ∉ u₂.map Prod.snd := fun k h => by
    rcases hmem₂ _ h with ⟨j, hj⟩ | ⟨k', hk⟩
    · exact hyx' k j hj.symm
    · exact hyy' k k' hk.symm
  -- last colours
  have hlast_x : ∀ i, lastOf u₁ (x i) = some .red := by
    intro i
    rw [lastOf_append, lastOf_eq_none_iff.mpr fun h => ?_, Option.none_or]
    · exact lastOf_of_forall (hlab _ _) ((hsnd x .red _).mpr ⟨i, rfl⟩)
    · obtain ⟨k, hk⟩ := (hsnd y .blue _).mp h
      exact hxy i k hk.symm
  have hlast_y : ∀ k, lastOf u₁ (y k) = some .blue := by
    intro k
    rw [lastOf_append, lastOf_of_forall (hlab _ _) ((hsnd y .blue _).mpr ⟨k, rfl⟩)]
    rfl
  have hlast_x' : ∀ j, lastOf u₂ (x' j) = some .red := by
    intro j
    rw [lastOf_append, lastOf_eq_none_iff.mpr fun h => ?_, Option.none_or]
    · exact lastOf_of_forall (hlab _ _) ((hsnd x' .red _).mpr ⟨j, rfl⟩)
    · obtain ⟨k, hk⟩ := (hsnd y' .blue _).mp h
      exact hx'y' j k hk.symm
  have hlast_y' : ∀ k, lastOf u₂ (y' k) = some .blue := by
    intro k
    rw [lastOf_append, lastOf_of_forall (hlab _ _) ((hsnd y' .blue _).mpr ⟨k, rfl⟩)]
    rfl
  -- swaps
  let sw : Atom → Atom → RelAut (eqStructure Atom) := fun a b =>
    (RelAut.eqAutEquivPerm Atom).symm (Equiv.swap a b)
  have hsw_fix : ∀ {a b : Atom} {w : List (SeqLabel × Atom)}, a ∉ w.map Prod.snd →
      b ∉ w.map Prod.snd → actWord (sw a b) w = w := fun ha hb =>
    actWord_eq_self_of_fix_wordAtoms fun t ht => by
      rw [wordAtoms, List.mem_toFinset] at ht
      exact Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ ht)) (fun h => hb (h ▸ ht))
  have hsw_cfg : ∀ {a b : Atom} {c : Config Q Atom r}, a ∉ c.atoms → b ∉ c.atoms →
      sw a b • c = c := fun ha hb => smul_config_eq_self _ _ fun t ht =>
    Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ ht)) (fun h => hb (h ▸ ht))
  have hsw_word : ∀ {a b a' b' : Atom} {l₁ l₂ : SeqLabel} {w : List (SeqLabel × Atom)},
      a ∉ w.map Prod.snd → b ∉ w.map Prod.snd →
      actWord (sw a b) ((l₁, a') :: (w ++ [(l₂, b')])) =
        (l₁, Equiv.swap a b a') :: (w ++ [(l₂, Equiv.swap a b b')]) := by
    intro a b a' b' l₁ l₂ w ha hb
    rw [actWord_cons, actWord_append, hsw_fix ha hb]
    rfl
  have hreach_atoms : ∀ {w : List (SeqLabel × Atom)} {c : Config Q Atom r},
      c ∈ U.reachable w → ∀ t ∈ c.atoms, t ∈ w.map Prod.snd := by
    rintro w c ⟨q₀, -, hr⟩ t ht
    exact atoms_subset_of_run_init hr ht
  have hblue : ∀ k k', u₁ ++ (.q1, y k) :: (u₂ ++ [(.q2, y' k')]) ∉ U.language := fun k k' =>
    hBlue _ ⟨u₁, y k, u₂, y' k', rfl, hu₁, hu₂, hlast_y k, hlast_y' k'⟩
  -- the configurations along the words `u₁ (q1, xᵢ) u₂ (q2, z₂)`
  have hw : ∀ i : Fin N, ∃ c ∈ U.reachable u₁, ∃ c', U.Run c ((.q1, x i) :: u₂) c' ∧
      [(.q2, z₂)] ∈ U.configLang c' := by
    intro i
    obtain ⟨q₀, hq₀, cf, hr, hacc⟩ := (U.mem_language_iff _).mp
      (hRed _ ⟨u₁, x i, u₂, z₂, rfl, hu₁, hu₂, Or.inl (hlast_x i)⟩)
    obtain ⟨c, h₁, h₂⟩ := RegisterAutomaton.run_append_iff.mp hr
    obtain ⟨c', h₃, h₄⟩ := RegisterAutomaton.run_append_iff.mp
      (show U.Run c (((.q1, x i) :: u₂) ++ [(.q2, z₂)]) cf from h₂)
    exact ⟨c, ⟨q₀, hq₀, h₁⟩, c', h₃, cf, h₄, hacc⟩
  choose c hc c' hc' hcf using hw
  have hc'reach : ∀ i, c' i ∈ U.reachable (u₁ ++ (.q1, x i) :: u₂) := fun i => by
    obtain ⟨q₀, hq₀, hr⟩ := hc i
    exact ⟨q₀, hq₀, hr.append (hc' i)⟩
  have hz₂c' : ∀ i, z₂ ∉ (c' i).atoms := fun i h => by
    have := hreach_atoms (hc'reach i) _ h
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at this
    rcases this with h₁ | h₁ | h₁
    · exact hz₂u₁ h₁
    · exact hxz₂ i h₁.symm
    · exact hz₂u₂ h₁
  -- Claim: `cᵢ` stores `xᵢ`.
  have hxc : ∀ i, x i ∈ (c i).atoms := by
    intro i
    by_contra hxi
    obtain ⟨k, hk⟩ := exists_index_notMem (by omega) hyinj (c i).card_atoms_le
    obtain ⟨k', hk'⟩ := exists_index_notMem (by omega) hy'inj (c' i).card_atoms_le
    have h₁ := mem_configLang_of_smul_eq U (sw z₂ (y' k')) (hsw_cfg (hz₂c' i) hk') (hcf i)
    have hact₁ : actWord (sw z₂ (y' k')) [(SeqLabel.q2, z₂)] = [(SeqLabel.q2, y' k')] := by
      simp only [actWord_cons, actWord_nil, actLetter]
      congr 2
      exact Equiv.swap_apply_left _ _
    rw [hact₁] at h₁
    obtain ⟨cf, hr, hacc⟩ := h₁
    have h₂ : (.q1, x i) :: (u₂ ++ [(.q2, y' k')]) ∈ U.configLang (c i) :=
      ⟨cf, (hc' i).append hr, hacc⟩
    have h₃ := mem_configLang_of_smul_eq U (sw (x i) (y k)) (hsw_cfg hxi hk) h₂
    rw [hsw_word (hxu₂ i) (hyu₂ k), Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (hxy' i k').symm (hyy' k k').symm] at h₃
    exact hblue k k' (mem_language_of_configLang U (hc i) h₃)
  -- the configurations along the words `u₁ (q1, z₁) u₂ (q2, x'ⱼ)`
  have hv : ∀ j : Fin N, ∃ d ∈ U.reachable u₁,
      (.q1, z₁) :: (u₂ ++ [(.q2, x' j)]) ∈ U.configLang d := by
    intro j
    obtain ⟨q₀, hq₀, cf, hr, hacc⟩ := (U.mem_language_iff _).mp
      (hRed _ ⟨u₁, z₁, u₂, x' j, rfl, hu₁, hu₂, Or.inr (hlast_x' j)⟩)
    obtain ⟨d, h₁, h₂⟩ := RegisterAutomaton.run_append_iff.mp hr
    exact ⟨d, ⟨q₀, hq₀, h₁⟩, cf, h₂, hacc⟩
  choose d hd hdlang using hv
  have hz₁d : ∀ j, z₁ ∉ (d j).atoms := fun j h => hz₁u₁ (hreach_atoms (hd j) _ h)
  -- counting
  let bad₁ : Finset (Fin N × Fin N) :=
    Finset.univ.biUnion fun i =>
      (Finset.univ.filter fun j => x' j ∈ (c' i).atoms).image fun j => (i, j)
  let bad₂ : Finset (Fin N × Fin N) :=
    Finset.univ.biUnion fun j =>
      (Finset.univ.filter fun i => x i ∈ (d j).atoms).image fun i => (i, j)
  have hx'inj : Function.Injective x' := fun i j h => Fin.ext (by
    have := e.injective h
    omega)
  have hbad₁ : bad₁.card ≤ N * r := by
    calc bad₁.card ≤ ∑ i : Fin N,
          ((Finset.univ.filter fun j => x' j ∈ (c' i).atoms).image fun j => (i, j)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin N, r := Finset.sum_le_sum fun i _ => by
          refine Finset.card_image_le.trans ?_
          calc (Finset.univ.filter fun j => x' j ∈ (c' i).atoms).card
              = ((Finset.univ.filter fun j => x' j ∈ (c' i).atoms).image x').card :=
                (Finset.card_image_of_injective _ hx'inj).symm
            _ ≤ (c' i).atoms.card := Finset.card_le_card fun a ha => by
                obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
                exact (Finset.mem_filter.mp hj).2
            _ ≤ r := (c' i).card_atoms_le
      _ = N * r := by simp
  have hbad₂ : bad₂.card ≤ N * r := by
    calc bad₂.card ≤ ∑ j : Fin N,
          ((Finset.univ.filter fun i => x i ∈ (d j).atoms).image fun i => (i, j)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin N, r := Finset.sum_le_sum fun j _ => by
          refine Finset.card_image_le.trans ?_
          calc (Finset.univ.filter fun i => x i ∈ (d j).atoms).card
              = ((Finset.univ.filter fun i => x i ∈ (d j).atoms).image x).card :=
                (Finset.card_image_of_injective _ hxinj).symm
            _ ≤ (d j).atoms.card := Finset.card_le_card fun a ha => by
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
                exact (Finset.mem_filter.mp hi).2
            _ ≤ r := (d j).card_atoms_le
      _ = N * r := by simp
  have hlt : (bad₁ ∪ bad₂).card < (Finset.univ : Finset (Fin N × Fin N)).card := by
    calc (bad₁ ∪ bad₂).card ≤ bad₁.card + bad₂.card := Finset.card_union_le _ _
      _ ≤ N * r + N * r := Nat.add_le_add hbad₁ hbad₂
      _ = N * (r + r) := (Nat.mul_add N r r).symm
      _ < N * N := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ = (Finset.univ : Finset (Fin N × Fin N)).card := by simp
  obtain ⟨⟨i, j⟩, -, hij⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hx'c' : x' j ∉ (c' i).atoms := fun h =>
    hij (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩, rfl⟩⟩))
  have hxd : x i ∉ (d j).atoms := fun h =>
    hij (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩, rfl⟩⟩))
  -- the colliding suffix after `u₁`
  have h₁ : (.q1, x i) :: (u₂ ++ [(.q2, x' j)]) ∈ U.configLang (c i) := by
    have h := mem_configLang_of_smul_eq U (sw z₂ (x' j)) (hsw_cfg (hz₂c' i) hx'c') (hcf i)
    have hact : actWord (sw z₂ (x' j)) [(SeqLabel.q2, z₂)] = [(SeqLabel.q2, x' j)] := by
      simp only [actWord_cons, actWord_nil, actLetter]
      congr 2
      exact Equiv.swap_apply_left _ _
    rw [hact] at h
    obtain ⟨cf, hr, hacc⟩ := h
    exact ⟨cf, (hc' i).append hr, hacc⟩
  have h₂ : (.q1, x i) :: (u₂ ++ [(.q2, x' j)]) ∈ U.configLang (d j) := by
    have h := mem_configLang_of_smul_eq U (sw z₁ (x i)) (hsw_cfg (hz₁d j) hxd) (hdlang j)
    rwa [hsw_word hz₁u₂ (hxu₂ i), Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (hx'z₁ j) (hxx' i j).symm] at h
  have hne' : c i ≠ d j := fun h => hxd (h ▸ hxc i)
  exact Set.disjoint_left.mp
    (configLang_disjoint_of_isUnambiguous hU (hc i) (hd j) hne') h₁ h₂

end NoURASeparator

/-! #### A one-register unambiguous automaton with guessing for `seqTwoQueryRedOrLang` -/

/-- States of the one-register automaton with guessing for `seqTwoQueryRedOrLang`. -/
inductive GState
  /-- Nothing has been read. -/
  | s1
  /-- Idle in the first segment after its first letter. -/
  | i1
  /-- Waiting for the first query with an atom that must not occur again before it: one guessed on
  the first letter, different from that letter's atom, or one read on a blue letter. -/
  | tx
  /-- Waiting for the first query with a red atom that must not occur again before it. -/
  | tr
  /-- Skipping the second segment. -/
  | k2
  /-- Idle in the second segment. -/
  | i2
  /-- Tracking a red atom of the second segment. -/
  | t2
  /-- Both queries have been read. -/
  | fin
  deriving DecidableEq

/-- Encoding of the states as `Fin 8`. -/
def GState.toFin : GState → Fin 8
  | .s1 => 0
  | .i1 => 1
  | .tx => 2
  | .tr => 3
  | .k2 => 4
  | .i2 => 5
  | .t2 => 6
  | .fin => 7

instance : Finite GState :=
  Finite.of_injective GState.toFin (by
    intro x y h
    cases x <;> cases y <;> first | rfl | exact absurd h (by decide))

section RedOrGURA

variable {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom)

/-- One register with guessing for `seqTwoQueryRedOrLang`, unambiguously. In the first segment
exactly one of three cases holds for the first query atom `a`: it does not occur (guess `a` on the
first letter, or the segment is empty), its last occurrence is red, or its last occurrence is blue
(store it there). In the red case the second segment is skipped; otherwise the automaton checks
that the last occurrence of the second query atom in the second segment is red. -/
def gRedOrGURA : GuessingRA M SeqLabel GState 1 where
  init := {.s1}
  accept := {.fin}
  rules := {⟨.s1, .red, gNeNew Sig, fun _ => .write, .tx⟩,
    ⟨.s1, .blue, gNeNew Sig, fun _ => .write, .tx⟩,
    ⟨.s1, .red, .top, fun _ => .keep, .i1⟩,
    ⟨.s1, .blue, .top, fun _ => .keep, .i1⟩,
    ⟨.s1, .red, gEqNew Sig, fun _ => .write, .tr⟩,
    ⟨.s1, .blue, gEqNew Sig, fun _ => .write, .tx⟩,
    ⟨.s1, .q1, .top, fun _ => .keep, .i2⟩,
    ⟨.i1, .red, .top, fun _ => .keep, .i1⟩,
    ⟨.i1, .blue, .top, fun _ => .keep, .i1⟩,
    ⟨.i1, .red, gEqNew Sig, fun _ => .write, .tr⟩,
    ⟨.i1, .blue, gEqNew Sig, fun _ => .write, .tx⟩,
    ⟨.tx, .red, gNeOld Sig, fun _ => .keep, .tx⟩,
    ⟨.tx, .blue, gNeOld Sig, fun _ => .keep, .tx⟩,
    ⟨.tx, .q1, gEqOld Sig, fun _ => .keep, .i2⟩,
    ⟨.tr, .red, gNeOld Sig, fun _ => .keep, .tr⟩,
    ⟨.tr, .blue, gNeOld Sig, fun _ => .keep, .tr⟩,
    ⟨.tr, .q1, gEqOld Sig, fun _ => .keep, .k2⟩,
    ⟨.k2, .red, .top, fun _ => .keep, .k2⟩,
    ⟨.k2, .blue, .top, fun _ => .keep, .k2⟩,
    ⟨.k2, .q2, .top, fun _ => .keep, .fin⟩,
    ⟨.i2, .red, .top, fun _ => .keep, .i2⟩,
    ⟨.i2, .blue, .top, fun _ => .keep, .i2⟩,
    ⟨.i2, .red, gEqNew Sig, fun _ => .write, .t2⟩,
    ⟨.t2, .red, gNeOld Sig, fun _ => .keep, .t2⟩,
    ⟨.t2, .blue, gNeOld Sig, fun _ => .keep, .t2⟩,
    ⟨.t2, .q2, gEqOld Sig, fun _ => .keep, .fin⟩}
  rules_finite := Set.toFinite _

variable {M}

theorem gRedOr_step_mp {q : GState} {a : Fin 1 → Option Atom} {p : SeqLabel × Atom}
    {c' : Config GState Atom 1} (h : (gRedOrGURA M).Step ⟨q, a⟩ p c') :
      (q = .s1 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ ∃ y, p.2 ≠ y ∧ c' = ⟨.tx, fun _ => some y⟩) ∨
      (q = .s1 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ c' = ⟨.i1, a⟩) ∨
      (q = .s1 ∧ p.1 = .red ∧ c' = ⟨.tr, fun _ => some p.2⟩) ∨
      (q = .s1 ∧ p.1 = .blue ∧ c' = ⟨.tx, fun _ => some p.2⟩) ∨
      (q = .s1 ∧ p.1 = .q1 ∧ c' = ⟨.i2, a⟩) ∨
      (q = .i1 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ c' = ⟨.i1, a⟩) ∨
      (q = .i1 ∧ p.1 = .red ∧ c' = ⟨.tr, fun _ => some p.2⟩) ∨
      (q = .i1 ∧ p.1 = .blue ∧ c' = ⟨.tx, fun _ => some p.2⟩) ∨
      (q = .tx ∧ (p.1 = .red ∨ p.1 = .blue) ∧ (∃ y, a 0 = some y ∧ p.2 ≠ y) ∧ c' = ⟨.tx, a⟩) ∨
      (q = .tx ∧ p.1 = .q1 ∧ a 0 = some p.2 ∧ c' = ⟨.i2, a⟩) ∨
      (q = .tr ∧ (p.1 = .red ∨ p.1 = .blue) ∧ (∃ y, a 0 = some y ∧ p.2 ≠ y) ∧ c' = ⟨.tr, a⟩) ∨
      (q = .tr ∧ p.1 = .q1 ∧ a 0 = some p.2 ∧ c' = ⟨.k2, a⟩) ∨
      (q = .k2 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ c' = ⟨.k2, a⟩) ∨
      (q = .k2 ∧ p.1 = .q2 ∧ c' = ⟨.fin, a⟩) ∨
      (q = .i2 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ c' = ⟨.i2, a⟩) ∨
      (q = .i2 ∧ p.1 = .red ∧ c' = ⟨.t2, fun _ => some p.2⟩) ∨
      (q = .t2 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ (∃ y, a 0 = some y ∧ p.2 ≠ y) ∧ c' = ⟨.t2, a⟩) ∨
      (q = .t2 ∧ p.1 = .q2 ∧ a 0 = some p.2 ∧ c' = ⟨.fin, a⟩) := by
  obtain ⟨t, ht, hsrc, hlab, hdst, hupd, hg⟩ := h
  simp only [gRedOrGURA, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨y, hy, hne⟩ := evalPartial_gNeNew.mp hg
    exact Or.inl ⟨hsrc.symm, Or.inl hlab.symm, y, hne, Config.ext hdst.symm (fin1_ext hy)⟩
  · obtain ⟨y, hy, hne⟩ := evalPartial_gNeNew.mp hg
    exact Or.inl ⟨hsrc.symm, Or.inr hlab.symm, y, hne, Config.ext hdst.symm (fin1_ext hy)⟩
  · exact Or.inr <| Or.inl ⟨hsrc.symm, Or.inl hlab.symm, Config.ext hdst.symm (fin1_ext (hupd 0))⟩
  · exact Or.inr <| Or.inl ⟨hsrc.symm, Or.inr hlab.symm, Config.ext hdst.symm (fin1_ext (hupd 0))⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm, hlab.symm,
      Config.ext hdst.symm (fin1_ext (evalPartial_gEqNew.mp hg))⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm, hlab.symm,
      Config.ext hdst.symm (fin1_ext (evalPartial_gEqNew.mp hg))⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm, hlab.symm,
      Config.ext hdst.symm (fin1_ext (hupd 0))⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm, Or.inl hlab.symm,
      Config.ext hdst.symm (fin1_ext (hupd 0))⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm, Or.inr hlab.symm,
      Config.ext hdst.symm (fin1_ext (hupd 0))⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm,
      hlab.symm, Config.ext hdst.symm (fin1_ext (evalPartial_gEqNew.mp hg))⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm,
      hlab.symm, Config.ext hdst.symm (fin1_ext (evalPartial_gEqNew.mp hg))⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨hsrc.symm, Or.inl hlab.symm, evalPartial_gNeOld.mp hg,
      Config.ext hdst.symm (fin1_ext (hupd 0))⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨hsrc.symm, Or.inr hlab.symm, evalPartial_gNeOld.mp hg,
      Config.ext hdst.symm (fin1_ext (hupd 0))⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inl ⟨hsrc.symm, hlab.symm, evalPartial_gEqOld.mp hg,
      Config.ext hdst.symm (fin1_ext (hupd 0))⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm, Or.inl hlab.symm, evalPartial_gNeOld.mp hg,
      Config.ext hdst.symm (fin1_ext (hupd 0))⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm, Or.inr hlab.symm, evalPartial_gNeOld.mp hg,
      Config.ext hdst.symm (fin1_ext (hupd 0))⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm, hlab.symm, evalPartial_gEqOld.mp hg,
      Config.ext hdst.symm (fin1_ext (hupd 0))⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm, Or.inl hlab.symm,
      Config.ext hdst.symm (fin1_ext (hupd 0))⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm, Or.inr hlab.symm,
      Config.ext hdst.symm (fin1_ext (hupd 0))⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm, hlab.symm,
      Config.ext hdst.symm (fin1_ext (hupd 0))⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm,
      Or.inl hlab.symm, Config.ext hdst.symm (fin1_ext (hupd 0))⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm,
      Or.inr hlab.symm, Config.ext hdst.symm (fin1_ext (hupd 0))⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hsrc.symm,
      hlab.symm, Config.ext hdst.symm (fin1_ext (evalPartial_gEqNew.mp hg))⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨hsrc.symm, Or.inl hlab.symm, evalPartial_gNeOld.mp hg,
      Config.ext hdst.symm (fin1_ext (hupd 0))⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨hsrc.symm, Or.inr hlab.symm, evalPartial_gNeOld.mp hg,
      Config.ext hdst.symm (fin1_ext (hupd 0))⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      ⟨hsrc.symm, hlab.symm, evalPartial_gEqOld.mp hg, Config.ext hdst.symm (fin1_ext (hupd 0))⟩

theorem gRedOr_step_mpr {q : GState} {a : Fin 1 → Option Atom} {p : SeqLabel × Atom}
    {c' : Config GState Atom 1} (h :
      (q = .s1 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ ∃ y, p.2 ≠ y ∧ c' = ⟨.tx, fun _ => some y⟩) ∨
      (q = .s1 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ c' = ⟨.i1, a⟩) ∨
      (q = .s1 ∧ p.1 = .red ∧ c' = ⟨.tr, fun _ => some p.2⟩) ∨
      (q = .s1 ∧ p.1 = .blue ∧ c' = ⟨.tx, fun _ => some p.2⟩) ∨
      (q = .s1 ∧ p.1 = .q1 ∧ c' = ⟨.i2, a⟩) ∨
      (q = .i1 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ c' = ⟨.i1, a⟩) ∨
      (q = .i1 ∧ p.1 = .red ∧ c' = ⟨.tr, fun _ => some p.2⟩) ∨
      (q = .i1 ∧ p.1 = .blue ∧ c' = ⟨.tx, fun _ => some p.2⟩) ∨
      (q = .tx ∧ (p.1 = .red ∨ p.1 = .blue) ∧ (∃ y, a 0 = some y ∧ p.2 ≠ y) ∧ c' = ⟨.tx, a⟩) ∨
      (q = .tx ∧ p.1 = .q1 ∧ a 0 = some p.2 ∧ c' = ⟨.i2, a⟩) ∨
      (q = .tr ∧ (p.1 = .red ∨ p.1 = .blue) ∧ (∃ y, a 0 = some y ∧ p.2 ≠ y) ∧ c' = ⟨.tr, a⟩) ∨
      (q = .tr ∧ p.1 = .q1 ∧ a 0 = some p.2 ∧ c' = ⟨.k2, a⟩) ∨
      (q = .k2 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ c' = ⟨.k2, a⟩) ∨
      (q = .k2 ∧ p.1 = .q2 ∧ c' = ⟨.fin, a⟩) ∨
      (q = .i2 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ c' = ⟨.i2, a⟩) ∨
      (q = .i2 ∧ p.1 = .red ∧ c' = ⟨.t2, fun _ => some p.2⟩) ∨
      (q = .t2 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ (∃ y, a 0 = some y ∧ p.2 ≠ y) ∧ c' = ⟨.t2, a⟩) ∨
      (q = .t2 ∧ p.1 = .q2 ∧ a 0 = some p.2 ∧ c' = ⟨.fin, a⟩)) :
    (gRedOrGURA M).Step ⟨q, a⟩ p c' := by
  rcases h with ⟨rfl, hp, y, hne, rfl⟩ | ⟨rfl, hp, rfl⟩ | ⟨rfl, hp, rfl⟩ | ⟨rfl, hp, rfl⟩ | ⟨rfl,
      hp, rfl⟩ | ⟨rfl, hp, rfl⟩ | ⟨rfl, hp, rfl⟩ | ⟨rfl, hp, rfl⟩ | ⟨rfl, hp, hg, rfl⟩ | ⟨rfl, hp,
      hg, rfl⟩ | ⟨rfl, hp, hg, rfl⟩ | ⟨rfl, hp, hg, rfl⟩ | ⟨rfl, hp, rfl⟩ | ⟨rfl, hp, rfl⟩ | ⟨rfl,
      hp, rfl⟩ | ⟨rfl, hp, rfl⟩ | ⟨rfl, hp, hg, rfl⟩ | ⟨rfl, hp, hg, rfl⟩
  · rcases hp with hp | hp
    · exact ⟨⟨.s1, .red, gNeNew Sig, fun _ => .write, .tx⟩, Or.inl rfl, rfl, hp.symm, rfl,
        fun _ => rfl, evalPartial_gNeNew.mpr ⟨y, rfl, hne⟩⟩
    · exact ⟨⟨.s1, .blue, gNeNew Sig, fun _ => .write, .tx⟩, Or.inr <| Or.inl rfl, rfl, hp.symm,
        rfl, fun _ => rfl, evalPartial_gNeNew.mpr ⟨y, rfl, hne⟩⟩
  · rcases hp with hp | hp
    · exact ⟨⟨.s1, .red, .top, fun _ => .keep, .i1⟩, Or.inr <| Or.inr <| Or.inl rfl, rfl, hp.symm,
        rfl, fun _ => rfl, evalPartial_top'⟩
    · exact ⟨⟨.s1, .blue, .top, fun _ => .keep, .i1⟩, Or.inr <| Or.inr <| Or.inr <| Or.inl rfl,
        rfl, hp.symm, rfl, fun _ => rfl, evalPartial_top'⟩
  · exact ⟨⟨.s1, .red, gEqNew Sig, fun _ => .write, .tr⟩, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl rfl, rfl, hp.symm, rfl, fun _ => rfl, evalPartial_gEqNew.mpr rfl⟩
  · exact ⟨⟨.s1, .blue, gEqNew Sig, fun _ => .write, .tx⟩, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inl rfl, rfl, hp.symm, rfl, fun _ => rfl, evalPartial_gEqNew.mpr rfl⟩
  · exact ⟨⟨.s1, .q1, .top, fun _ => .keep, .i2⟩, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inl rfl, rfl, hp.symm, rfl, fun _ => rfl, evalPartial_top'⟩
  · rcases hp with hp | hp
    · exact ⟨⟨.i1, .red, .top, fun _ => .keep, .i1⟩, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inl rfl, rfl, hp.symm, rfl, fun _ => rfl, evalPartial_top'⟩
    · exact ⟨⟨.i1, .blue, .top, fun _ => .keep, .i1⟩, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl, rfl, hp.symm, rfl, fun _ => rfl,
        evalPartial_top'⟩
  · exact ⟨⟨.i1, .red, gEqNew Sig, fun _ => .write, .tr⟩, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl, rfl, hp.symm, rfl,
      fun _ => rfl, evalPartial_gEqNew.mpr rfl⟩
  · exact ⟨⟨.i1, .blue, gEqNew Sig, fun _ => .write, .tx⟩, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl, rfl, hp.symm, rfl,
      fun _ => rfl, evalPartial_gEqNew.mpr rfl⟩
  · rcases hp with hp | hp
    · exact ⟨⟨.tx, .red, gNeOld Sig, fun _ => .keep, .tx⟩, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl, rfl,
        hp.symm, rfl, fun _ => rfl, evalPartial_gNeOld.mpr hg⟩
    · exact ⟨⟨.tx, .blue, gNeOld Sig, fun _ => .keep, .tx⟩, Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inl rfl, rfl, hp.symm, rfl, fun _ => rfl, evalPartial_gNeOld.mpr hg⟩
  · exact ⟨⟨.tx, .q1, gEqOld Sig, fun _ => .keep, .i2⟩, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl rfl, rfl, hp.symm, rfl, fun _ => rfl, evalPartial_gEqOld.mpr hg⟩
  · rcases hp with hp | hp
    · exact ⟨⟨.tr, .red, gNeOld Sig, fun _ => .keep, .tr⟩, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inl rfl, rfl, hp.symm, rfl, fun _ => rfl, evalPartial_gNeOld.mpr hg⟩
    · exact ⟨⟨.tr, .blue, gNeOld Sig, fun _ => .keep, .tr⟩, Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inl rfl, rfl, hp.symm, rfl, fun _ => rfl,
        evalPartial_gNeOld.mpr hg⟩
  · exact ⟨⟨.tr, .q1, gEqOld Sig, fun _ => .keep, .k2⟩, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inl rfl, rfl, hp.symm, rfl, fun _ => rfl,
      evalPartial_gEqOld.mpr hg⟩
  · rcases hp with hp | hp
    · exact ⟨⟨.k2, .red, .top, fun _ => .keep, .k2⟩, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl, rfl, hp.symm, rfl, fun _ => rfl,
        evalPartial_top'⟩
    · exact ⟨⟨.k2, .blue, .top, fun _ => .keep, .k2⟩, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl, rfl, hp.symm, rfl,
        fun _ => rfl, evalPartial_top'⟩
  · exact ⟨⟨.k2, .q2, .top, fun _ => .keep, .fin⟩, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl, rfl, hp.symm, rfl,
      fun _ => rfl, evalPartial_top'⟩
  · rcases hp with hp | hp
    · exact ⟨⟨.i2, .red, .top, fun _ => .keep, .i2⟩, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl, rfl,
        hp.symm, rfl, fun _ => rfl, evalPartial_top'⟩
    · exact ⟨⟨.i2, .blue, .top, fun _ => .keep, .i2⟩, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inl rfl, rfl, hp.symm, rfl, fun _ => rfl, evalPartial_top'⟩
  · exact ⟨⟨.i2, .red, gEqNew Sig, fun _ => .write, .t2⟩, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl rfl, rfl, hp.symm, rfl, fun _ => rfl, evalPartial_gEqNew.mpr rfl⟩
  · rcases hp with hp | hp
    · exact ⟨⟨.t2, .red, gNeOld Sig, fun _ => .keep, .t2⟩, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inl rfl, rfl, hp.symm, rfl, fun _ => rfl, evalPartial_gNeOld.mpr hg⟩
    · exact ⟨⟨.t2, .blue, gNeOld Sig, fun _ => .keep, .t2⟩, Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inl rfl, rfl, hp.symm, rfl, fun _ => rfl,
        evalPartial_gNeOld.mpr hg⟩
  · exact ⟨⟨.t2, .q2, gEqOld Sig, fun _ => .keep, .fin⟩, Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| rfl, rfl, hp.symm, rfl, fun _ => rfl, evalPartial_gEqOld.mpr hg⟩

theorem gRedOr_step {q : GState} {a : Fin 1 → Option Atom} {p : SeqLabel × Atom}
    {c' : Config GState Atom 1} :
    (gRedOrGURA M).Step ⟨q, a⟩ p c' ↔
      (q = .s1 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ ∃ y, p.2 ≠ y ∧ c' = ⟨.tx, fun _ => some y⟩) ∨
      (q = .s1 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ c' = ⟨.i1, a⟩) ∨
      (q = .s1 ∧ p.1 = .red ∧ c' = ⟨.tr, fun _ => some p.2⟩) ∨
      (q = .s1 ∧ p.1 = .blue ∧ c' = ⟨.tx, fun _ => some p.2⟩) ∨
      (q = .s1 ∧ p.1 = .q1 ∧ c' = ⟨.i2, a⟩) ∨
      (q = .i1 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ c' = ⟨.i1, a⟩) ∨
      (q = .i1 ∧ p.1 = .red ∧ c' = ⟨.tr, fun _ => some p.2⟩) ∨
      (q = .i1 ∧ p.1 = .blue ∧ c' = ⟨.tx, fun _ => some p.2⟩) ∨
      (q = .tx ∧ (p.1 = .red ∨ p.1 = .blue) ∧ (∃ y, a 0 = some y ∧ p.2 ≠ y) ∧ c' = ⟨.tx, a⟩) ∨
      (q = .tx ∧ p.1 = .q1 ∧ a 0 = some p.2 ∧ c' = ⟨.i2, a⟩) ∨
      (q = .tr ∧ (p.1 = .red ∨ p.1 = .blue) ∧ (∃ y, a 0 = some y ∧ p.2 ≠ y) ∧ c' = ⟨.tr, a⟩) ∨
      (q = .tr ∧ p.1 = .q1 ∧ a 0 = some p.2 ∧ c' = ⟨.k2, a⟩) ∨
      (q = .k2 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ c' = ⟨.k2, a⟩) ∨
      (q = .k2 ∧ p.1 = .q2 ∧ c' = ⟨.fin, a⟩) ∨
      (q = .i2 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ c' = ⟨.i2, a⟩) ∨
      (q = .i2 ∧ p.1 = .red ∧ c' = ⟨.t2, fun _ => some p.2⟩) ∨
      (q = .t2 ∧ (p.1 = .red ∨ p.1 = .blue) ∧ (∃ y, a 0 = some y ∧ p.2 ≠ y) ∧ c' = ⟨.t2, a⟩) ∨
      (q = .t2 ∧ p.1 = .q2 ∧ a 0 = some p.2 ∧ c' = ⟨.fin, a⟩) :=
  ⟨gRedOr_step_mp, gRedOr_step_mpr⟩

/-- Shorthand for acceptance from a configuration of `gRedOrGURA`. -/
abbrev GAcc (M : RelStructure Sig Atom) (c : Config GState Atom 1)
    (v : List (SeqLabel × Atom)) : Prop :=
  AccFrom (gRedOrGURA M).Step (fun c => c.state ∈ (gRedOrGURA M).accept) c v

theorem gAcc_loop {T : Config GState Atom 1} {Pcont : SeqLabel × Atom → Prop}
    {Exit : SeqLabel × Atom → Config GState Atom 1 → Prop} (hacc : T.state ≠ .fin)
    (hstep : ∀ p c', (gRedOrGURA M).Step T p c' ↔ (Pcont p ∧ c' = T) ∨ Exit p c')
    {v : List (SeqLabel × Atom)} :
    GAcc M T v ↔
      ∃ u p c' v', v = u ++ p :: v' ∧ (∀ x ∈ u, Pcont x) ∧ Exit p c' ∧ GAcc M c' v' :=
  accFrom_loop_iff (step := (gRedOrGURA M).Step)
    (acc := fun c => c.state ∈ (gRedOrGURA M).accept) (T := T) hacc hstep

theorem gAcc_fin {a : Fin 1 → Option Atom} {v : List (SeqLabel × Atom)} :
    GAcc M ⟨.fin, a⟩ v ↔ v = [] :=
  accFrom_stuck_iff (by simp [gRedOrGURA]) fun p c' h => by
    rcases gRedOr_step.mp h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
      ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
      ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

theorem gAcc_k2 {a : Fin 1 → Option Atom} {v : List (SeqLabel × Atom)} :
    GAcc M ⟨.k2, a⟩ v ↔ ∃ u b, v = u ++ [(.q2, b)] ∧ IsColorSeq u := by
  rw [gAcc_loop (T := ⟨.k2, a⟩) (Pcont := fun p => p.1 = .red ∨ p.1 = .blue)
    (Exit := fun p c' => p.1 = .q2 ∧ c' = ⟨.fin, a⟩) (by simp)
    (fun p c' => by rw [gRedOr_step]; simp)]
  constructor
  · rintro ⟨u, ⟨l, b⟩, c', v', rfl, hu, ⟨hl, rfl⟩, h⟩
    obtain rfl := gAcc_fin.mp h
    obtain rfl : l = .q2 := hl
    exact ⟨u, b, rfl, hu⟩
  · rintro ⟨u, b, rfl, hu⟩
    exact ⟨u, (.q2, b), ⟨.fin, a⟩, [], rfl, hu, ⟨rfl, rfl⟩, gAcc_fin.mpr rfl⟩

theorem gAcc_t2 {y : Atom} {v : List (SeqLabel × Atom)} :
    GAcc M ⟨.t2, fun _ => some y⟩ v ↔
      ∃ u, v = u ++ [(.q2, y)] ∧ IsColorSeq u ∧ y ∉ u.map Prod.snd := by
  rw [gAcc_loop (T := ⟨.t2, fun _ => some y⟩)
    (Pcont := fun p => (p.1 = .red ∨ p.1 = .blue) ∧ p.2 ≠ y)
    (Exit := fun p c' => p = (.q2, y) ∧ c' = ⟨.fin, fun _ => some y⟩) (by simp)
    (fun p c' => by
      rw [gRedOr_step]
      obtain ⟨l, x⟩ := p
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
          ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hl, ⟨y', hy', hne⟩,
          rfl⟩ | ⟨-, hl, hx, rfl⟩) <;> try cases h
        · obtain rfl : y = y' := Option.some.inj hy'
          exact Or.inl ⟨⟨hl, hne⟩, rfl⟩
        · obtain rfl : y = x := Option.some.inj hx
          obtain rfl : l = .q2 := hl
          exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨⟨hl, hne⟩, rfl⟩ | ⟨h, rfl⟩)
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inl ⟨rfl, hl, ⟨y, rfl, hne⟩, rfl⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| ⟨rfl, rfl, rfl, rfl⟩)]
  constructor
  · rintro ⟨u, p, c', v', rfl, hu, ⟨rfl, rfl⟩, h⟩
    obtain rfl := gAcc_fin.mp h
    exact ⟨u, rfl, (forall_color_ne_iff.mp hu).1, (forall_color_ne_iff.mp hu).2⟩
  · rintro ⟨u, rfl, hu, hy⟩
    exact ⟨u, (.q2, y), _, [], rfl, forall_color_ne_iff.mpr ⟨hu, hy⟩, ⟨rfl, rfl⟩,
      gAcc_fin.mpr rfl⟩

theorem gAcc_i2 [DecidableEq Atom] {a : Fin 1 → Option Atom} {v : List (SeqLabel × Atom)} :
    GAcc M ⟨.i2, a⟩ v ↔
      ∃ u b, v = u ++ [(.q2, b)] ∧ IsColorSeq u ∧ lastOf u b = some .red := by
  rw [gAcc_loop (T := ⟨.i2, a⟩) (Pcont := fun p => p.1 = .red ∨ p.1 = .blue)
    (Exit := fun p c' => p.1 = .red ∧ c' = ⟨.t2, fun _ => some p.2⟩) (by simp)
    (fun p c' => by rw [gRedOr_step]; simp)]
  constructor
  · rintro ⟨u, ⟨l, x⟩, c', v', rfl, hu, ⟨hl, rfl⟩, h⟩
    obtain ⟨u', rfl, hu', hx⟩ := gAcc_t2.mp h
    obtain rfl : l = .red := hl
    refine ⟨u ++ (.red, x) :: u', x, by simp, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hu p hp
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact Or.inl rfl
        · exact hu' p hp
    · exact lastOf_eq_some_iff.mpr ⟨u, u', rfl, hx⟩
  · rintro ⟨u, b, rfl, hu, hlast⟩
    obtain ⟨u₁, u₂, rfl, hb⟩ := lastOf_eq_some_iff.mp hlast
    refine ⟨u₁, (.red, b), _, u₂ ++ [(.q2, b)], by simp, fun p hp => hu p
      (List.mem_append_left _ hp), ⟨rfl, rfl⟩, gAcc_t2.mpr ⟨u₂, rfl, fun p hp => hu p
      (List.mem_append_right _ (List.mem_cons_of_mem _ hp)), hb⟩⟩

theorem gAcc_tr {y : Atom} {v : List (SeqLabel × Atom)} :
    GAcc M ⟨.tr, fun _ => some y⟩ v ↔
      ∃ u v', v = u ++ (.q1, y) :: v' ∧ IsColorSeq u ∧ y ∉ u.map Prod.snd ∧
        ∃ u₂ b, v' = u₂ ++ [(.q2, b)] ∧ IsColorSeq u₂ := by
  rw [gAcc_loop (T := ⟨.tr, fun _ => some y⟩)
    (Pcont := fun p => (p.1 = .red ∨ p.1 = .blue) ∧ p.2 ≠ y)
    (Exit := fun p c' => p = (.q1, y) ∧ c' = ⟨.k2, fun _ => some y⟩) (by simp)
    (fun p c' => by
      rw [gRedOr_step]
      obtain ⟨l, x⟩ := p
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
          ⟨h, -⟩ | ⟨-, hl, ⟨y', hy', hne⟩, rfl⟩ | ⟨-, hl, hx, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
          ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> try cases h
        · obtain rfl : y = y' := Option.some.inj hy'
          exact Or.inl ⟨⟨hl, hne⟩, rfl⟩
        · obtain rfl : y = x := Option.some.inj hx
          obtain rfl : l = .q1 := hl
          exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨⟨hl, hne⟩, rfl⟩ | ⟨h, rfl⟩)
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr <| Or.inr <| Or.inl ⟨rfl, hl, ⟨y, rfl, hne⟩, rfl⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl, rfl⟩)]
  constructor
  · rintro ⟨u, p, c', v', rfl, hu, ⟨rfl, rfl⟩, h⟩
    exact ⟨u, v', rfl, (forall_color_ne_iff.mp hu).1, (forall_color_ne_iff.mp hu).2,
      gAcc_k2.mp h⟩
  · rintro ⟨u, v', rfl, hu, hy, h⟩
    exact ⟨u, (.q1, y), _, v', rfl, forall_color_ne_iff.mpr ⟨hu, hy⟩, ⟨rfl, rfl⟩,
      gAcc_k2.mpr h⟩

theorem gAcc_tx [DecidableEq Atom] {y : Atom} {v : List (SeqLabel × Atom)} :
    GAcc M ⟨.tx, fun _ => some y⟩ v ↔
      ∃ u v', v = u ++ (.q1, y) :: v' ∧ IsColorSeq u ∧ y ∉ u.map Prod.snd ∧
        ∃ u₂ b, v' = u₂ ++ [(.q2, b)] ∧ IsColorSeq u₂ ∧ lastOf u₂ b = some .red := by
  rw [gAcc_loop (T := ⟨.tx, fun _ => some y⟩)
    (Pcont := fun p => (p.1 = .red ∨ p.1 = .blue) ∧ p.2 ≠ y)
    (Exit := fun p c' => p = (.q1, y) ∧ c' = ⟨.i2, fun _ => some y⟩) (by simp)
    (fun p c' => by
      rw [gRedOr_step]
      obtain ⟨l, x⟩ := p
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hl,
          ⟨y', hy', hne⟩, rfl⟩ | ⟨-, hl, hx, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
          ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> try cases h
        · obtain rfl : y = y' := Option.some.inj hy'
          exact Or.inl ⟨⟨hl, hne⟩, rfl⟩
        · obtain rfl : y = x := Option.some.inj hx
          obtain rfl : l = .q1 := hl
          exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨⟨hl, hne⟩, rfl⟩ | ⟨h, rfl⟩)
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inl ⟨rfl, hl, ⟨y, rfl, hne⟩, rfl⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inl ⟨rfl, rfl, rfl, rfl⟩)]
  constructor
  · rintro ⟨u, p, c', v', rfl, hu, ⟨rfl, rfl⟩, h⟩
    exact ⟨u, v', rfl, (forall_color_ne_iff.mp hu).1, (forall_color_ne_iff.mp hu).2,
      gAcc_i2.mp h⟩
  · rintro ⟨u, v', rfl, hu, hy, h⟩
    exact ⟨u, (.q1, y), _, v', rfl, forall_color_ne_iff.mpr ⟨hu, hy⟩, ⟨rfl, rfl⟩,
      gAcc_i2.mpr h⟩
theorem lastOf_color [DecidableEq Atom] {u : List (SeqLabel × Atom)} {a : Atom} {c : SeqLabel}
    (hu : IsColorSeq u) (h : lastOf u a = some c) : c = .red ∨ c = .blue := by
  obtain ⟨u₁, u₂, rfl, -⟩ := lastOf_eq_some_iff.mp h
  exact hu (c, a) (List.mem_append_right _ List.mem_cons_self)

theorem gAcc_i1 [DecidableEq Atom] {a : Fin 1 → Option Atom} {v : List (SeqLabel × Atom)} :
    GAcc M ⟨.i1, a⟩ v ↔
      ∃ u x rest, v = u ++ (.q1, x) :: rest ∧ IsColorSeq u ∧
        ((lastOf u x = some .red ∧ ∃ u₂ b, rest = u₂ ++ [(.q2, b)] ∧ IsColorSeq u₂) ∨
          (lastOf u x = some .blue ∧
            ∃ u₂ b, rest = u₂ ++ [(.q2, b)] ∧ IsColorSeq u₂ ∧ lastOf u₂ b = some .red)) := by
  rw [gAcc_loop (T := ⟨.i1, a⟩) (Pcont := fun p => p.1 = .red ∨ p.1 = .blue)
    (Exit := fun p c' => (p.1 = .red ∧ c' = ⟨.tr, fun _ => some p.2⟩) ∨
      (p.1 = .blue ∧ c' = ⟨.tx, fun _ => some p.2⟩)) (by simp)
    (fun p c' => by rw [gRedOr_step]; simp)]
  constructor
  · rintro ⟨u, ⟨l, x⟩, c', v', rfl, hu, (⟨hl, rfl⟩ | ⟨hl, rfl⟩), h⟩
    · obtain rfl : l = .red := hl
      obtain ⟨w, rest, rfl, hw, hx, hK⟩ := gAcc_tr.mp h
      refine ⟨u ++ (.red, x) :: w, x, rest, by simp, ?_,
        Or.inl ⟨lastOf_eq_some_iff.mpr ⟨u, w, rfl, hx⟩, hK⟩⟩
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hu p hp
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact Or.inl rfl
        · exact hw p hp
    · obtain rfl : l = .blue := hl
      obtain ⟨w, rest, rfl, hw, hx, hI⟩ := gAcc_tx.mp h
      refine ⟨u ++ (.blue, x) :: w, x, rest, by simp, ?_,
        Or.inr ⟨lastOf_eq_some_iff.mpr ⟨u, w, rfl, hx⟩, hI⟩⟩
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hu p hp
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact Or.inr rfl
        · exact hw p hp
  · rintro ⟨u, x, rest, rfl, hu, (⟨hx, hK⟩ | ⟨hx, hI⟩)⟩
    · obtain ⟨w₁, w₂, rfl, hxw⟩ := lastOf_eq_some_iff.mp hx
      refine ⟨w₁, (.red, x), _, w₂ ++ (.q1, x) :: rest, by simp,
        fun p hp => hu p (List.mem_append_left _ hp), Or.inl ⟨rfl, rfl⟩, ?_⟩
      exact gAcc_tr.mpr ⟨w₂, rest, rfl, fun p hp => hu p (List.mem_append_right _
        (List.mem_cons_of_mem _ hp)), hxw, hK⟩
    · obtain ⟨w₁, w₂, rfl, hxw⟩ := lastOf_eq_some_iff.mp hx
      refine ⟨w₁, (.blue, x), _, w₂ ++ (.q1, x) :: rest, by simp,
        fun p hp => hu p (List.mem_append_left _ hp), Or.inr ⟨rfl, rfl⟩, ?_⟩
      exact gAcc_tx.mpr ⟨w₂, rest, rfl, fun p hp => hu p (List.mem_append_right _
        (List.mem_cons_of_mem _ hp)), hxw, hI⟩

/-- From the start state: exactly `seqTwoQueryRedOrLang`. -/
theorem gAcc_s1 [DecidableEq Atom] {a : Fin 1 → Option Atom} {v : List (SeqLabel × Atom)} :
    GAcc M ⟨.s1, a⟩ v ↔ v ∈ (seqTwoQueryRedOrLang : Language (SeqLabel × Atom)) := by
  constructor
  · intro h
    cases v with
    | nil => exact absurd (accFrom_nil_iff.mp h) (by simp [gRedOrGURA])
    | cons p v =>
      obtain ⟨c₁, hs, hc⟩ := accFrom_cons_iff.mp h
      clear h
      obtain ⟨l, x⟩ := p
      rcases gRedOr_step.mp hs with ⟨-, hp, y, hne, rfl⟩ | ⟨-, hp, rfl⟩ | ⟨-, hp, rfl⟩ |
          ⟨-, hp, rfl⟩ | ⟨-, hp, rfl⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ |
          ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
      · obtain ⟨u, v', rfl, hu, -, u₂, b, rfl, hu₂, hb⟩ := gAcc_tx.mp hc
        exact ⟨(l, x) :: u, y, u₂, b, rfl, isColorSeq_cons.mpr ⟨hp, hu⟩, hu₂, Or.inr hb⟩
      · obtain ⟨u, x', rest, rfl, hu, (⟨hx, u₂, b, rfl, hu₂⟩ | ⟨hx, u₂, b, rfl, hu₂, hb⟩)⟩ :=
          gAcc_i1.mp hc
        · exact ⟨(l, x) :: u, x', u₂, b, rfl, isColorSeq_cons.mpr ⟨hp, hu⟩, hu₂,
            Or.inl (lastOf_cons_eq_some.mpr (Or.inl hx))⟩
        · exact ⟨(l, x) :: u, x', u₂, b, rfl, isColorSeq_cons.mpr ⟨hp, hu⟩, hu₂, Or.inr hb⟩
      · obtain rfl : l = .red := hp
        obtain ⟨u, v', rfl, hu, hx, u₂, b, rfl, hu₂⟩ := gAcc_tr.mp hc
        exact ⟨(.red, x) :: u, x, u₂, b, rfl, isColorSeq_cons.mpr ⟨Or.inl rfl, hu⟩, hu₂,
          Or.inl (lastOf_cons_eq_some.mpr (Or.inr ⟨lastOf_eq_none_iff.mpr hx, rfl, rfl⟩))⟩
      · obtain rfl : l = .blue := hp
        obtain ⟨u, v', rfl, hu, -, u₂, b, rfl, hu₂, hb⟩ := gAcc_tx.mp hc
        exact ⟨(.blue, x) :: u, x, u₂, b, rfl, isColorSeq_cons.mpr ⟨Or.inr rfl, hu⟩, hu₂,
          Or.inr hb⟩
      · obtain rfl : l = .q1 := hp
        obtain ⟨u₂, b, rfl, hu₂, hb⟩ := gAcc_i2.mp hc
        exact ⟨[], x, u₂, b, rfl, fun _ h => by simp at h, hu₂, Or.inr hb⟩
      all_goals cases h'
  · rintro ⟨u₁, a', u₂, b, rfl, hu₁, hu₂, hor⟩
    have hK : ∃ u b', u₂ ++ [(SeqLabel.q2, b)] = u ++ [(.q2, b')] ∧ IsColorSeq u :=
      ⟨u₂, b, rfl, hu₂⟩
    cases u₁ with
    | nil =>
      have hb : lastOf u₂ b = some .red := hor.resolve_left (by simp [lastOf])
      refine accFrom_cons_iff.mpr ⟨⟨.i2, a⟩, gRedOr_step.mpr ?_, gAcc_i2.mpr ⟨u₂, b, rfl, hu₂, hb⟩⟩
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩
    | cons p u₁' =>
      obtain ⟨hp, hu₁'⟩ := isColorSeq_cons.mp hu₁
      obtain ⟨l, x⟩ := p
      cases hl : lastOf u₁' a' with
      | some c =>
        have hc : lastOf ((l, x) :: u₁') a' = some c := lastOf_cons_eq_some.mpr (Or.inl hl)
        refine accFrom_cons_iff.mpr ⟨⟨.i1, a⟩, gRedOr_step.mpr
          (Or.inr <| Or.inl ⟨rfl, hp, rfl⟩), gAcc_i1.mpr ⟨u₁', a', _, rfl, hu₁', ?_⟩⟩
        rcases lastOf_color hu₁' hl with rfl | rfl
        · exact Or.inl ⟨hl, hK⟩
        · exact Or.inr ⟨hl, u₂, b, rfl, hu₂, hor.resolve_left (by rw [hc]; decide)⟩
      | none =>
        cases hl₁ : lastOf ((l, x) :: u₁') a' with
        | none =>
          have hb : lastOf u₂ b = some .red := hor.resolve_left (by rw [hl₁]; simp)
          have ha' := lastOf_eq_none_iff.mp hl₁
          simp only [List.map_cons, List.mem_cons, not_or] at ha'
          refine accFrom_cons_iff.mpr ⟨⟨.tx, fun _ => some a'⟩, gRedOr_step.mpr
            (Or.inl ⟨rfl, hp, a', Ne.symm ha'.1, rfl⟩), gAcc_tx.mpr
            ⟨u₁', _, rfl, hu₁', ha'.2, u₂, b, rfl, hu₂, hb⟩⟩
        | some c =>
          rcases lastOf_cons_eq_some.mp hl₁ with h | ⟨-, hxa, hlc⟩
          · rw [hl] at h
            cases h
          · change x = a' at hxa
            change l = c at hlc
            subst hxa hlc
            have hxu := lastOf_eq_none_iff.mp hl
            rcases hp with hp | hp
            · change l = .red at hp
              subst hp
              exact accFrom_cons_iff.mpr ⟨⟨.tr, fun _ => some x⟩, gRedOr_step.mpr
                (Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩), gAcc_tr.mpr
                ⟨u₁', _, rfl, hu₁', hxu, hK⟩⟩
            · change l = .blue at hp
              subst hp
              have hb : lastOf u₂ b = some .red := hor.resolve_left (by rw [hl₁]; decide)
              exact accFrom_cons_iff.mpr ⟨⟨.tx, fun _ => some x⟩, gRedOr_step.mpr
                (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, rfl⟩), gAcc_tx.mpr
                ⟨u₁', _, rfl, hu₁', hxu, u₂, b, rfl, hu₂, hb⟩⟩

/-- `gRedOrGURA` recognizes `seqTwoQueryRedOrLang`. -/
theorem gRedOrGURA_language [DecidableEq Atom] :
    (gRedOrGURA M).language = (seqTwoQueryRedOrLang : Language (SeqLabel × Atom)) := by
  ext w
  rw [GuessingRA.mem_language_iff_accFrom]
  constructor
  · rintro ⟨q₀, hq₀, h⟩
    change q₀ = .s1 at hq₀
    subst hq₀
    exact gAcc_s1.mp h
  · exact fun h => ⟨.s1, rfl, gAcc_s1.mpr h⟩

theorem gx_tx_tx {y₁ y₂ : Atom} {v : List (SeqLabel × Atom)}
    (h₁ : GAcc M ⟨.tx, fun _ => some y₁⟩ v) (h₂ : GAcc M ⟨.tx, fun _ => some y₂⟩ v) :
    y₁ = y₂ := by
  classical
  obtain ⟨u, v', rfl, hu, -, -⟩ := gAcc_tx.mp h₁
  obtain ⟨u', v'', h, hu', -, -⟩ := gAcc_tx.mp h₂
  exact (q1_split_inj hu hu' h).2.1

theorem gx_tx_tr {y₁ y₂ : Atom} {v : List (SeqLabel × Atom)}
    (h₁ : GAcc M ⟨.tx, fun _ => some y₁⟩ v) (h₂ : GAcc M ⟨.tr, fun _ => some y₂⟩ v) :
    y₁ = y₂ := by
  classical
  obtain ⟨u, v', rfl, hu, -, -⟩ := gAcc_tx.mp h₁
  obtain ⟨u', v'', h, hu', -, -⟩ := gAcc_tr.mp h₂
  exact (q1_split_inj hu hu' h).2.1

theorem gx_tx_i1 {y : Atom} {a : Fin 1 → Option Atom} {v : List (SeqLabel × Atom)}
    (h₁ : GAcc M ⟨.tx, fun _ => some y⟩ v) (h₂ : GAcc M ⟨.i1, a⟩ v) : False := by
  classical
  obtain ⟨u, v', rfl, hu, hy, -⟩ := gAcc_tx.mp h₁
  obtain ⟨u', x, rest, h, hu', hl⟩ := gAcc_i1.mp h₂
  obtain ⟨rfl, rfl, -⟩ := q1_split_inj hu hu' h
  rcases hl with ⟨hl, -⟩ | ⟨hl, -⟩ <;> rw [lastOf_eq_none_iff.mpr hy] at hl <;> cases hl

theorem gx_i1_tr {y : Atom} {a : Fin 1 → Option Atom} {v : List (SeqLabel × Atom)}
    (h₁ : GAcc M ⟨.i1, a⟩ v) (h₂ : GAcc M ⟨.tr, fun _ => some y⟩ v) : False := by
  classical
  obtain ⟨u, x, rest, rfl, hu, hl⟩ := gAcc_i1.mp h₁
  obtain ⟨u', v', h, hu', hy, -⟩ := gAcc_tr.mp h₂
  obtain ⟨rfl, rfl, -⟩ := q1_split_inj hu hu' h
  rcases hl with ⟨hl, -⟩ | ⟨hl, -⟩ <;> rw [lastOf_eq_none_iff.mpr hy] at hl <;> cases hl

theorem gx_i2_t2 {y : Atom} {a : Fin 1 → Option Atom} {v : List (SeqLabel × Atom)}
    (h₁ : GAcc M ⟨.i2, a⟩ v) (h₂ : GAcc M ⟨.t2, fun _ => some y⟩ v) : False := by
  classical
  obtain ⟨u, b, rfl, -, hb⟩ := gAcc_i2.mp h₁
  obtain ⟨u', h, -, hy⟩ := gAcc_t2.mp h₂
  obtain ⟨rfl, rfl⟩ := q2_split_inj h
  rw [lastOf_eq_none_iff.mpr hy] at hb
  cases hb

/-- `gRedOrGURA` is unambiguous: the three cases of the first segment are exclusive, and every
guessed or stored atom is pinned by the query that checks it. -/
theorem gRedOrGURA_isUnambiguous : (gRedOrGURA M).IsUnambiguous := by
  refine GuessingRA.isUnambiguous_of_step (fun q₁ h₁ q₂ h₂ =>
    (Set.mem_singleton_iff.mp h₁).trans (Set.mem_singleton_iff.mp h₂).symm) ?_
  rintro ⟨q, a⟩ c₁ c₂ p v cs₁ cs₂ hs₁ hs₂ ht₁ ht₂
  have hA₁ : GAcc M c₁ v := ⟨cs₁, ht₁⟩
  have hA₂ : GAcc M c₂ v := ⟨cs₂, ht₂⟩
  rcases gRedOr_step.mp hs₁ with ⟨rfl, hp₁, y₁, hne₁, rfl⟩ | ⟨rfl, hp₁, rfl⟩ | ⟨rfl, hp₁, rfl⟩ |
      ⟨rfl, hp₁, rfl⟩ | ⟨rfl, hp₁, rfl⟩ | ⟨rfl, hp₁, rfl⟩ | ⟨rfl, hp₁, rfl⟩ | ⟨rfl, hp₁, rfl⟩ |
      ⟨rfl, hp₁, -, rfl⟩ | ⟨rfl, hp₁, -, rfl⟩ | ⟨rfl, hp₁, -, rfl⟩ | ⟨rfl, hp₁, -, rfl⟩ |
      ⟨rfl, hp₁, rfl⟩ | ⟨rfl, hp₁, rfl⟩ | ⟨rfl, hp₁, rfl⟩ | ⟨rfl, hp₁, rfl⟩ |
      ⟨rfl, hp₁, -, rfl⟩ | ⟨rfl, hp₁, -, rfl⟩ <;>
    rcases gRedOr_step.mp hs₂ with ⟨h, hp₂, y₂, hne₂, rfl⟩ | ⟨h, hp₂, rfl⟩ | ⟨h, hp₂, rfl⟩ |
      ⟨h, hp₂, rfl⟩ | ⟨h, hp₂, rfl⟩ | ⟨h, hp₂, rfl⟩ | ⟨h, hp₂, rfl⟩ | ⟨h, hp₂, rfl⟩ |
      ⟨h, hp₂, -, rfl⟩ | ⟨h, hp₂, -, rfl⟩ | ⟨h, hp₂, -, rfl⟩ | ⟨h, hp₂, -, rfl⟩ |
      ⟨h, hp₂, rfl⟩ | ⟨h, hp₂, rfl⟩ | ⟨h, hp₂, rfl⟩ | ⟨h, hp₂, rfl⟩ |
      ⟨h, hp₂, -, rfl⟩ | ⟨h, hp₂, -, rfl⟩ <;>
    first
    | rfl
    | exact absurd h (by decide)
    | exact absurd hp₂ (SeqLabel.color_ne hp₁ ⟨by decide, by decide⟩)
    | exact absurd hp₁ (SeqLabel.color_ne hp₂ ⟨by decide, by decide⟩)
    | exact absurd (hp₁.symm.trans hp₂) (by decide)
    | rw [gx_tx_tx hA₁ hA₂]
    | exact absurd (gx_tx_tr hA₁ hA₂).symm hne₁
    | exact absurd (gx_tx_tr hA₂ hA₁).symm hne₂
    | exact (gx_tx_i1 hA₁ hA₂).elim
    | exact (gx_tx_i1 hA₂ hA₁).elim
    | exact (gx_i1_tr hA₁ hA₂).elim
    | exact (gx_i1_tr hA₂ hA₁).elim
    | exact (gx_i2_t2 hA₁ hA₂).elim
    | exact (gx_i2_t2 hA₂ hA₁).elim

/-- **`seqTwoQueryRedOrLang` is recognized by a one-register unambiguous automaton with
guessing.** -/
theorem isOneRegGURA_seqTwoQueryRedOrLang [DecidableEq Atom] :
    IsOneGURARecognizable M (seqTwoQueryRedOrLang : Language (SeqLabel × Atom)) :=
  ⟨GState, inferInstance, gRedOrGURA M, gRedOrGURA_isUnambiguous, gRedOrGURA_language⟩

/-- **One register with guessing separates.** A one-register unambiguous automaton with guessing
accepts every word of `seqTwoQueryRedOrLang` and no word of `seqTwoQueryBlueAndLang`. -/
theorem exists_oneReg_gura_separator_seqTwoQuery [DecidableEq Atom] :
    ∃ L : Language (SeqLabel × Atom), IsOneGURARecognizable M L ∧
      (∀ w ∈ (seqTwoQueryRedOrLang : Language (SeqLabel × Atom)), w ∈ L) ∧
      (∀ w ∈ (seqTwoQueryBlueAndLang : Language (SeqLabel × Atom)), w ∉ L) :=
  ⟨_, isOneRegGURA_seqTwoQueryRedOrLang, fun _ h => h, fun _ hb hr =>
    not_mem_blueAnd_of_mem_redOr hr hb⟩

end RedOrGURA

/-- **Disjoint one-register languages: no unambiguous separator without guessing, a one-register
unambiguous separator with guessing.** Over infinite equality atoms, `seqTwoQueryRedOrLang`
(one register, no guessing) and `seqTwoQueryBlueAndLang` (one register, unambiguous, no guessing)
are disjoint; no unambiguous register automaton without guessing separates them, while a
one-register unambiguous automaton with guessing does. -/
theorem exists_disjoint_oneReg_nra_not_ura_separable {Atom : Type*} [Infinite Atom] :
    ∃ L₁ L₂ : Language (SeqLabel × Atom),
      IsOneNRARecognizable (eqStructure Atom) L₁ ∧ IsOneURARecognizable (eqStructure Atom) L₂ ∧
      Disjoint L₁ L₂ ∧
      (¬∃ (r : ℕ) (Q : Type) (_ : Finite Q)
        (U : RegisterAutomaton (eqStructure Atom) SeqLabel Q r),
        U.IsUnambiguous ∧ (∀ w ∈ L₁, w ∈ U.language) ∧ ∀ w ∈ L₂, w ∉ U.language) ∧
      ∃ L, IsOneGURARecognizable (eqStructure Atom) L ∧ (∀ w ∈ L₁, w ∈ L) ∧ ∀ w ∈ L₂, w ∉ L := by
  classical
  exact ⟨seqTwoQueryRedOrLang, seqTwoQueryBlueAndLang, isOneRegNRA_seqTwoQueryRedOrLang,
    isOneRegURA_seqTwoQueryBlueAndLang, disjoint_seqTwoQuery,
    fun ⟨_, _, _, U, hU, hR, hB⟩ => not_exists_ura_separator_seqTwoQuery U hU hR hB,
    exists_oneReg_gura_separator_seqTwoQuery⟩

/-! ### Part 4: atoms whose last occurrence is red -/

/-- Two colours. -/
inductive Color
  /-- A red letter. -/
  | red
  /-- A blue letter. -/
  | blue
  deriving DecidableEq

/-- Encoding of the colours as `Fin 2`. -/
def Color.toFin : Color → Fin 2
  | .red => 0
  | .blue => 1

instance : Finite Color :=
  Finite.of_injective Color.toFin (by
    intro x y h
    cases x <;> cases y <;> first | rfl | exact absurd h (by decide))

section LiveRed

variable {Atom : Type*} [DecidableEq Atom]

/-- One step of the live-red bookkeeping: a red letter makes its atom live, a blue one kills it. -/
def liveStep (S : Finset Atom) : Color × Atom → Finset Atom
  | (.red, a) => insert a S
  | (.blue, a) => S.erase a

/-- **Live red atoms.** The atoms whose last occurrence in `w` is red, computed left to right. -/
def liveRedAtoms (w : List (Color × Atom)) : Finset Atom :=
  w.foldl liveStep ∅

theorem liveRedAtoms_append_singleton (u : List (Color × Atom)) (p : Color × Atom) :
    liveRedAtoms (u ++ [p]) = liveStep (liveRedAtoms u) p := by
  unfold liveRedAtoms
  rw [List.foldl_append]
  rfl

theorem mem_liveStep_of_ne {S : Finset Atom} {p : Color × Atom} {a : Atom} (h : p.2 ≠ a) :
    a ∈ liveStep S p ↔ a ∈ S := by
  obtain ⟨c, x⟩ := p
  have h' : a ≠ x := Ne.symm h
  cases c
  · simp [liveStep, h']
  · simp [liveStep, h']

theorem mem_foldl_liveStep_of_notMem {v : List (Color × Atom)} {S : Finset Atom} {a : Atom}
    (ha : a ∉ v.map Prod.snd) : a ∈ v.foldl liveStep S ↔ a ∈ S := by
  induction v generalizing S with
  | nil => rfl
  | cons p v ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at ha
    rw [List.foldl_cons, ih ha.2, mem_liveStep_of_ne (Ne.symm ha.1)]

/-- Appending letters that avoid `a` does not change whether `a` is live. -/
theorem mem_liveRedAtoms_append_of_notMem {u v : List (Color × Atom)} {a : Atom}
    (ha : a ∉ v.map Prod.snd) : a ∈ liveRedAtoms (u ++ v) ↔ a ∈ liveRedAtoms u := by
  unfold liveRedAtoms
  rw [List.foldl_append]
  exact mem_foldl_liveStep_of_notMem ha

/-- An atom is live iff its last occurrence is red. -/
theorem mem_liveRedAtoms_iff {w : List (Color × Atom)} {a : Atom} :
    a ∈ liveRedAtoms w ↔ lastOf w a = some .red := by
  induction w using List.reverseRecOn with
  | nil => simp [liveRedAtoms, lastOf]
  | append_singleton u p ih =>
    rw [liveRedAtoms_append_singleton, lastOf_append]
    obtain ⟨c, x⟩ := p
    by_cases hx : x = a
    · subst hx
      cases c <;> simp [liveStep, lastOf]
    · have hnone : lastOf [(c, x)] a = none :=
        lastOf_eq_none_iff.mpr (by simpa using Ne.symm hx)
      rw [mem_liveStep_of_ne hx, ih, hnone, Option.none_or]

/-- **Some atom is last red.** The words in which some atom has a red last occurrence. -/
def existsLastRedLang : Language (Color × Atom) :=
  {w | (liveRedAtoms w).Nonempty}

theorem mem_existsLastRedLang_iff {w : List (Color × Atom)} :
    w ∈ (existsLastRedLang : Language (Color × Atom)) ↔ ∃ a, lastOf w a = some .red := by
  change (liveRedAtoms w).Nonempty ↔ _
  simp only [Finset.Nonempty, mem_liveRedAtoms_iff]

end LiveRed

/-! #### A one-register automaton without guessing for `existsLastRedLang` -/

/-- States of the one-register automaton for `existsLastRedLang`. -/
inductive ERState
  /-- Before the chosen red letter. -/
  | idle
  /-- The chosen red atom is stored and has not occurred since. -/
  | track
  deriving DecidableEq

/-- Encoding of the states as `Fin 2`. -/
def ERState.toFin : ERState → Fin 2
  | .idle => 0
  | .track => 1

instance : Finite ERState :=
  Finite.of_injective ERState.toFin (by
    intro x y h
    cases x <;> cases y <;> first | rfl | exact absurd h (by decide))

section ExistsLastRedNRA

variable {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom)

/-- One register without guessing for `existsLastRedLang`: store the atom of some red letter and
check that it never occurs again. -/
def existsLastRedNRA : RegisterAutomaton M Color ERState 1 where
  init := {.idle}
  accept := {.track}
  rules := {⟨.idle, .red, .top, none, .idle⟩, ⟨.idle, .blue, .top, none, .idle⟩,
    ⟨.idle, .red, .top, some 0, .track⟩, ⟨.track, .red, regNeGuard Sig, none, .track⟩,
    ⟨.track, .blue, regNeGuard Sig, none, .track⟩}
  rules_finite := Set.toFinite _

variable {M}

theorem existsLastRedNRA_step {q : ERState} {a : Fin 1 → Option Atom} {p : Color × Atom}
    {c' : Config ERState Atom 1} :
    (existsLastRedNRA M).Step ⟨q, a⟩ p c' ↔
      (q = .idle ∧ c' = ⟨.idle, a⟩) ∨
      (q = .idle ∧ p.1 = .red ∧ c' = ⟨.track, fun _ => some p.2⟩) ∨
      (q = .track ∧ (∃ y, a 0 = some y ∧ p.2 ≠ y) ∧ c' = ⟨.track, a⟩) := by
  constructor
  · rintro ⟨t, ht, hsrc, hlab, hdst, hg, hregs⟩
    simp only [existsLastRedNRA, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hsrc.symm, Config.ext hdst.symm hregs⟩
    · exact Or.inl ⟨hsrc.symm, Config.ext hdst.symm hregs⟩
    · exact Or.inr (Or.inl ⟨hsrc.symm, hlab.symm,
        Config.ext hdst.symm (hregs.trans (update_some_zero _ _))⟩)
    · exact Or.inr (Or.inr ⟨hsrc.symm, evalPartial_regNeGuard'.mp hg,
        Config.ext hdst.symm hregs⟩)
    · exact Or.inr (Or.inr ⟨hsrc.symm, evalPartial_regNeGuard'.mp hg,
        Config.ext hdst.symm hregs⟩)
  · obtain ⟨l, x⟩ := p
    rintro (⟨rfl, rfl⟩ | ⟨rfl, hl, rfl⟩ | ⟨rfl, hg, rfl⟩)
    · cases l
      · exact ⟨⟨.idle, .red, .top, none, .idle⟩, Or.inl rfl, rfl, rfl, rfl,
          QFFormula.evalPartial_top _ _, rfl⟩
      · exact ⟨⟨.idle, .blue, .top, none, .idle⟩, Or.inr (Or.inl rfl), rfl, rfl, rfl,
          QFFormula.evalPartial_top _ _, rfl⟩
    · change l = .red at hl
      subst hl
      exact ⟨⟨.idle, .red, .top, some 0, .track⟩, Or.inr (Or.inr (Or.inl rfl)), rfl, rfl, rfl,
        QFFormula.evalPartial_top _ _, (update_some_zero _ _).symm⟩
    · cases l
      · exact ⟨⟨.track, .red, regNeGuard Sig, none, .track⟩, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
          rfl, rfl, rfl, evalPartial_regNeGuard'.mpr hg, rfl⟩
      · exact ⟨⟨.track, .blue, regNeGuard Sig, none, .track⟩,
          Or.inr (Or.inr (Or.inr (Or.inr rfl))),
          rfl, rfl, rfl, evalPartial_regNeGuard'.mpr hg, rfl⟩

/-- Shorthand for acceptance from a configuration of `existsLastRedNRA`. -/
abbrev ERAcc (M : RelStructure Sig Atom) (c : Config ERState Atom 1)
    (v : List (Color × Atom)) : Prop :=
  AccFrom (existsLastRedNRA M).Step (fun c => c.state ∈ (existsLastRedNRA M).accept) c v

theorem erAcc_track {y : Atom} {v : List (Color × Atom)} :
    ERAcc M ⟨.track, fun _ => some y⟩ v ↔ y ∉ v.map Prod.snd := by
  unfold ERAcc
  rw [accFrom_safe_iff (step := (existsLastRedNRA M).Step)
    (acc := fun c => c.state ∈ (existsLastRedNRA M).accept) (T := ⟨.track, fun _ => some y⟩)
    (Pcont := fun p => p.2 ≠ y) (by simp [existsLastRedNRA]) (fun p c' => by
      rw [existsLastRedNRA_step]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, ⟨y', hy', hne⟩, rfl⟩)
        · cases h
        · cases h
        · obtain rfl : y = y' := Option.some.inj hy'
          exact ⟨hne, rfl⟩
      · rintro ⟨hne, rfl⟩
        exact Or.inr (Or.inr ⟨rfl, ⟨y, rfl, hne⟩, rfl⟩))]
  constructor
  · intro h hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact h p hp rfl
  · intro h p hp hpy
    exact h (List.mem_map.mpr ⟨p, hp, hpy⟩)

theorem erAcc_idle [DecidableEq Atom] {a : Fin 1 → Option Atom} {v : List (Color × Atom)} :
    ERAcc M ⟨.idle, a⟩ v ↔ v ∈ (existsLastRedLang : Language (Color × Atom)) := by
  unfold ERAcc
  rw [mem_existsLastRedLang_iff, accFrom_loop_iff (step := (existsLastRedNRA M).Step)
    (acc := fun c => c.state ∈ (existsLastRedNRA M).accept) (T := ⟨.idle, a⟩)
    (Pcont := fun _ => True) (Exit := fun p c' => p.1 = .red ∧ c' = ⟨.track, fun _ => some p.2⟩)
    (by simp [existsLastRedNRA]) (fun p c' => by rw [existsLastRedNRA_step]; simp)]
  constructor
  · rintro ⟨u, ⟨l, x⟩, c', v', rfl, -, ⟨hl, rfl⟩, h⟩
    change l = .red at hl
    subst hl
    exact ⟨x, lastOf_eq_some_iff.mpr ⟨u, v', rfl, erAcc_track.mp h⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨u, v', rfl, hxv⟩ := lastOf_eq_some_iff.mp hx
    exact ⟨u, (.red, x), _, v', rfl, fun _ _ => trivial, ⟨rfl, rfl⟩, erAcc_track.mpr hxv⟩

/-- `existsLastRedNRA` recognizes `existsLastRedLang`. -/
theorem existsLastRedNRA_language [DecidableEq Atom] :
    (existsLastRedNRA M).language = (existsLastRedLang : Language (Color × Atom)) := by
  ext w
  rw [RegisterAutomaton.mem_language_iff_accFrom]
  constructor
  · rintro ⟨q₀, hq₀, h⟩
    change q₀ = .idle at hq₀
    subst hq₀
    exact erAcc_idle.mp h
  · exact fun h => ⟨.idle, rfl, erAcc_idle.mpr h⟩

/-- **`existsLastRedLang` is recognized by a one-register automaton without guessing.** -/
theorem isOneRegNRA_existsLastRedLang [DecidableEq Atom] :
    IsOneNRARecognizable M (existsLastRedLang : Language (Color × Atom)) :=
  ⟨ERState, inferInstance, existsLastRedNRA M, existsLastRedNRA_language⟩

end ExistsLastRedNRA

section ExistsLastRedNotDRA

variable {Atom : Type*}

/-- **`existsLastRedLang` is not deterministic.** Over infinite equality atoms, no deterministic
register automaton recognizes `existsLastRedLang`: after `r + 1` red atoms some atom `b` is
forgotten, and renaming it to a fresh atom does not change the configuration, although the blue
letters that kill all original atoms leave the fresh atom live. -/
theorem not_isDRARecognizable_existsLastRedLang [DecidableEq Atom] [Infinite Atom] :
    ¬IsDRARecognizable (eqStructure Atom) (existsLastRedLang : Language (Color × Atom)) := by
  rintro ⟨r, -, Q, _, A, hdet, hA⟩
  let e := Infinite.natEmbedding Atom
  let reds : List (Color × Atom) := (List.range (r + 1)).map fun k => (.red, e k)
  let blues : List (Color × Atom) := (List.range (r + 1)).map fun k => (.blue, e k)
  have hsnd_r : reds.map Prod.snd = (List.range (r + 1)).map e := by simp [reds]
  have hsnd_b : blues.map Prod.snd = (List.range (r + 1)).map e := by simp [blues]
  have hlab_b : ∀ p ∈ blues, p.1 = .blue := fun p hp => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
    rfl
  have hreds : reds ∈ A.language := by
    rw [hA, mem_existsLastRedLang_iff]
    refine ⟨e 0, lastOf_of_forall (fun p hp => ?_) ?_⟩
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
      rfl
    · rw [hsnd_r]
      exact List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos r), rfl⟩
  obtain ⟨q₀, hq₀, c, hr, -⟩ := (A.mem_language_iff _).mp hreds
  have hc : c ∈ A.reachable reds := ⟨q₀, hq₀, hr⟩
  have hlt : c.atoms.card < ((List.range (r + 1)).map e).toFinset.card := by
    rw [List.toFinset_card_of_nodup (List.nodup_range.map e.injective)]
    simp only [List.length_map, List.length_range]
    exact Nat.lt_succ_of_le c.card_atoms_le
  obtain ⟨b, hb, hbc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [List.mem_toFinset] at hb
  let z : Atom := e (r + 1)
  have hz : z ∉ (List.range (r + 1)).map e := by
    intro hmem
    obtain ⟨i, hi, hiz⟩ := List.mem_map.mp hmem
    have := e.injective hiz
    rw [List.mem_range] at hi
    omega
  have hzc : z ∉ c.atoms := fun h => hz (by rw [← hsnd_r]; exact atoms_subset_of_run_init hr h)
  let π : RelAut (eqStructure Atom) := (RelAut.eqAutEquivPerm Atom).symm (Equiv.swap b z)
  have hfix : π • c = c := smul_config_eq_self π c fun t ht =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hbc (h ▸ ht)) (fun h => hzc (h ▸ ht))
  have hW' : actWord π reds ++ blues ∈ A.language := by
    rw [hA, mem_existsLastRedLang_iff]
    refine ⟨z, ?_⟩
    rw [lastOf_append, lastOf_eq_none_iff.mpr (by rw [hsnd_b]; exact hz), Option.none_or]
    refine lastOf_of_forall (fun p hp => ?_) ?_
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
      rfl
    · obtain ⟨p, hp, hpb⟩ := List.mem_map.mp (by rw [hsnd_r]; exact hb : b ∈ reds.map Prod.snd)
      refine List.mem_map.mpr ⟨actLetter π p, List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
      change Equiv.swap b z p.2 = z
      rw [hpb, Equiv.swap_apply_left]
  obtain ⟨q₁, hq₁, cf', hr', hacc'⟩ := (A.mem_language_iff _).mp hW'
  obtain ⟨c₁, h₁, h₂⟩ := RegisterAutomaton.run_append_iff.mp hr'
  have hπc : π • c ∈ A.reachable (actWord π reds) := by
    rw [RegisterAutomaton.reachable_actWord]
    exact Set.smul_mem_smul_set hc
  rw [hfix] at hπc
  have heq : c₁ = c :=
    RegisterAutomaton.reachable_subsingleton_of_isDeterministic hdet _ ⟨q₁, hq₁, h₁⟩ hπc
  rw [heq] at h₂
  have hW : reds ++ blues ∈ A.language :=
    (A.mem_language_iff _).mpr ⟨q₀, hq₀, cf', hr.append h₂, hacc'⟩
  rw [hA, mem_existsLastRedLang_iff] at hW
  obtain ⟨t, ht⟩ := hW
  rw [lastOf_append] at ht
  by_cases htb : t ∈ blues.map Prod.snd
  · rw [lastOf_of_forall hlab_b htb] at ht
    simp at ht
  · rw [lastOf_eq_none_iff.mpr htb, Option.none_or] at ht
    have htr : t ∈ reds.map Prod.snd := by
      by_contra h
      rw [lastOf_eq_none_iff.mpr h] at ht
      simp at ht
    exact htb (by rw [hsnd_b]; rw [hsnd_r] at htr; exact htr)

end ExistsLastRedNotDRA

/-! #### Disjoint automata with guessing keep few live red atoms -/

section PrefixBound

variable {Atom : Type*}

/-- **Prefix live-red bound.** Over infinite equality atoms, if a register automaton with guessing
and `r` registers accepts no word of `existsLastRedLang`, then every prefix `u` of a word it accepts
has at most `r` live red atoms: otherwise some live red atom is not stored after `u`, and renaming
it to a fresh atom in the rest of the word keeps the word accepted while that atom stays live. -/
theorem card_liveRedAtoms_le_of_disjoint_gra [DecidableEq Atom] [Infinite Atom] {Q : Type*}
    {r : ℕ} (B : GuessingRA (eqStructure Atom) Color Q r)
    (hB : Disjoint (existsLastRedLang : Language (Color × Atom)) B.language)
    {u v : List (Color × Atom)} (huv : u ++ v ∈ B.language) : (liveRedAtoms u).card ≤ r := by
  by_contra hle
  have hlt : r < (liveRedAtoms u).card := Nat.lt_of_not_le hle
  obtain ⟨q₀, hq₀, cf, hrun, hacc⟩ := (B.mem_language_iff _).mp huv
  obtain ⟨c, h₁, h₂⟩ := GuessingRA.run_append_iff.mp hrun
  obtain ⟨a, ha, hac⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt c.card_atoms_le hlt)
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (wordAtoms (u ++ v) ∪ c.atoms)
  rw [Finset.mem_union, not_or] at hz
  let π : RelAut (eqStructure Atom) := (RelAut.eqAutEquivPerm Atom).symm (Equiv.swap a z)
  have hfix : π • c = c := smul_config_eq_self π c fun t ht =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hac (h ▸ ht)) (fun h => hz.2 (h ▸ ht))
  have h₂' := B.run_aut π h₂
  rw [hfix] at h₂'
  have hmem : u ++ actWord π v ∈ B.language :=
    (B.mem_language_iff _).mpr ⟨q₀, hq₀, π • cf, h₁.append h₂', hacc⟩
  have hav : a ∉ (actWord π v).map Prod.snd := by
    intro h
    obtain ⟨p, hp, hpa⟩ := List.mem_map.mp h
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    change Equiv.swap a z p'.2 = a at hpa
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at hpa
    exact hz.1 (List.mem_toFinset.mpr (by
      rw [List.map_append]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨p', hp', hpa⟩)))
  have hlive : a ∈ liveRedAtoms (u ++ actWord π v) :=
    (mem_liveRedAtoms_append_of_notMem hav).mpr ha
  exact (disjoint_iff_inf_le.mp hB) ⟨⟨a, hlive⟩, hmem⟩

end PrefixBound

/-! #### A deterministic separator for every disjoint automaton with guessing -/

section LiveRedDRA

variable {Sig : ℕ → Type*} {Atom : Type*}

/-- Number of registers of the bounded live-red automaton for capacity `rB`. -/
abbrev lrR (rB : ℕ) : ℕ := max 1 rB

theorem lrR_pos (rB : ℕ) : 0 < lrR rB := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left 1 rB)

/-- The guard `x = xᵢ`. -/
def lrEq (rB : ℕ) (i : Fin (lrR rB)) : QFFormula Sig (lrR rB) := .eq none (some i)

/-- The guard `x ≠ xᵢ`. -/
def lrNe (rB : ℕ) (i : Fin (lrR rB)) : QFFormula Sig (lrR rB) := .neg (lrEq rB i)

/-- The guard: the input atom differs from every live register of `m`. -/
def lrNew (rB : ℕ) (m : Fin (lrR rB) → Bool) : QFFormula Sig (lrR rB) :=
  QFFormula.bigAnd (((List.finRange (lrR rB)).filter fun j => m j).map (lrNe rB))

/-- The guard: the input atom equals the live register `i` and differs from the live registers
before it. -/
def lrMatch (rB : ℕ) (m : Fin (lrR rB) → Bool) (i : Fin (lrR rB)) : QFFormula Sig (lrR rB) :=
  .and (lrEq rB i)
    (QFFormula.bigAnd
      (((List.finRange (lrR rB)).filter fun j => m j && decide (j < i)).map (lrNe rB)))

section Eval

variable {M : RelStructure Sig Atom} {rB : ℕ}

theorem evalPartial_and' {n : ℕ} {a : Fin n → Option Atom} {x : Atom}
    {φ ψ : QFFormula Sig n} :
    QFFormula.evalPartial M a x (.and φ ψ) ↔
      QFFormula.evalPartial M a x φ ∧ QFFormula.evalPartial M a x ψ := by
  simp only [QFFormula.evalPartial, QFFormula.usedRegs, QFFormula.evalTotal, Finset.mem_union]
  constructor
  · rintro ⟨h, h₁, h₂⟩
    exact ⟨⟨fun i hi => h i (Or.inl hi), h₁⟩, fun i hi => h i (Or.inr hi), h₂⟩
  · rintro ⟨⟨h₁, e₁⟩, h₂, e₂⟩
    exact ⟨fun i hi => hi.elim (h₁ i) (h₂ i), e₁, e₂⟩

theorem evalPartial_bigAnd' {n : ℕ} {a : Fin n → Option Atom} {x : Atom}
    {l : List (QFFormula Sig n)} :
    QFFormula.evalPartial M a x (QFFormula.bigAnd l) ↔ ∀ φ ∈ l, QFFormula.evalPartial M a x φ := by
  induction l with
  | nil => exact ⟨fun _ _ h => by simp at h, fun _ => evalPartial_top'⟩
  | cons φ l ih =>
    rw [QFFormula.bigAnd, evalPartial_and', ih]
    simp

theorem evalPartial_lrEq {a : Fin (lrR rB) → Option Atom} {x : Atom} {i : Fin (lrR rB)} :
    QFFormula.evalPartial M a x (lrEq rB i) ↔ a i = some x := by
  simp only [QFFormula.evalPartial, lrEq, QFFormula.usedRegs, QFFormula.evalTotal,
    QFFormula.evalVar, Option.toFinset_none, Option.toFinset_some, Finset.empty_union,
    Finset.mem_singleton, forall_eq]
  cases h : a i with
  | none => simp
  | some y => simp [eq_comm]

theorem evalPartial_lrNe {a : Fin (lrR rB) → Option Atom} {x : Atom} {i : Fin (lrR rB)} :
    QFFormula.evalPartial M a x (lrNe rB i) ↔ ∃ y, a i = some y ∧ x ≠ y := by
  simp only [QFFormula.evalPartial, lrNe, lrEq, QFFormula.usedRegs, QFFormula.evalTotal,
    QFFormula.evalVar, Option.toFinset_none, Option.toFinset_some, Finset.empty_union,
    Finset.mem_singleton, forall_eq]
  cases h : a i with
  | none => simp
  | some y => simp

theorem evalPartial_lrNew {a : Fin (lrR rB) → Option Atom} {x : Atom}
    {m : Fin (lrR rB) → Bool} :
    QFFormula.evalPartial M a x (lrNew rB m) ↔ ∀ j, m j = true → ∃ y, a j = some y ∧ x ≠ y := by
  rw [lrNew, evalPartial_bigAnd', List.forall_mem_map]
  simp only [List.mem_filter, List.mem_finRange, true_and, evalPartial_lrNe]

theorem evalPartial_lrMatch {a : Fin (lrR rB) → Option Atom} {x : Atom}
    {m : Fin (lrR rB) → Bool} {i : Fin (lrR rB)} :
    QFFormula.evalPartial M a x (lrMatch rB m i) ↔
      a i = some x ∧ ∀ j, m j = true → j < i → ∃ y, a j = some y ∧ x ≠ y := by
  rw [lrMatch, evalPartial_and', evalPartial_lrEq, evalPartial_bigAnd', List.forall_mem_map]
  simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq,
    evalPartial_lrNe, and_imp]

theorem evalTotal_lrNew {reg : Fin (lrR rB) → Atom} {x : Atom} {m : Fin (lrR rB) → Bool} :
    QFFormula.evalTotal M reg x (lrNew rB m) → ∀ j, m j = true → x ≠ reg j := by
  rw [lrNew, QFFormula.evalTotal_bigAnd, List.forall_mem_map]
  intro h j hj hx
  exact h j (List.mem_filter.mpr ⟨List.mem_finRange j, hj⟩) hx

theorem evalTotal_lrMatch {reg : Fin (lrR rB) → Atom} {x : Atom} {m : Fin (lrR rB) → Bool}
    {i : Fin (lrR rB)} :
    QFFormula.evalTotal M reg x (lrMatch rB m i) →
      x = reg i ∧ ∀ j, m j = true → j < i → x ≠ reg j := by
  rintro ⟨h₁, h₂⟩
  rw [QFFormula.evalTotal_bigAnd, List.forall_mem_map] at h₂
  refine ⟨h₁, fun j hj hji hx => h₂ j (List.mem_filter.mpr ⟨List.mem_finRange j, ?_⟩) hx⟩
  simp [hj, hji]

end Eval

/-- A register that is not live in `m` (the first one), or `0` when all are live. -/
def lrFree (rB : ℕ) (m : Fin (lrR rB) → Bool) : Fin (lrR rB) :=
  ((List.finRange (lrR rB)).find? fun j => !m j).getD ⟨0, lrR_pos rB⟩

theorem lrFree_spec {rB : ℕ} {m : Fin (lrR rB) → Bool} (h : ∃ j, m j = false) :
    m (lrFree rB m) = false := by
  obtain ⟨j, hj⟩ := h
  unfold lrFree
  cases hf : (List.finRange (lrR rB)).find? (fun j => !m j) with
  | none =>
    have := List.find?_eq_none.mp hf j (List.mem_finRange j)
    simp [hj] at this
  | some k =>
    have := List.find?_some hf
    simpa using this

/-- A red letter matching the live register `i`: nothing changes. -/
def lrRedMatch (rB : ℕ) (m : Fin (lrR rB) → Bool) (i : Fin (lrR rB)) :
    TransitionRule (Option (Fin (lrR rB) → Bool)) Color Sig (lrR rB) :=
  ⟨some m, .red, lrMatch rB m i, none, some m⟩

/-- A blue letter matching the live register `i`: the register dies. -/
def lrBlueMatch (rB : ℕ) (m : Fin (lrR rB) → Bool) (i : Fin (lrR rB)) :
    TransitionRule (Option (Fin (lrR rB) → Bool)) Color Sig (lrR rB) :=
  ⟨some m, .blue, lrMatch rB m i, none, some (Function.update m i false)⟩

/-- A red letter with a new atom: store it in a free register, or overflow when the capacity `rB`
is used up. -/
def lrRedNew (rB : ℕ) (m : Fin (lrR rB) → Bool) :
    TransitionRule (Option (Fin (lrR rB) → Bool)) Color Sig (lrR rB) :=
  if rB = 0 ∨ ∀ j, m j = true then ⟨some m, .red, lrNew rB m, none, none⟩
  else ⟨some m, .red, lrNew rB m, some (lrFree rB m), some (Function.update m (lrFree rB m) true)⟩

/-- A blue letter with a new atom: nothing changes. -/
def lrBlueNew (rB : ℕ) (m : Fin (lrR rB) → Bool) :
    TransitionRule (Option (Fin (lrR rB) → Bool)) Color Sig (lrR rB) :=
  ⟨some m, .blue, lrNew rB m, none, some m⟩

/-- After an overflow every letter is read. -/
def lrLoop (rB : ℕ) (c : Color) :
    TransitionRule (Option (Fin (lrR rB) → Bool)) Color Sig (lrR rB) :=
  ⟨none, c, .top, none, none⟩

theorem lrRedNew_src (rB : ℕ) (m : Fin (lrR rB) → Bool) :
    (lrRedNew (Sig := Sig) rB m).src = some m := by
  unfold lrRedNew
  split <;> rfl

theorem lrRedNew_label (rB : ℕ) (m : Fin (lrR rB) → Bool) :
    (lrRedNew (Sig := Sig) rB m).label = .red := by
  unfold lrRedNew
  split <;> rfl

theorem lrRedNew_guard (rB : ℕ) (m : Fin (lrR rB) → Bool) :
    (lrRedNew (Sig := Sig) rB m).guard = lrNew rB m := by
  unfold lrRedNew
  split <;> rfl

variable (M : RelStructure Sig Atom)

/-- **The bounded live-red automaton.** A deterministic register automaton with `max 1 rB`
registers whose state is a mask of live registers, or `none` after an overflow. While at most `rB`
atoms are live, the live registers hold exactly the live red atoms; a red letter with a new atom
when the capacity is used up leads to the accepting sink `none`. Masks with a live register
accept. -/
def liveRedBoundDRA (rB : ℕ) :
    RegisterAutomaton M Color (Option (Fin (lrR rB) → Bool)) (lrR rB) where
  init := {some fun _ => false}
  accept := {q | q = none ∨ ∃ m, q = some m ∧ ∃ i, m i = true}
  rules := {t | (∃ m i, m i = true ∧ (t = lrRedMatch rB m i ∨ t = lrBlueMatch rB m i)) ∨
    (∃ m, t = lrRedNew rB m ∨ t = lrBlueNew rB m) ∨ ∃ c, t = lrLoop rB c}
  rules_finite := by
    refine ((((Set.finite_range fun mi : (Fin (lrR rB) → Bool) × Fin (lrR rB) =>
        lrRedMatch (Sig := Sig) rB mi.1 mi.2).union
      (Set.finite_range fun mi : (Fin (lrR rB) → Bool) × Fin (lrR rB) =>
        lrBlueMatch (Sig := Sig) rB mi.1 mi.2)).union
      ((Set.finite_range (lrRedNew (Sig := Sig) rB)).union
        (Set.finite_range (lrBlueNew (Sig := Sig) rB)))).union
      (Set.finite_range (lrLoop (Sig := Sig) rB))).subset ?_
    rintro t (⟨m, i, -, rfl | rfl⟩ | ⟨m, rfl | rfl⟩ | ⟨c, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨(m, i), rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨(m, i), rfl⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨m, rfl⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨m, rfl⟩))
    · exact Or.inr ⟨c, rfl⟩

variable {M}

theorem lr_sat_match_new {rB : ℕ} {m : Fin (lrR rB) → Bool} {i : Fin (lrR rB)}
    (hi : m i = true) (h : QFFormula.Satisfiable M (.and (lrMatch rB m i) (lrNew rB m))) :
    False := by
  obtain ⟨reg, x, h₁, h₂⟩ := h
  exact evalTotal_lrNew h₂ i hi (evalTotal_lrMatch h₁).1

theorem lr_sat_new_match {rB : ℕ} {m : Fin (lrR rB) → Bool} {i : Fin (lrR rB)}
    (hi : m i = true) (h : QFFormula.Satisfiable M (.and (lrNew rB m) (lrMatch rB m i))) :
    False := by
  obtain ⟨reg, x, h₁, h₂⟩ := h
  exact evalTotal_lrNew h₁ i hi (evalTotal_lrMatch h₂).1

theorem lr_sat_match_match {rB : ℕ} {m : Fin (lrR rB) → Bool} {i i' : Fin (lrR rB)}
    (hi : m i = true) (hi' : m i' = true) (hne : i ≠ i')
    (h : QFFormula.Satisfiable M (.and (lrMatch rB m i) (lrMatch rB m i'))) : False := by
  obtain ⟨reg, x, h₁, h₂⟩ := h
  obtain ⟨hx₁, hlt₁⟩ := evalTotal_lrMatch h₁
  obtain ⟨hx₂, hlt₂⟩ := evalTotal_lrMatch h₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hlt₂ i hi hlt hx₁
  · exact hlt₁ i' hi' hlt hx₂

/-- `liveRedBoundDRA` is syntactically deterministic. -/
theorem liveRedBoundDRA_isDeterministic (rB : ℕ) : (liveRedBoundDRA M rB).IsDeterministic := by
  refine ⟨⟨some fun _ => false, rfl, fun q hq => hq⟩, ?_⟩
  rintro t₁ (⟨m₁, i₁, hi₁, rfl | rfl⟩ | ⟨m₁, rfl | rfl⟩ | ⟨c₁, rfl⟩)
    t₂ (⟨m₂, i₂, hi₂, rfl | rfl⟩ | ⟨m₂, rfl | rfl⟩ | ⟨c₂, rfl⟩) hsrc hlab hsat
  · obtain rfl : m₁ = m₂ := Option.some.inj hsrc
    exact ⟨rfl, rfl⟩
  · cases hlab
  · rw [lrRedNew_src] at hsrc
    obtain rfl : m₁ = m₂ := Option.some.inj hsrc
    rw [lrRedNew_guard] at hsat
    exact (lr_sat_match_new hi₁ hsat).elim
  · cases hlab
  · cases hsrc
  · cases hlab
  · obtain rfl : m₁ = m₂ := Option.some.inj hsrc
    by_cases hii : i₁ = i₂
    · subst hii
      exact ⟨rfl, rfl⟩
    · exact (lr_sat_match_match hi₁ hi₂ hii hsat).elim
  · rw [lrRedNew_label] at hlab
    cases hlab
  · obtain rfl : m₁ = m₂ := Option.some.inj hsrc
    exact (lr_sat_match_new hi₁ hsat).elim
  · cases hsrc
  · rw [lrRedNew_src] at hsrc
    obtain rfl : m₁ = m₂ := Option.some.inj hsrc
    rw [lrRedNew_guard] at hsat
    exact (lr_sat_new_match hi₂ hsat).elim
  · rw [lrRedNew_label] at hlab
    cases hlab
  · rw [lrRedNew_src, lrRedNew_src] at hsrc
    obtain rfl : m₁ = m₂ := Option.some.inj hsrc
    exact ⟨rfl, rfl⟩
  · rw [lrRedNew_label] at hlab
    cases hlab
  · rw [lrRedNew_src] at hsrc
    cases hsrc
  · cases hlab
  · obtain rfl : m₁ = m₂ := Option.some.inj hsrc
    exact (lr_sat_new_match hi₂ hsat).elim
  · rw [lrRedNew_label] at hlab
    cases hlab
  · obtain rfl : m₁ = m₂ := Option.some.inj hsrc
    exact ⟨rfl, rfl⟩
  · cases hsrc
  · cases hsrc
  · cases hsrc
  · rw [lrRedNew_src] at hsrc
    cases hsrc
  · cases hsrc
  · obtain rfl : c₁ = c₂ := hlab
    exact ⟨rfl, rfl⟩

/-! The steps used along a run. -/

section Steps

variable {rB : ℕ} {m : Fin (lrR rB) → Bool} {a : Fin (lrR rB) → Option Atom} {x : Atom}

theorem lr_step_loop {c : Config (Option (Fin (lrR rB) → Bool)) Atom (lrR rB)}
    (hc : c.state = none) (p : Color × Atom) :
    (liveRedBoundDRA M rB).Step c p ⟨none, c.regs⟩ :=
  ⟨lrLoop rB p.1, Or.inr (Or.inr ⟨p.1, rfl⟩), hc.symm, rfl, rfl,
    QFFormula.evalPartial_top _ _, rfl⟩

theorem lr_step_red_match {i : Fin (lrR rB)} (hi : m i = true)
    (hg : QFFormula.evalPartial M a x (lrMatch rB m i)) :
    (liveRedBoundDRA M rB).Step ⟨some m, a⟩ (.red, x) ⟨some m, a⟩ :=
  ⟨lrRedMatch rB m i, Or.inl ⟨m, i, hi, Or.inl rfl⟩, rfl, rfl, rfl, hg, rfl⟩

theorem lr_step_blue_match {i : Fin (lrR rB)} (hi : m i = true)
    (hg : QFFormula.evalPartial M a x (lrMatch rB m i)) :
    (liveRedBoundDRA M rB).Step ⟨some m, a⟩ (.blue, x) ⟨some (Function.update m i false), a⟩ :=
  ⟨lrBlueMatch rB m i, Or.inl ⟨m, i, hi, Or.inr rfl⟩, rfl, rfl, rfl, hg, rfl⟩

theorem lr_step_blue_new (hg : QFFormula.evalPartial M a x (lrNew rB m)) :
    (liveRedBoundDRA M rB).Step ⟨some m, a⟩ (.blue, x) ⟨some m, a⟩ :=
  ⟨lrBlueNew rB m, Or.inr (Or.inl ⟨m, Or.inr rfl⟩), rfl, rfl, rfl, hg, rfl⟩

theorem lr_step_red_overflow (hfull : rB = 0 ∨ ∀ j, m j = true)
    (hg : QFFormula.evalPartial M a x (lrNew rB m)) :
    (liveRedBoundDRA M rB).Step ⟨some m, a⟩ (.red, x) ⟨none, a⟩ := by
  refine ⟨lrRedNew rB m, Or.inr (Or.inl ⟨m, Or.inl rfl⟩), lrRedNew_src rB m,
    lrRedNew_label rB m, ?_, ?_, ?_⟩
  · simp only [lrRedNew, hfull, ↓reduceIte]
  · rw [lrRedNew_guard]
    exact hg
  · simp only [lrRedNew, hfull, ↓reduceIte, Config.update]

theorem lr_step_red_store (hnf : ¬(rB = 0 ∨ ∀ j, m j = true))
    (hg : QFFormula.evalPartial M a x (lrNew rB m)) :
    (liveRedBoundDRA M rB).Step ⟨some m, a⟩ (.red, x)
      ⟨some (Function.update m (lrFree rB m) true), Function.update a (lrFree rB m) (some x)⟩ := by
  refine ⟨lrRedNew rB m, Or.inr (Or.inl ⟨m, Or.inl rfl⟩), lrRedNew_src rB m,
    lrRedNew_label rB m, ?_, ?_, ?_⟩
  · simp only [lrRedNew, hnf, ↓reduceIte]
  · rw [lrRedNew_guard]
    exact hg
  · simp only [lrRedNew, hnf, ↓reduceIte, Config.update]

end Steps

/-- The invariant of `liveRedBoundDRA`: the live registers of `m` hold exactly the atoms of `S`,
each in one register. -/
def LRInv (rB : ℕ) (S : Finset Atom) (m : Fin (lrR rB) → Bool)
    (a : Fin (lrR rB) → Option Atom) : Prop :=
  (∀ i, m i = true → ∃ y, a i = some y ∧ y ∈ S) ∧ (∀ y ∈ S, ∃ i, m i = true ∧ a i = some y) ∧
    ∀ i j, m i = true → m j = true → a i = a j → i = j

theorem append_singleton_eq_append {α : Type*} {w u v : List α} {p : α}
    (h : w ++ [p] = u ++ v) : (v = [] ∧ u = w ++ [p]) ∨ ∃ v', v = v' ++ [p] ∧ w = u ++ v' := by
  induction v using List.reverseRecOn with
  | nil => exact Or.inl ⟨rfl, by simpa using h.symm⟩
  | append_singleton v' q _ =>
    rw [← List.append_assoc] at h
    obtain ⟨hw, rfl⟩ := List.append_singleton_inj.mp h
    exact Or.inr ⟨v', rfl, hw⟩

/-- **The run of `liveRedBoundDRA`.** Along every word the automaton has a run; it ends in the
sink `none` exactly after some prefix had more than `rB` live red atoms, and otherwise in a mask
satisfying the invariant for the live red atoms of the word. -/
theorem liveRedBoundDRA_run [DecidableEq Atom] (rB : ℕ) (w : List (Color × Atom)) :
    ∃ c, (liveRedBoundDRA M rB).Run (Config.init (some fun _ => false)) w c ∧
      ((c.state = none ∧ ∃ u v, w = u ++ v ∧ rB < (liveRedAtoms u).card) ∨
        ∃ m, c.state = some m ∧ LRInv rB (liveRedAtoms w) m c.regs ∧
          ∀ u v, w = u ++ v → (liveRedAtoms u).card ≤ rB) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨_, .nil _, Or.inr ⟨fun _ => false, rfl, ⟨fun i h => ?_, fun y hy => ?_,
      fun i _ h => ?_⟩, fun u v huv => ?_⟩⟩
    · cases h
    · simp [liveRedAtoms] at hy
    · cases h
    · obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp huv.symm
      simp [liveRedAtoms]
  | append_singleton w p ih =>
    obtain ⟨⟨st, a⟩, hrun, hc⟩ := ih
    obtain ⟨col, x⟩ := p
    rcases hc with ⟨hnone, u, v, rfl, hu⟩ | ⟨m, hm, ⟨hlive, hcover, hinj⟩, hbound⟩
    · exact ⟨⟨none, a⟩, hrun.append (.cons (lr_step_loop hnone _) (.nil _)),
        Or.inl ⟨rfl, u, v ++ [(col, x)], by simp, hu⟩⟩
    change st = some m at hm
    subst hm
    dsimp only at hlive hcover hinj
    have hstep_eq := liveRedAtoms_append_singleton w (col, x)
    have hSb : (liveRedAtoms w).card ≤ rB := hbound w [] (by simp)
    -- prefixes of the extended word
    have hpre : ∀ T : Finset Atom, liveRedAtoms (w ++ [(col, x)]) = T → T.card ≤ rB →
        ∀ u v, w ++ [(col, x)] = u ++ v → (liveRedAtoms u).card ≤ rB := by
      intro T hT hTb u v huv
      rcases append_singleton_eq_append huv with ⟨-, rfl⟩ | ⟨v', -, hw⟩
      · rw [hT]
        exact hTb
      · exact hbound u v' hw
    have hnew : x ∉ liveRedAtoms w → QFFormula.evalPartial M a x (lrNew rB m) := fun hx =>
      evalPartial_lrNew.mpr fun j hj => by
        obtain ⟨y, hy, hyS⟩ := hlive j hj
        exact ⟨y, hy, fun h => hx (h ▸ hyS)⟩
    have hmatch : ∀ i, m i = true → a i = some x →
        QFFormula.evalPartial M a x (lrMatch rB m i) := fun i hi hai =>
      evalPartial_lrMatch.mpr ⟨hai, fun j hj hji => by
        obtain ⟨y, hy, -⟩ := hlive j hj
        refine ⟨y, hy, fun hxy => ?_⟩
        have := hinj j i hj hi (by rw [hy, hai, hxy])
        exact absurd this (ne_of_lt hji)⟩
    cases col with
    | red =>
      have hT : liveRedAtoms (w ++ [(.red, x)]) = insert x (liveRedAtoms w) := hstep_eq
      by_cases hx : x ∈ liveRedAtoms w
      · obtain ⟨i, hi, hai⟩ := hcover x hx
        have hT' : liveRedAtoms (w ++ [(.red, x)]) = liveRedAtoms w := by
          rw [hT, Finset.insert_eq_of_mem hx]
        refine ⟨⟨some m, a⟩, hrun.append (.cons (lr_step_red_match hi (hmatch i hi hai))
          (.nil _)), Or.inr ⟨m, rfl, ?_, hpre _ hT' hSb⟩⟩
        rw [hT']
        exact ⟨hlive, hcover, hinj⟩
      · by_cases hfull : rB = 0 ∨ ∀ j, m j = true
        · refine ⟨⟨none, a⟩, hrun.append (.cons (lr_step_red_overflow hfull (hnew hx))
            (.nil _)), Or.inl ⟨rfl, w ++ [(.red, x)], [], by simp, ?_⟩⟩
          rw [hT, Finset.card_insert_of_notMem hx]
          rcases hfull with h0 | hall
          · omega
          · have hR : lrR rB ≤ (liveRedAtoms w).card := by
              have hsub : (Finset.univ : Finset (Fin (lrR rB))).image (fun i => (a i).getD x) ⊆
                  liveRedAtoms w := by
                intro y hy
                obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
                obtain ⟨y', hy', hyS⟩ := hlive i (hall i)
                simpa [hy'] using hyS
              have hinj' : Function.Injective fun i => (a i).getD x := by
                intro i j hij
                obtain ⟨y, hy, -⟩ := hlive i (hall i)
                obtain ⟨y', hy', -⟩ := hlive j (hall j)
                simp only [hy, hy', Option.getD_some] at hij
                exact hinj i j (hall i) (hall j) (by rw [hy, hy', hij])
              have := Finset.card_le_card hsub
              rwa [Finset.card_image_of_injective _ hinj', Finset.card_univ,
                Fintype.card_fin] at this
            have hRB : rB ≤ lrR rB := le_max_right 1 rB
            omega
        · have hrB : rB ≠ 0 := fun h => hfull (Or.inl h)
          have hfree : ∃ j, m j = false := by
            by_contra hno
            apply hfull
            right
            intro j
            by_contra hj
            exact hno ⟨j, by simpa using hj⟩
          have hjf : m (lrFree rB m) = false := lrFree_spec hfree
          set j := lrFree rB m with hj
          have hcard : (liveRedAtoms w).card + 1 ≤ rB := by
            have h1 : liveRedAtoms w ⊆ (Finset.univ.filter fun i => m i = true).image
                fun i => (a i).getD x := by
              intro y hy
              obtain ⟨i, hi, hai⟩ := hcover y hy
              exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
                by simp [hai]⟩
            have h2 : (Finset.univ.filter fun i => m i = true) ⊆ Finset.univ.erase j := by
              intro i hi
              refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
              rw [h] at hi
              simp [hjf] at hi
            have h3 := Finset.card_le_card h1
            have h4 := Finset.card_image_le (s := Finset.univ.filter fun i => m i = true)
              (f := fun i => (a i).getD x)
            have h5 := Finset.card_le_card h2
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin] at h5
            have hR : lrR rB = rB := max_eq_right (Nat.one_le_iff_ne_zero.mpr hrB)
            omega
          refine ⟨⟨some (Function.update m j true), Function.update a j (some x)⟩,
            hrun.append (.cons (lr_step_red_store hfull (hnew hx)) (.nil _)),
            Or.inr ⟨_, rfl, ?_, hpre _ hT (by rw [Finset.card_insert_of_notMem hx]; exact hcard)⟩⟩
          rw [hT]
          dsimp only
          refine ⟨fun i hi => ?_, fun y hy => ?_, fun i i' hi hi' h => ?_⟩
          · by_cases hij : i = j
            · subst hij
              exact ⟨x, by simp, Finset.mem_insert_self _ _⟩
            · rw [Function.update_of_ne hij] at hi
              obtain ⟨y, hy, hyS⟩ := hlive i hi
              exact ⟨y, by rw [Function.update_of_ne hij]; exact hy, Finset.mem_insert_of_mem hyS⟩
          · rcases Finset.mem_insert.mp hy with rfl | hy
            · exact ⟨j, by simp, by simp⟩
            · obtain ⟨i, hi, hai⟩ := hcover y hy
              have hij : i ≠ j := fun h => by
                rw [h, hjf] at hi
                cases hi
              exact ⟨i, by rw [Function.update_of_ne hij]; exact hi,
                by rw [Function.update_of_ne hij]; exact hai⟩
          · by_cases hij : i = j <;> by_cases hij' : i' = j
            · rw [hij, hij']
            · rw [hij, Function.update_self, Function.update_of_ne hij'] at h
              rw [Function.update_of_ne hij'] at hi'
              obtain ⟨y, hy, hyS⟩ := hlive i' hi'
              rw [hy] at h
              exact absurd (Option.some.inj h ▸ hyS) hx
            · rw [hij', Function.update_self, Function.update_of_ne hij] at h
              rw [Function.update_of_ne hij] at hi
              obtain ⟨y, hy, hyS⟩ := hlive i hi
              rw [hy] at h
              exact absurd (Option.some.inj h ▸ hyS) hx
            · rw [Function.update_of_ne hij, Function.update_of_ne hij'] at h
              rw [Function.update_of_ne hij] at hi
              rw [Function.update_of_ne hij'] at hi'
              exact hinj i i' hi hi' h
    | blue =>
      have hT : liveRedAtoms (w ++ [(.blue, x)]) = (liveRedAtoms w).erase x := hstep_eq
      have hTb : ((liveRedAtoms w).erase x).card ≤ rB :=
        (Finset.card_erase_le).trans hSb
      by_cases hx : x ∈ liveRedAtoms w
      · obtain ⟨i, hi, hai⟩ := hcover x hx
        refine ⟨⟨some (Function.update m i false), a⟩, hrun.append
          (.cons (lr_step_blue_match hi (hmatch i hi hai)) (.nil _)),
          Or.inr ⟨_, rfl, ?_, hpre _ hT hTb⟩⟩
        rw [hT]
        dsimp only
        refine ⟨fun i' hi' => ?_, fun y hy => ?_, fun i₁ i₂ h₁ h₂ h => ?_⟩
        · have hne : i' ≠ i := fun h => by
            rw [h, Function.update_self] at hi'
            cases hi'
          rw [Function.update_of_ne hne] at hi'
          obtain ⟨y, hy, hyS⟩ := hlive i' hi'
          exact ⟨y, hy, Finset.mem_erase.mpr ⟨fun hyx => hne (hinj i' i hi' hi
            (by rw [hy, hai, hyx])), hyS⟩⟩
        · obtain ⟨hyx, hyS⟩ := Finset.mem_erase.mp hy
          obtain ⟨i', hi', hai'⟩ := hcover y hyS
          have hne : i' ≠ i := fun h => hyx (Option.some.inj (by rw [← hai', ← hai, h]))
          exact ⟨i', by rw [Function.update_of_ne hne]; exact hi', hai'⟩
        · have hne₁ : i₁ ≠ i := fun h => by
            rw [h, Function.update_self] at h₁
            cases h₁
          have hne₂ : i₂ ≠ i := fun h => by
            rw [h, Function.update_self] at h₂
            cases h₂
          rw [Function.update_of_ne hne₁] at h₁
          rw [Function.update_of_ne hne₂] at h₂
          exact hinj i₁ i₂ h₁ h₂ h
      · have hT' : liveRedAtoms (w ++ [(.blue, x)]) = liveRedAtoms w := by
          rw [hT, Finset.erase_eq_of_notMem hx]
        refine ⟨⟨some m, a⟩, hrun.append (.cons (lr_step_blue_new (hnew hx)) (.nil _)),
          Or.inr ⟨m, rfl, ?_, hpre _ hT' hSb⟩⟩
        rw [hT']
        exact ⟨hlive, hcover, hinj⟩

/-- **The language of `liveRedBoundDRA`**: the words with a prefix of more than `rB` live red
atoms, and the words with a live red atom. -/
theorem liveRedBoundDRA_language [DecidableEq Atom] (rB : ℕ) :
    (liveRedBoundDRA M rB).language =
      {w | (∃ u v, w = u ++ v ∧ rB < (liveRedAtoms u).card) ∨ (liveRedAtoms w).Nonempty} := by
  ext w
  obtain ⟨c, hrun, hc⟩ := liveRedBoundDRA_run (M := M) rB w
  constructor
  · intro hw
    obtain ⟨q₀, hq₀, cf, hrf, hacc⟩ := (RegisterAutomaton.mem_language_iff _ _).mp hw
    obtain rfl : q₀ = some fun _ => false := hq₀
    obtain rfl : cf = c := RegisterAutomaton.reachable_subsingleton_of_isDeterministic
      (liveRedBoundDRA_isDeterministic rB) w ⟨_, rfl, hrf⟩ ⟨_, rfl, hrun⟩
    rcases hc with ⟨-, h⟩ | ⟨m, hm, ⟨hlive, -, -⟩, -⟩
    · exact Or.inl h
    · rcases hacc with h | ⟨m', hm', i, hi⟩
      · rw [hm] at h
        cases h
      · rw [hm] at hm'
        obtain rfl := Option.some.inj hm'
        obtain ⟨y, -, hy⟩ := hlive i hi
        exact Or.inr ⟨y, hy⟩
  · intro hw
    refine (RegisterAutomaton.mem_language_iff _ _).mpr ⟨_, rfl, c, hrun, ?_⟩
    rcases hc with ⟨hnone, -⟩ | ⟨m, hm, ⟨-, hcover, -⟩, hbound⟩
    · exact Or.inl hnone
    · rcases hw with ⟨u, v, rfl, hu⟩ | ⟨y, hy⟩
      · exact absurd (hbound u v rfl) (Nat.not_le.mpr hu)
      · obtain ⟨i, hi, -⟩ := hcover y hy
        exact Or.inr ⟨m, hm, i, hi⟩

end LiveRedDRA

section Separators

variable {Atom : Type*}

/-- **Deterministic separators against automata with guessing.** Over infinite equality atoms,
for every register automaton with guessing `B` (any number `rB` of registers, any states) whose
language is disjoint from `existsLastRedLang`, some deterministic register automaton accepts all
of `existsLastRedLang` and nothing of `B`'s language, although `existsLastRedLang` itself is not
deterministic. -/
theorem exists_dra_separator_existsLastRed_of_disjoint_gra [DecidableEq Atom] [Infinite Atom]
    {Q : Type*} {rB : ℕ} (B : GuessingRA (eqStructure Atom) Color Q rB)
    (hB : Disjoint (existsLastRedLang : Language (Color × Atom)) B.language) :
    ∃ L : Language (Color × Atom), IsDRARecognizable (eqStructure Atom) L ∧
      (∀ w ∈ (existsLastRedLang : Language (Color × Atom)), w ∈ L) ∧ Disjoint L B.language := by
  refine ⟨(liveRedBoundDRA (eqStructure Atom) rB).language, ⟨lrR rB, lrR_pos rB, _,
    inferInstance, _, liveRedBoundDRA_isDeterministic rB, rfl⟩, fun w hw => ?_, ?_⟩
  · rw [liveRedBoundDRA_language]
    exact Or.inr hw
  · rw [disjoint_iff_inf_le, liveRedBoundDRA_language]
    intro w hw
    obtain ⟨hD, hBw⟩ := hw
    rcases hD with ⟨u, v, rfl, hu⟩ | hE
    · exact absurd (card_liveRedAtoms_le_of_disjoint_gra B hB hBw) (Nat.not_le.mpr hu)
    · exact (disjoint_iff_inf_le.mp hB) ⟨hE, hBw⟩

/-- **Unambiguous separators with guessing.** The deterministic separator, read as an automaton
with guessing, is unambiguous. -/
theorem exists_gura_separator_existsLastRed_of_disjoint_gra [DecidableEq Atom] [Infinite Atom]
    {Q : Type*} {rB : ℕ} (B : GuessingRA (eqStructure Atom) Color Q rB)
    (hB : Disjoint (existsLastRedLang : Language (Color × Atom)) B.language) :
    ∃ L : Language (Color × Atom), IsGURARecognizable (eqStructure Atom) L ∧
      (∀ w ∈ (existsLastRedLang : Language (Color × Atom)), w ∈ L) ∧ Disjoint L B.language := by
  obtain ⟨L, ⟨r, hr, Q', hQ', A, hdet, rfl⟩, h₁, h₂⟩ :=
    exists_dra_separator_existsLastRed_of_disjoint_gra B hB
  exact ⟨_, ⟨r, hr, Q', hQ', A.toGuessingRA, RegisterAutomaton.isUnambiguous_toGuessingRA
    (RegisterAutomaton.isUnambiguous_of_isDeterministic hdet), A.language_toGuessingRA⟩, h₁, h₂⟩

end Separators

end GuessingURASeparation

end Cslib.Automata.Register
