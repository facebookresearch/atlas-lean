/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.StackProgram.Moves
public import Mathlib.Basic.Finite.Prod

/-!
# Finite automata checking words column by column

Properties of words that are decided by a finite automaton reading the word once: rules on
adjacent letters, and comparisons of binary numbers written in two tracks of the word. A finite
family of such properties is decided by one automaton, with one set of accepting states for each
property.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.ColumnAutomata

open Cslib.Turing.MultiTapeTM.StackProgram

variable {α : Type} {ι : Type}

/-- **Properties of words decided by one finite automaton.** A family `P` of properties of the words
over `α`, indexed by `ι`, is decided by one deterministic automaton with a finite set of states, an
initial state, a transition function and a set of accepting states for every index `i`: a word has
the property `P i` exactly when the automaton, after reading the word from left to right, is in an
accepting state for `i`. -/
def Recog (P : ι → List α → Prop) : Prop :=
  ∃ (D : Type) (_ : Finite D) (d₀ : D) (δ : D → α → D) (acc : ι → D → Prop),
    ∀ i l, acc i (l.foldl δ d₀) ↔ P i l

/-- A property of the words over `α` is decided by a deterministic finite automaton (`Recog`). -/
abbrev Recog₁ (P : List α → Prop) : Prop := Recog fun _ : Unit => P

private lemma foldl_pi {D : ι → Type} (δ : ∀ i, D i → α → D i) (d : ∀ i, D i) (l : List α) (i : ι) :
    l.foldl (fun d a i => δ i (d i) a) d i = l.foldl (δ i) (d i) := by
  induction l generalizing d with
  | nil => rfl
  | cons a l ih => exact ih _

/-- If each of finitely many properties of words is decided by a finite automaton, one finite
automaton decides all of them, with a set of accepting states for every property. -/
lemma Recog.family [Finite ι] {P : ι → List α → Prop} (h : ∀ i, Recog₁ (P i)) : Recog P := by
  choose D hD d₀ δ acc hacc using h
  have := hD
  exact ⟨∀ i, D i, inferInstance, d₀, fun d a i => δ i (d i) a, fun i d => acc i () (d i),
    fun i l => by
      change acc i () (l.foldl (fun d a i => δ i (d i) a) d₀ i) ↔ _
      rw [foldl_pi]
      exact hacc i () l⟩

/- Any combination of the members of a decided family is decided. -/
private lemma Recog.combine {κ : Type} {P : ι → List α → Prop} (h : Recog P)
    (F : κ → (ι → Prop) → Prop) : Recog fun j l => F j fun i => P i l := by
  obtain ⟨D, hD, d₀, δ, acc, hacc⟩ := h
  exact ⟨D, hD, d₀, δ, fun j d => F j fun i => acc i d, fun j l => by simp only [hacc]⟩

/-- A property of words that does not depend on the word is decided by a finite automaton. -/
lemma Recog₁.const (p : Prop) : Recog₁ fun _ : List α => p :=
  ⟨Unit, inferInstance, (), fun _ _ => (), fun _ _ => p, fun _ _ => Iff.rfl⟩

/-- If two properties of words are decided by finite automata, so is the property that both of them
hold. -/
lemma Recog₁.and {P P' : List α → Prop} (h : Recog₁ P) (h' : Recog₁ P') :
    Recog₁ fun l => P l ∧ P' l := by
  have := Recog.combine (κ := Unit) (Recog.family (P := fun b : Bool => bif b then P else P')
    (by rintro (_ | _) <;> assumption)) fun _ p => p true ∧ p false
  simpa using this

/-- If each of finitely many properties of words is decided by a finite automaton, so is the
property that all of them hold. -/
lemma Recog₁.forall [Finite ι] {P : ι → List α → Prop} (h : ∀ i, Recog₁ (P i)) :
    Recog₁ fun l => ∀ i, P i l :=
  (Recog.family h).combine fun _ p => ∀ i, p i

/-- If each of finitely many properties of words is decided by a finite automaton, so is the
property that one of them holds. -/
lemma Recog₁.exists [Finite ι] {P : ι → List α → Prop} (h : ∀ i, Recog₁ (P i)) :
    Recog₁ fun l => ∃ i, P i l :=
  (Recog.family h).combine fun _ p => ∃ i, p i

/-- If two properties of words are decided by finite automata, so is the property that the first one
implies the second one. -/
lemma Recog₁.imp {P P' : List α → Prop} (h : Recog₁ P) (h' : Recog₁ P') :
    Recog₁ fun l => P l → P' l := by
  have := Recog.combine (κ := Unit) (Recog.family (P := fun b : Bool => bif b then P else P')
    (by rintro (_ | _) <;> assumption)) fun _ p => p true → p false
  simpa using this

/-- If a property of words is decided by a finite automaton, so is its negation. -/
lemma Recog₁.not {P : List α → Prop} (h : Recog₁ P) : Recog₁ fun l => ¬ P l :=
  Recog.combine (κ := Unit) h fun _ p => ¬ p ()

/-- A property of words that is equivalent to one decided by a finite automaton is decided by a
finite automaton. -/
lemma Recog₁.congr {P P' : List α → Prop} (h : Recog₁ P) (hP : ∀ l, P l ↔ P' l) : Recog₁ P' := by
  obtain ⟨D, hD, d₀, δ, acc, hacc⟩ := h
  exact ⟨D, hD, d₀, δ, acc, fun i l => (hacc i l).trans (hP l)⟩

/-! ### Rules on adjacent letters -/

/-- The class of the position `z` of a word, counted from `0`: the smaller one of `z` and `2`, which
tells the first two positions from each other and from all others. -/
def cap2 (z : ℕ) : Fin 3 := ⟨min z 2, by omega⟩

/- The rule on adjacent letters, read from left to right: `cur` is the letter at a position of
class `c`, `prev` the letter before it, if any, and `l` the rest of the word. -/
private def AdjRest (φ : Fin 3 → Option α → α → Option α → Prop) :
    Fin 3 → Option α → α → List α → Prop
  | c, prev, cur, [] => φ c prev cur none
  | c, prev, cur, a :: l => φ c prev cur (some a) ∧ AdjRest φ (cap2 (c.val + 1)) (some cur) a l

private lemma cap2_succ (s : ℕ) : cap2 ((cap2 s).val + 1) = cap2 (s + 1) :=
  Fin.ext (by simp only [cap2]; omega)

private lemma adjRest_iff (φ : Fin 3 → Option α → α → Option α → Prop) (s : ℕ) (prev : Option α)
    (cur : α) (l : List α) : AdjRest φ (cap2 s) prev cur l ↔ φ (cap2 s) prev cur l[0]? ∧
      ∀ z (hz : z < l.length), φ (cap2 (s + z + 1)) (cur :: l)[z]? l[z] l[z + 1]? := by
  induction l generalizing s prev cur with
  | nil => simp [AdjRest]
  | cons a l ih =>
    rw [AdjRest, cap2_succ, ih]
    refine and_congr Iff.rfl ?_
    constructor
    · rintro ⟨h1, h2⟩ z hz
      cases z with
      | zero => simpa using h1
      | succ z =>
        have := h2 z (by simpa using hz)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    · intro h
      refine ⟨h 0 (by simp), fun z hz => ?_⟩
      have := h (z + 1) (by simpa using hz)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

/- The next state of the automaton for a rule on adjacent letters. -/
private def adjStep (φ : Fin 3 → Option α → α → Option α → Prop)
    (d : Option (Fin 3 × Option α × α) × Prop) (a : α) :
    Option (Fin 3 × Option α × α) × Prop :=
  match d.1 with
  | none => (some (0, none, a), d.2)
  | some (c, prev, cur) => (some (cap2 (c.val + 1), some cur, a), d.2 ∧ φ c prev cur (some a))

/- The accepting states of the automaton for a rule on adjacent letters. -/
private def adjAcc (φ : Fin 3 → Option α → α → Option α → Prop)
    (d : Option (Fin 3 × Option α × α) × Prop) : Prop :=
  match d.1 with
  | none => d.2
  | some (c, prev, cur) => d.2 ∧ φ c prev cur none

private lemma adj_foldl (φ : Fin 3 → Option α → α → Option α → Prop) (l : List α) (c : Fin 3)
    (prev : Option α) (cur : α) (p : Prop) :
    adjAcc φ (l.foldl (adjStep φ) (some (c, prev, cur), p)) ↔ p ∧ AdjRest φ c prev cur l := by
  induction l generalizing c prev cur p with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, adjStep, ih, AdjRest, and_assoc]

/-- **Rules on adjacent letters.** Let `φ` be a rule on a class of positions, a letter and its two
neighbours, if any, over a finite alphabet. The property of a word that at every position `z` the
rule `φ` holds for the class `cap2 z` (the smaller one of `z` and `2`), the letter before, the
letter at `z` and the letter after it is decided by a finite automaton. -/
lemma Recog₁.adj [Finite α] (φ : Fin 3 → Option α → α → Option α → Prop) : Recog₁ fun l : List α =>
    ∀ z (hz : z < l.length), φ (cap2 z) (if z = 0 then none else l[z - 1]?) l[z] l[z + 1]? := by
  refine ⟨Option (Fin 3 × Option α × α) × Prop, inferInstance, (none, True), adjStep φ,
    fun _ => adjAcc φ, fun _ l => ?_⟩
  cases l with
  | nil => simp [adjAcc]
  | cons a l =>
    change adjAcc φ (l.foldl (adjStep φ) (some (cap2 0, none, a), True)) ↔ _
    rw [adj_foldl, true_and, adjRest_iff]
    constructor
    · rintro ⟨h1, h2⟩ z hz
      cases z with
      | zero => simpa using h1
      | succ z =>
        have := h2 z (by simpa using hz)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    · intro h
      refine ⟨h 0 (by simp), fun z hz => ?_⟩
      have := h (z + 1) (by simpa using hz)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

/-! ### Comparing binary numbers -/

/-- Let `f` and `g` read a bit from every letter. The property of a word that the number it writes
in binary through `f`, least significant bit first, is smaller than the one it writes through `g` is
decided by a finite automaton. -/
lemma Recog₁.natOf_lt (f g : α → Bool) :
    Recog₁ fun l : List α => natOf (l.map f) < natOf (l.map g) := by
  refine ⟨Bool, inferInstance, false, fun d a => if f a = g a then d else g a, fun _ d => d = true,
    fun _ l => ?_⟩
  have key : ∀ (l : List α) (d : Bool),
      l.foldl (fun d a => if f a = g a then d else g a) d = true ↔
        natOf (l.map f) < natOf (l.map g) ∨ (natOf (l.map f) = natOf (l.map g) ∧ d = true) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro d
      rw [List.foldl_cons, ih]
      simp only [List.map_cons, natOf_cons]
      cases f a <;> cases g a <;> cases d <;> simp <;> omega
  simpa using key l false

/-- Let `f` and `g` read a bit from every letter. The property of a word that the number it writes
in binary through `f`, least significant bit first, is equal to the one it writes through `g` is
decided by a finite automaton. -/
lemma Recog₁.natOf_eq (f g : α → Bool) :
    Recog₁ fun l : List α => natOf (l.map f) = natOf (l.map g) := by
  refine ⟨Bool, inferInstance, true, fun d a => d && (f a == g a), fun _ d => d = true,
    fun _ l => ?_⟩
  have key : ∀ (l : List α) (d : Bool), (l.foldl (fun d a => d && (f a == g a)) d) =
      true ↔ natOf (l.map f) = natOf (l.map g) ∧ d = true := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro d
      rw [List.foldl_cons, ih]
      simp only [List.map_cons, natOf_cons]
      cases f a <;> cases g a <;> cases d <;> simp <;> omega
  simpa using key l true

/-- Let `f` and `g` read a bit from every letter. The property of a word that the number it writes
in binary through `f`, least significant bit first, is the successor of the one it writes through
`g` is decided by a finite automaton. -/
lemma Recog₁.natOf_succ (f g : α → Bool) :
    Recog₁ fun l : List α => natOf (l.map f) = natOf (l.map g) + 1 := by
  -- the state tells whether a carry is still to be added, and whether the word is still correct
  refine ⟨Bool × Bool, inferInstance, (true, true),
    fun d a => (d.1 && g a, d.2 && (f a == (d.1 ^^ g a))), fun _ d => d = (false, true),
    fun _ l => ?_⟩
  have key : ∀ (l : List α) (c p : Bool),
      (l.foldl (fun d a => (d.1 && g a, d.2 && (f a == (d.1 ^^ g a)))) (c, p)) = (false, true) ↔
        natOf (l.map f) = natOf (l.map g) + c.toNat ∧ p = true := by
    intro l
    induction l with
    | nil => intro c p; cases c <;> cases p <;> simp
    | cons a l ih =>
      intro c p
      rw [List.foldl_cons, ih]
      simp only [List.map_cons, natOf_cons]
      cases f a <;> cases g a <;> cases c <;> cases p <;> simp <;> omega
  simpa using key l true true

end Cslib.Complexity.ColumnAutomata
