/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TagSystem
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Computability.StateTransition
import Mathlib.Data.List.OfFn

/-!
# Reverse tag simulation of Post 2-tag systems

A reverse tag system reads both ends of the word and deletes according to its output.
In this variant of the indexed production construction, the first emission deletes the
two old letters. The remaining emissions read their position from the tail and delete
nothing. A singleton can therefore finish an interrupted production, but a singleton at
a production boundary halts immediately.

`PostTwoTagSystem.runSteps_prefix` identifies every intermediate word.
`PostTwoTagSystem.halts_iff` compares termination from the two initial words.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib

open StepFunction StateTransition

/-- A reverse tag system over a finite alphabet, with a nonempty initial word.

Source: Marcel Celaya and Frank Ruskey, [*An Undecidable Nested Recurrence
Relation*](https://arxiv.org/html/1203.0586v1), CiE 2012, §§2–3 (not read; unverified). -/
structure ReverseTagSystem (Γ : Type) [Finite Γ] where
  /-- The head and tail together select one output letter. -/
  produce : Γ → Γ → Γ
  /-- The output letter determines the number of old letters to delete. -/
  deletion : Γ → ℕ
  /-- Starting word. -/
  initial : List Γ
  /-- The starting word has both a head and a tail. -/
  initial_ne_nil : initial ≠ []

variable {Γ : Type} [Finite Γ]

/-- Emit the letter selected by both endpoints, deleting the indicated number of old
letters. Equality with the old length leaves the emitted singleton. Excess deletion
halts without a successor, as does an empty input.

Source: Marcel Celaya and Frank Ruskey, [*An Undecidable Nested Recurrence
Relation*](https://arxiv.org/html/1203.0586v1), CiE 2012, §§2–3 (not read; unverified). -/
def ReverseTagSystem.step (T : ReverseTagSystem Γ) : List Γ → Option (List Γ)
  | [] => none
  | x :: xs =>
    let y := T.produce x ((x :: xs).getLast (by simp))
    if T.deletion y ≤ (x :: xs).length then
      some ((x :: xs).drop (T.deletion y) ++ [y])
    else none

/-- If the selected deletion equals the old length, the emitted letter is the entire
successor word, by `List.drop_length` in `ReverseTagSystem.step`. -/
theorem ReverseTagSystem.step_of_deletion_eq_length (T : ReverseTagSystem Γ)
    (x : Γ) (xs : List Γ) (h : T.deletion (T.produce x ((x :: xs).getLast (by simp))) =
      (x :: xs).length) :
    T.step (x :: xs) = some [T.produce x ((x :: xs).getLast (by simp))] := by
  simp only [ReverseTagSystem.step, h, le_refl, ite_true, List.drop_length, List.nil_append]

/-- A Post system with deletion two and positive appendant lengths. The nonempty
initial word also witnesses that the finite alphabet is nonempty. The ordinary step
is `TagSystem.step` on `system`.

Source: Marcel Celaya and Frank Ruskey, [*An Undecidable Nested Recurrence
Relation*](https://arxiv.org/html/1203.0586v1), CiE 2012, §§2–3 (not read; unverified). -/
structure PostTwoTagSystem (Γ : Type) [Finite Γ] where
  /-- Ordinary tag system. -/
  system : TagSystem Γ
  /-- Delete the first two letters of the old word. -/
  deletion_eq : system.deletion = 2
  /-- Each production has a first letter. -/
  output_pos : ∀ a, 0 < (system.appendant a).length
  /-- Starting word. -/
  initial : List Γ
  /-- The starting word contains at least one letter. -/
  initial_ne_nil : initial ≠ []

namespace PostTwoTagSystem

variable (P : PostTwoTagSystem Γ)

/-- A successful Post step leaves a nonempty word, even if it deletes all old letters.
This follows from `TagSystem.step_eq_some_iff` and positivity of the appended length. -/
theorem step_ne_nil {w w' : List Γ} (h : P.system.step w = some w') : w' ≠ [] := by
  obtain ⟨a, _, _, _, _, rfl⟩ := P.system.step_eq_some_iff.mp h
  simp [List.length_pos_iff.mp (P.output_pos a)]

/-- A token is either an initial letter or a production letter indexed by its source
and its zero-based position. The two summands are disjoint, and both are finite.

Source: Marcel Celaya and Frank Ruskey, [*An Undecidable Nested Recurrence
Relation*](https://arxiv.org/html/1203.0586v1), CiE 2012, §4, Theorem 4.1 and the preceding
paragraph (not read; unverified). The first-emission rule is a variant. -/
abbrev Token := Γ ⊕ (Σ a, Fin (P.system.appendant a).length)

/-- Project initial tokens to their own letter and production tokens to the letter at
their indexed position. Word projection is `List.map` of this function.

Source: Marcel Celaya and Frank Ruskey, [*An Undecidable Nested Recurrence
Relation*](https://arxiv.org/html/1203.0586v1), CiE 2012, §4, Theorem 4.1 and the preceding
paragraph (not read; unverified). The first-emission rule is a variant. -/
def letter : P.Token → Γ
  | .inl a => a
  | .inr ⟨a, i⟩ => (P.system.appendant a).get i

/-- The first token of the nonempty production selected by `a`. -/
def first (a : Γ) : P.Token := .inr ⟨a, ⟨0, P.output_pos a⟩⟩

/-- At an unfinished tail advance within its production, independently of the head.
At an initial or final tail start the production of the projected head.

Source: Marcel Celaya and Frank Ruskey, [*An Undecidable Nested Recurrence
Relation*](https://arxiv.org/html/1203.0586v1), CiE 2012, §4, Theorem 4.1 and the preceding
paragraph (not read; unverified). The first-emission rule is a variant. -/
def produce (x : P.Token) : P.Token → P.Token
  | .inl _ => P.first (P.letter x)
  | .inr ⟨a, i⟩ =>
    if h : i.val + 1 < (P.system.appendant a).length then
      .inr ⟨a, ⟨i.val + 1, h⟩⟩
    else P.first (P.letter x)

/-- Delete two letters on the first emission of a production. Initial tokens and
later emissions have deletion number zero. -/
def deletion : P.Token → ℕ
  | .inl _ => 0
  | .inr ⟨_, i⟩ => if i.val = 0 then 2 else 0

/-- Start with the initial word tagged letter by letter. The production and deletion
maps use only case distinctions, list operations and bounded indices. The finiteness
of the token alphabet is used only as a proof.

Source: Marcel Celaya and Frank Ruskey, [*An Undecidable Nested Recurrence
Relation*](https://arxiv.org/html/1203.0586v1), CiE 2012, §4, Theorem 4.1 and the preceding
paragraph (not read; unverified). The first-emission rule is a variant. -/
def toReverseTagSystem : ReverseTagSystem P.Token where
  produce := P.produce
  deletion := P.deletion
  initial := P.initial.map Sum.inl
  initial_ne_nil := by simp [P.initial_ne_nil]

/-- Every deletion number of the constructed system is zero or two. -/
theorem deletion_eq_zero_or_two (x : P.Token) :
    P.toReverseTagSystem.deletion x = 0 ∨ P.toReverseTagSystem.deletion x = 2 := by
  rcases x with a | ⟨a, i⟩
  · exact Or.inl rfl
  · simp only [toReverseTagSystem, deletion]
    split <;> simp

/-- A token is initial or is the last token of its production. -/
def IsEnd : P.Token → Prop
  | .inl _ => True
  | .inr ⟨a, i⟩ => i.val + 1 = (P.system.appendant a).length

/-- A nonempty word whose last token permits a new production to start. -/
def IsBoundary (v : List P.Token) : Prop := ∃ h : v ≠ [], P.IsEnd (v.getLast h)

/-- A representative of `w` is at a boundary and projects letter by letter to `w`. -/
def Represents (w : List Γ) (v : List P.Token) : Prop :=
  P.IsBoundary v ∧ v.map P.letter = w

/-- The ordered list of all tokens emitted for the letter `a`. -/
def production (a : Γ) : List P.Token :=
  List.ofFn fun i : Fin (P.system.appendant a).length => .inr ⟨a, i⟩

private theorem produce_of_end (x t : P.Token) (h : P.IsEnd t) :
    P.produce x t = P.first (P.letter x) := by
  rcases t with a | ⟨a, i⟩
  · rfl
  · change i.val + 1 = _ at h
    simp [produce, h]

/-- A singleton at a boundary halts before emitting anything. -/
theorem step_singleton (x : P.Token) (h : P.IsBoundary [x]) :
    P.toReverseTagSystem.step [x] = none := by
  obtain ⟨_, e⟩ := h
  simp [ReverseTagSystem.step, toReverseTagSystem, deletion, P.produce_of_end x x e, first]

private theorem step_start (x y : P.Token) (v : List P.Token) (h : P.IsBoundary (x :: y :: v)) :
    P.toReverseTagSystem.step (x :: y :: v) = some (v ++ [P.first (P.letter x)]) := by
  obtain ⟨_, e⟩ := h
  simp only [ReverseTagSystem.step, toReverseTagSystem, deletion, P.produce_of_end x _ e]
  simp [first]

/-- An unfinished production advances without deletion, even with no preceding tokens. -/
theorem step_continue (v : List P.Token) (a : Γ) (i : Fin (P.system.appendant a).length)
    (h : i.val + 1 < (P.system.appendant a).length) :
    let t : P.Token := .inr ⟨a, i⟩
    P.toReverseTagSystem.step (v ++ [t]) = some ((v ++ [t]) ++ [.inr ⟨a, ⟨i.val + 1, h⟩⟩]) := by
  cases v <;> simp [ReverseTagSystem.step, toReverseTagSystem, deletion, produce, h]

private theorem take_production (a : Γ) {i : ℕ} (hi : i < (P.system.appendant a).length) :
    (P.production a).take (i + 1) =
      (P.production a).take i ++ [.inr ⟨a, ⟨i, hi⟩⟩] := by
  rw [List.take_succ_eq_append_getElem (show i < (P.production a).length by
    simpa [production] using hi)]
  simp [production]

/-- Starting at a boundary with at least two tokens, after `i + 1` emissions within
the selected production the old suffix is followed by exactly that prefix of tokens.
The new word is at a boundary exactly when the production is complete. Derived here
for first-emission deletion.

Source: Marcel Celaya and Frank Ruskey, [*An Undecidable Nested Recurrence
Relation*](https://arxiv.org/html/1203.0586v1), CiE 2012, §4, Theorem 4.1 and the preceding
paragraph (not read; unverified). The first-emission rule is a variant. -/
theorem runSteps_prefix (x y : P.Token) (v : List P.Token) (h : P.IsBoundary (x :: y :: v))
    (i : ℕ) (hi : i < (P.system.appendant (P.letter x)).length) :
    let u := v ++ (P.production (P.letter x)).take (i + 1)
    runSteps P.toReverseTagSystem.step (i + 1) (x :: y :: v) = some u ∧
      (P.IsBoundary u ↔ i + 1 = (P.system.appendant (P.letter x)).length) := by
  dsimp only
  constructor
  · induction i with
    | zero =>
      rw [P.take_production _ hi, List.take_zero, List.nil_append]
      exact P.step_start x y v h
    | succ i ih =>
      have prev := Nat.lt_of_succ_lt hi
      rw [runSteps_add, ih prev, Option.bind_some, P.take_production _ hi,
        P.take_production _ prev]
      simpa only [List.append_assoc, runSteps, Function.iterate_one, Option.bind_some] using
        P.step_continue (v ++ (P.production (P.letter x)).take i) _ ⟨i, prev⟩ hi
  · rw [P.take_production _ hi, ← List.append_assoc]
    simp [IsBoundary, IsEnd]

/-- The initial tokens form a boundary and project to the original initial word. -/
theorem represents_initial : P.Represents P.initial P.toReverseTagSystem.initial := by
  refine ⟨⟨P.toReverseTagSystem.initial_ne_nil, ?_⟩, ?_⟩
  · simp [toReverseTagSystem, List.getLast_map, IsEnd]
  · simp [toReverseTagSystem, List.map_map, Function.comp_def, letter]

/-- For every representative, one successful Post step is simulated by exactly the
length of the appendant selected by the old head. The resulting word represents the
Post successor. Derived here for deletion on the first emission.

Source: Marcel Celaya and Frank Ruskey, [*An Undecidable Nested Recurrence
Relation*](https://arxiv.org/html/1203.0586v1), CiE 2012, §4, Theorem 4.1 and the preceding
paragraph (not read; unverified). The first-emission rule is a variant. -/
theorem simulation {w w' : List Γ} {v : List P.Token} (hv : P.Represents w v)
    (h : P.system.step w = some w') :
    ∃ v', runSteps P.toReverseTagSystem.step (P.system.selectedLength w) v = some v' ∧
      P.Represents w' v' := by
  obtain ⟨hb, rfl⟩ := hv
  rcases v with _ | ⟨x, _ | ⟨y, v⟩⟩
  · cases h
  · simp [TagSystem.step, P.deletion_eq] at h
  rw [List.map_cons, List.map_cons, P.system.step_of_deletion_eq_two P.deletion_eq,
    Option.some.injEq] at h
  subst w'
  let a := P.letter x
  let n := (P.system.appendant a).length
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (P.output_pos a)
  have e := P.runSteps_prefix x y v hb (n - 1) (Nat.sub_lt (P.output_pos a) Nat.one_pos)
  dsimp only at e
  rw [hn, List.take_of_length_le (show (P.production a).length ≤ n by simp [production, n])] at e
  refine ⟨_, e.1, e.2.mpr rfl, ?_⟩
  rw [List.map_append, production, List.map_ofFn]
  exact congrArg (v.map P.letter ++ ·) (List.ofFn_get (P.system.appendant a))

/-- The boundary representation is a simulation in the sense of `StateTransition.Respects`.
Positive production lengths ensure a nonempty reverse run for each successful step, and
the singleton boundary case preserves failure. -/
theorem respects :
    Respects P.system.step P.toReverseTagSystem.step P.Represents := by
  intro w v hv
  cases h : P.system.step w with
  | none =>
    obtain ⟨hb, rfl⟩ := hv
    have hl := (P.system.step_eq_none_iff _).mp h
    rw [P.deletion_eq, List.length_map] at hl
    rcases v with _ | ⟨x, _ | ⟨y, v⟩⟩
    · simp [IsBoundary] at hb
    · exact P.step_singleton x hb
    · simp at hl
  | some w' =>
    obtain ⟨v', e, hv'⟩ := P.simulation hv h
    refine ⟨v', hv', ?_⟩
    have hp : 0 < P.system.selectedLength w := by
      cases w with
      | nil => cases h
      | cons a _ => exact P.output_pos a
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [hm, runSteps_eq_some_iff] at e
    obtain ⟨u, hu, hu'⟩ := e.succ'
    exact Relation.TransGen.head'_iff.mpr ⟨u, hu, hu'.reflTransGen⟩

/-- The reverse system starting with initial tokens halts if and only if the Post
system halts from its given word. This first-emission variant follows here from
`StateTransition.tr_eval_dom` applied to `respects` and `represents_initial`.

Source: Marcel Celaya and Frank Ruskey, [*An Undecidable Nested Recurrence
Relation*](https://arxiv.org/html/1203.0586v1), CiE 2012, §4, Theorem 4.1 and the preceding
paragraph (not read; unverified). The first-emission rule is a variant. -/
theorem halts_iff :
    (eval P.toReverseTagSystem.step P.toReverseTagSystem.initial).Dom ↔
      (eval P.system.step P.initial).Dom :=
  tr_eval_dom P.respects P.represents_initial

end PostTwoTagSystem

end Cslib
