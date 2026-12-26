/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.WS1S.Basic
public import Mathlib.Computability.RE
import CSLibExt.Computability.Automata.DA.EncodedDFA
import CSLibExt.Computability.Decidability.PrimrecList
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FunProp

/-!
# Decidability of WS1S

`Cslib.Logic.WS1SWanted.ws1s_decidable` decides validity of WS1S formulas given by their
Gödel codes. First-order tracks encode numbers by the length of their initial run of ones.
Second-order tracks mark the members of a finite set. Quantification by projection allows
the bound track to continue after the free tracks have ended.

-/

@[expose] public section

namespace Cslib.Logic.WS1SWanted

open Cslib.Logic.WS1S Cslib.Automata Cslib.Decidability Encodable

private theorem mem_bools (b : Bool) : b ∈ [false, true] := by cases b <;> simp

private def bitWords : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bitWords n).flatMap fun w => [false :: w, true :: w]

private theorem mem_bitWords {n : Nat} {w : List Bool} :
    w ∈ bitWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [bitWords]
  | succ n ih =>
    cases w with
    | nil => simp [bitWords]
    | cons b w =>
      cases b <;> simp [bitWords, List.mem_flatMap, ih]

private abbrev Letter := List Bool × List Bool

private def letters (m : Nat) : List Letter :=
  (bitWords m).flatMap fun u => (bitWords m).map fun v => (u, v)

private theorem mem_letters {m : Nat} {a : Letter} :
    a ∈ letters m ↔ a.1.length = m ∧ a.2.length = m := by
  rcases a with ⟨u, v⟩
  simp [letters, List.mem_flatMap, mem_bitWords, and_left_comm]

private def blank (m : Nat) : Letter := (List.replicate m false, List.replicate m false)

private theorem blank_mem (m : Nat) : blank m ∈ letters m := by
  simp [blank, mem_letters]

private def column (set : Bool) (a : Letter) : List Bool :=
  bif set then a.2 else a.1

private def bit (set : Bool) (i : Nat) (a : Letter) : Bool := (column set a).getD i false

private def wordBit (set : Bool) (i : Nat) : List Letter → Nat → Bool
  | [], _ => false
  | a :: _, 0 => bit set i a
  | _ :: w, j + 1 => wordBit set i w j

private def lead (i : Nat) : List Letter → Nat
  | [] => 0
  | a :: w => if bit false i a then lead i w + 1 else 0

private theorem lead_eq {i : Nat} {w : List Letter} {n : Nat} :
    lead i w = n ↔ wordBit false i w n = false ∧
      ∀ j < n, wordBit false i w j = true := by
  induction w generalizing n with
  | nil =>
    cases n with
    | zero => simp [lead, wordBit]
    | succ n =>
      constructor
      · intro h
        exact Nat.noConfusion h
      · rintro ⟨_, h⟩
        exact Bool.noConfusion (h 0 (Nat.succ_pos n))
  | cons a w ih =>
    cases n with
    | zero => cases h : bit false i a <;> simp [lead, wordBit, h]
    | succ n =>
      rw [show (∀ j < n + 1, wordBit false i (a :: w) j = true) ↔
          bit false i a = true ∧ ∀ j < n, wordBit false i w j = true by
        constructor
        · intro h
          exact ⟨h 0 (by omega), fun j hj => h (j + 1) (by omega)⟩
        · rintro ⟨h, ht⟩ (j | j) hj
          · exact h
          · exact ht j (by omega)]
      cases h : bit false i a <;> simp [lead, wordBit, h, ih]

private theorem wordBit_of_length_le (set : Bool) (i : Nat) (w : List Letter) {j : Nat}
    (h : w.length ≤ j) : wordBit set i w j = false := by
  induction w generalizing j with
  | nil => rfl
  | cons a w ih =>
    cases j with
    | zero => simp at h
    | succ j => exact ih (by simpa using h)

private def setValue (w : List Letter) (i : Nat) : Finset Nat :=
  (Finset.range w.length).filter fun j => wordBit true i w j

private theorem mem_setValue {w : List Letter} {i j : Nat} :
    j ∈ setValue w i ↔ wordBit true i w j = true := by
  simp only [setValue, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro h
  by_contra! hle
  simp [wordBit_of_length_le true i w hle] at h

private def insertBit (m : Nat) (set b : Bool) (a : Letter) : Letter :=
  bif set then (a.1, (b :: a.2).take m) else ((b :: a.1).take m, a.2)

private theorem insertBit_mem {m : Nat} {a : Letter} (h : a ∈ letters m) (set b : Bool) :
    insertBit m set b a ∈ letters m := by
  cases set <;> simp_all [insertBit, mem_letters]

private theorem bit_insert_same {m : Nat} {i : Nat} (hi : i < m) (set b : Bool) (a : Letter) :
    bit set i (insertBit m set b a) =
      (match i with | 0 => b | j + 1 => bit set j a) := by
  cases set <;> cases i <;> simp [insertBit, bit, column, List.getD, hi]

private theorem bit_insert_other (m : Nat) (set b : Bool) (a : Letter) (i : Nat) :
    bit (!set) i (insertBit m set b a) = bit (!set) i a := by
  cases set <;> rfl

private theorem bit_blank (m : Nat) (set : Bool) (i : Nat) : bit set i (blank m) = false := by
  by_cases h : i < m <;> cases set <;> simp [bit, blank, column, List.getD, h]

private def liftWord (m : Nat) (set : Bool) : List Letter → List Bool → List Letter
  | [], bs => bs.map fun b => insertBit m set b (blank m)
  | a :: w, bs => insertBit m set (bs.headD false) a :: liftWord m set w bs.tail

private theorem liftWord_mem (m : Nat) (set : Bool) (w : List Letter) (bs : List Bool)
    (h : ∀ a ∈ w, a ∈ letters m) : ∀ a ∈ liftWord m set w bs, a ∈ letters m := by
  induction w generalizing bs with
  | nil =>
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
    exact insertBit_mem (blank_mem m) _ _
  | cons a w ih =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact insertBit_mem (h _ List.mem_cons_self) _ _
    · exact ih _ (fun a ha => h a (List.mem_cons_of_mem _ ha)) _ hc

private theorem wordBit_lift_other (m : Nat) (set : Bool) (i : Nat)
    (w : List Letter) (bs : List Bool) (j : Nat) :
    wordBit (!set) i (liftWord m set w bs) j = wordBit (!set) i w j := by
  induction w generalizing bs j with
  | nil =>
    induction bs generalizing j with
    | nil => rfl
    | cons b bs ih => cases j <;> simp_all [liftWord, wordBit, bit_insert_other, bit_blank]
  | cons a w ih =>
    cases j <;> simp [liftWord, wordBit, bit_insert_other, ih]

private theorem wordBit_lift_same {m i : Nat} (hi : i < m) (set : Bool)
    (w : List Letter) (bs : List Bool) (j : Nat) :
    wordBit set i (liftWord m set w bs) j =
      (match i with | 0 => bs.getD j false | k + 1 => wordBit set k w j) := by
  induction w generalizing bs j with
  | nil =>
    induction bs generalizing j with
    | nil => cases i <;> rfl
    | cons b bs ih =>
      cases j with
      | zero => simp [liftWord, wordBit, bit_insert_same hi, bit_blank, List.getD]
      | succ j => exact ih j
  | cons a w ih =>
    cases bs <;> cases j <;>
      simp [liftWord, wordBit, bit_insert_same hi, ih, List.getD]

/-! ### Finite automata as transition tables -/

private def table {α σ : Type} [Encodable σ]
    (A : List α) (S : List σ) (start : σ) (step : σ → α → σ) (accept : σ → Bool) :
    EncodedDFA α :=
  ⟨encode start, (S.filter accept).map encode,
    S.flatMap fun s => A.map fun a => ((encode s, a), encode (step s a))⟩

private theorem table_step {α σ : Type} [DecidableEq α] [Encodable σ]
    {A : List α} {S : List σ} {o : σ} {δ : σ → α → σ} {F : σ → Bool}
    {s : σ} {a : α} (hs : s ∈ S) (ha : a ∈ A) :
    (table A S o δ F).step (encode s) a = encode (δ s a) := by
  apply EncodedDFA.step_eq_of_forall
  · exact ⟨_, List.mem_flatMap.2 ⟨s, hs, List.mem_map_of_mem ha⟩, rfl⟩
  · intro e he hkey
    obtain ⟨t, _, ht⟩ := List.mem_flatMap.1 he
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 ht
    simp only [Prod.mk.injEq] at hkey
    rw [encode_injective hkey.1, hkey.2]

private theorem table_accept {α σ : Type} [Encodable σ]
    {A : List α} {S : List σ} {o : σ} {δ : σ → α → σ} {F : σ → Bool}
    {s : σ} (hs : s ∈ S) :
    encode s ∈ (table A S o δ F).accept ↔ F s = true := by
  simp [table, List.mem_map, encode_injective.eq_iff, hs]

private theorem foldl_mem {α σ : Type} {A : List α} {S : List σ} {δ : σ → α → σ}
    (hδ : ∀ s ∈ S, ∀ a ∈ A, δ s a ∈ S)
    {s : σ} (hs : s ∈ S) {w : List α} (hw : ∀ a ∈ w, a ∈ A) :
    w.foldl δ s ∈ S := by
  induction w generalizing s with
  | nil => exact hs
  | cons a w ih =>
    exact ih (hδ s hs a (hw a List.mem_cons_self))
      (fun a ha => hw a (List.mem_cons_of_mem _ ha))

private theorem table_evalFrom {α σ : Type} [DecidableEq α] [Encodable σ]
    {A : List α} {S : List σ} {o : σ} {δ : σ → α → σ} {F : σ → Bool}
    (hδ : ∀ s ∈ S, ∀ a ∈ A, δ s a ∈ S)
    {s : σ} (hs : s ∈ S) {w : List α} (hw : ∀ a ∈ w, a ∈ A) :
    (table A S o δ F).toDFA.evalFrom (encode s) w = encode (w.foldl δ s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    have ha : a ∈ A := hw a List.mem_cons_self
    rw [DFA.evalFrom_cons, show (table A S o δ F).toDFA.step (encode s) a =
      encode (δ s a) from table_step hs ha, List.foldl_cons]
    exact ih (hδ s hs a ha) (fun a ha => hw a (List.mem_cons_of_mem _ ha))

private theorem table_language {α σ : Type} [DecidableEq α] [Encodable σ]
    {A : List α} {S : List σ} {o : σ} {δ : σ → α → σ} {F : σ → Bool}
    (hδ : ∀ s ∈ S, ∀ a ∈ A, δ s a ∈ S) (ho : o ∈ S)
    {w : List α} (hw : ∀ a ∈ w, a ∈ A) :
    w ∈ (table A S o δ F).language ↔ F (w.foldl δ o) = true := by
  change (table A S o δ F).toDFA.evalFrom (encode o) w ∈ (table A S o δ F).accept ↔ _
  rw [table_evalFrom hδ ho hw, table_accept (foldl_mem hδ ho hw)]

private def reachRound {α : Type} [DecidableEq α]
    (A : List α) (D : EncodedDFA α) (q : Nat) (R : List Nat) : List Nat :=
  D.states.filter fun t => t == q || R.any fun s => s == t || A.any fun a => D.step s a == t

private theorem mem_reachRound {α : Type} [DecidableEq α] (A : List α) (D : EncodedDFA α)
    (q : Nat) (R : List Nat) (t : Nat) :
    t ∈ reachRound A D q R ↔
      t ∈ D.states ∧ (t = q ∨ ∃ s ∈ R, s = t ∨ ∃ a ∈ A, D.step s a = t) := by
  simp [reachRound, List.any_eq_true, Bool.or_eq_true]

private def checkAll {α : Type} [DecidableEq α]
    (A : List α) (D : EncodedDFA α) (q : Nat) : Bool :=
  ((reachRound A D q)^[D.states.length] []).all (memB D.accept)

private theorem checkAll_iff {α : Type} [DecidableEq α]
    {A : List α} {D : EncodedDFA α} {q : Nat} (hq : q ∈ D.states) :
    checkAll A D q = true ↔
      ∀ w : List α, (∀ a ∈ w, a ∈ A) → D.toDFA.evalFrom q w ∈ D.accept := by
  let R := (reachRound A D q)^[D.states.length] []
  have hclose : reachRound A D q R ⊆ R :=
    iterate_closed (fun G G' h t ht => by
      rcases (mem_reachRound _ _ _ _ _).1 ht with ⟨hst, hq | ⟨s, hs, hh⟩⟩
      · exact (mem_reachRound _ _ _ _ _).2 ⟨hst, Or.inl hq⟩
      · exact (mem_reachRound _ _ _ _ _).2 ⟨hst, Or.inr ⟨s, h hs, hh⟩⟩)
      D.states (fun _ _ ht => ((mem_reachRound _ _ _ _ _).1 ht).1)
  have hsound (n t : Nat) (ht : t ∈ (reachRound A D q)^[n] []) :
      ∃ w : List α, (∀ a ∈ w, a ∈ A) ∧ D.toDFA.evalFrom q w = t := by
    induction n generalizing t with
    | zero => exact False.elim (List.not_mem_nil ht)
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at ht
      rcases (mem_reachRound _ _ _ _ _).1 ht with ⟨_, rfl | ⟨s, hs, rfl | ⟨a, ha, rfl⟩⟩⟩
      · exact ⟨[], by simp, rfl⟩
      · exact ih _ hs
      · obtain ⟨w, hw, rfl⟩ := ih _ hs
        refine ⟨w ++ [a], ?_, DFA.evalFrom_append_singleton _ _ _ _⟩
        intro b hb
        rcases List.mem_append.1 hb with hb | hb
        · exact hw b hb
        · exact (List.mem_singleton.1 hb).symm ▸ ha
  have hcomplete (w : List α) (hw : ∀ a ∈ w, a ∈ A) : D.toDFA.evalFrom q w ∈ R := by
    induction w using List.reverseRecOn with
    | nil =>
      exact hclose ((mem_reachRound _ _ _ _ _).2 ⟨hq, Or.inl rfl⟩)
    | append_singleton w a ih =>
      have hwa := ih (fun b hb => hw b (List.mem_append_left _ hb))
      rw [DFA.evalFrom_append_singleton]
      exact hclose ((mem_reachRound _ _ _ _ _).2
        ⟨D.step_mem_states (D.evalFrom_mem_states hq w) a,
          Or.inr ⟨_, hwa, Or.inr ⟨a, hw a (by simp), rfl⟩⟩⟩)
  simp only [checkAll, List.all_eq_true, memB_iff]
  refine ⟨fun h w hw => h _ (hcomplete w hw), fun h t ht => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hsound _ _ ht
  exact h w hw

/-! ### Atomic formulas -/

-- Every term is an offset from either zero or a first-order track.
private abbrev TermSpec := Option Nat × Nat

private def termSpec : WS1STerm → TermSpec
  | .var i => (some i, 0)
  | .zero => (none, 0)
  | .succ t => ((termSpec t).1, (termSpec t).2 + 1)

private def termVal (v : Nat → Nat) (t : TermSpec) : Nat :=
  (t.1.map v).getD 0 + t.2

private theorem termVal_spec (v : Nat → Nat) (t : WS1STerm) :
    termVal v (termSpec t) = t.eval v := by
  induction t with
  | var i => rfl
  | zero => rfl
  | succ t ih =>
    change (Option.map v (termSpec t).1).getD 0 + ((termSpec t).2 + 1) = t.eval v + 1
    rw [← Nat.add_assoc]
    exact congrArg (· + 1) ih

-- The flag says whether the input track is still in its initial run of ones.
private abbrev Counter := Bool × Nat

private def initial (t : TermSpec) : Counter := (t.1.isSome, t.2)

private def track (t : TermSpec) : Nat := t.1.getD 0

private def counters (t : TermSpec) : List Counter :=
  (List.range (t.2 + 1)).flatMap fun k => [(false, k), (true, k)]

private theorem mem_counters {s : Counter} {t : TermSpec} : s ∈ counters t ↔ s.2 ≤ t.2 := by
  rcases s with ⟨b, k⟩
  cases b <;> simp [counters, List.mem_flatMap, Nat.lt_succ_iff]

private def waits (t : TermSpec) (s : Counter) (a : Letter) : Bool :=
  s.1 && bit false (track t) a

private def positive (t : TermSpec) (s : Counter) (a : Letter) : Bool :=
  waits t s a || decide (0 < s.2)

private def advance (t : TermSpec) (s : Counter) (a : Letter) : Counter :=
  (waits t s a, bif waits t s a then s.2 else s.2 - 1)

private def counterVal (t : TermSpec) (s : Counter) (w : List Letter) : Nat :=
  (bif s.1 then lead (track t) w else 0) + s.2

private theorem counterVal_initial (t : TermSpec) (w : List Letter) :
    counterVal t (initial t) w = termVal (fun i => lead i w) t := by
  rcases t with ⟨i, k⟩
  cases i <;> rfl

private theorem counterVal_cons (t : TermSpec) (s : Counter) (a : Letter) (w : List Letter) :
    counterVal t s (a :: w) =
      (bif positive t s a then counterVal t (advance t s a) w + 1 else 0) := by
  rcases s with ⟨b, k⟩
  cases b <;> cases h : bit false (track t) a <;> cases k <;>
    simp [counterVal, positive, advance, waits, lead, h, Nat.add_right_comm]

-- The flags select membership and strict order, respectively.
private abbrev Atom := Bool × Bool × TermSpec × TermSpec

private abbrev AtomState := Option Bool × Counter × Counter

private def compareValues (lt : Bool) (x y : Nat) : Bool :=
  bif lt then decide (x < y) else x == y

private def atomDone (p : Atom) (s : AtomState) : Bool :=
  s.1.getD (bif p.1 then false else compareValues p.2.1 s.2.1.2 s.2.2.2)

private def atomStep (p : Atom) (s : AtomState) (a : Letter) : AtomState :=
  let x := positive p.2.2.1 s.2.1 a
  let y := positive p.2.2.2 s.2.2 a
  if s.1.isSome then s
  else if x && (p.1 || y) then (none, advance p.2.2.1 s.2.1 a, advance p.2.2.2 s.2.2 a)
  else (some (bif p.1 then bit true (track p.2.2.2) a
              else compareValues p.2.1 x.toNat y.toNat), s.2)

private def atomStates (p : Atom) : List AtomState :=
  [none, some false, some true].flatMap fun r =>
    (counters p.2.2.1).flatMap fun x => (counters p.2.2.2).map fun y => (r, x, y)

private theorem mem_atomStates {p : Atom} {s : AtomState} :
    s ∈ atomStates p ↔ s.2.1.2 ≤ p.2.2.1.2 ∧ s.2.2.2 ≤ p.2.2.2.2 := by
  rcases s with ⟨(_ | b), x, y⟩
  · simp [atomStates, List.mem_flatMap, List.mem_map, mem_counters]
  · cases b <;> simp [atomStates, List.mem_flatMap, List.mem_map, mem_counters]

private theorem atomStep_mem {p : Atom} {s : AtomState} (hs : s ∈ atomStates p) (a : Letter) :
    atomStep p s a ∈ atomStates p := by
  rw [mem_atomStates] at hs ⊢
  simp only [atomStep]
  split
  · exact hs
  · split
    · have h (t : TermSpec) (s : Counter) : (advance t s a).2 ≤ s.2 := by
        cases h : waits t s a <;> simp [advance, h]
      exact ⟨(h _ _).trans hs.1, (h _ _).trans hs.2⟩
    · exact hs

private def atomValue (p : Atom) (s : AtomState) (w : List Letter) : Bool :=
  s.1.getD (bif p.1 then wordBit true (track p.2.2.2) w (counterVal p.2.2.1 s.2.1 w)
    else compareValues p.2.1 (counterVal p.2.2.1 s.2.1 w) (counterVal p.2.2.2 s.2.2 w))

private theorem atomValue_cons (p : Atom) (s : AtomState) (a : Letter) (w : List Letter) :
    atomValue p s (a :: w) = atomValue p (atomStep p s a) w := by
  rcases p with ⟨mem, lt, t, u⟩
  rcases s with ⟨(_ | r), x, y⟩
  · cases hm : positive t x a <;> cases hn : positive u y a <;> cases mem <;> cases lt <;>
      simp [atomValue, atomStep, counterVal_cons, hm, hn, compareValues, wordBit]
  · rfl

private theorem atomValue_fold (p : Atom) (s : AtomState) (w : List Letter) :
    atomDone p (w.foldl (atomStep p) s) = atomValue p s w := by
  induction w generalizing s with
  | nil =>
    rcases s with ⟨r, x, y⟩
    rcases x with ⟨b, k⟩
    rcases y with ⟨c, l⟩
    cases b <;> cases c <;> simp [atomDone, atomValue, counterVal, wordBit, lead]
  | cons a w ih => rw [List.foldl_cons, ih, atomValue_cons]

private def atomDFA (A : List Letter) (p : Atom) : EncodedDFA Letter :=
  table A (atomStates p) (none, initial p.2.2.1, initial p.2.2.2) (atomStep p) (atomDone p)

private theorem atomDFA_language {A : List Letter} {p : Atom} {w : List Letter}
    (hw : ∀ a ∈ w, a ∈ A) :
    w ∈ (atomDFA A p).language ↔
      (bif p.1 then wordBit true (track p.2.2.2) w (termVal (fun i => lead i w) p.2.2.1)
       else compareValues p.2.1 (termVal (fun i => lead i w) p.2.2.1)
         (termVal (fun i => lead i w) p.2.2.2)) = true := by
  rw [atomDFA, table_language (fun _ hs a _ => atomStep_mem hs a)
    (by simp [mem_atomStates, initial]) hw, atomValue_fold]
  simp [atomValue, counterVal_initial]

/-! ### Boolean connectives and quantifiers -/

private def implication (A : List Letter) (D E : EncodedDFA Letter) : EncodedDFA Letter :=
  table A (D.states.flatMap fun s => E.states.map fun t => (s, t)) (D.start, E.start)
    (fun s a => (D.step s.1 a, E.step s.2 a))
    (fun s => !memB D.accept s.1 || memB E.accept s.2)

private theorem implication_language {A : List Letter} {D E : EncodedDFA Letter} {w : List Letter}
    (hw : ∀ a ∈ w, a ∈ A) :
    w ∈ (implication A D E).language ↔ (w ∈ D.language → w ∈ E.language) := by
  classical
  have h (s : Nat × Nat) :
      s ∈ (D.states.flatMap fun q => E.states.map fun t => (q, t)) ↔
        s.1 ∈ D.states ∧ s.2 ∈ E.states := by
    rcases s with ⟨s, t⟩
    simp [List.mem_flatMap, List.mem_map]
  have hrun (s : Nat × Nat) :
      w.foldl (fun s a => (D.step s.1 a, E.step s.2 a)) s =
        (D.toDFA.evalFrom s.1 w, E.toDFA.evalFrom s.2 w) := by
    clear hw
    induction w generalizing s with
    | nil => rfl
    | cons a w ih => exact ih (D.step s.1 a, E.step s.2 a)
  rw [implication, table_language
    (fun s hs a _ => h _ |>.2 ⟨D.step_mem_states (h s |>.1 hs).1 a,
      E.step_mem_states (h s |>.1 hs).2 a⟩)
    ((h _).2 ⟨List.mem_cons_self, List.mem_cons_self⟩) hw, hrun]
  simp [Bool.or_eq_true, ← Bool.not_eq_true, memB_iff,
    EncodedDFA.mem_language_iff, DFA.eval, EncodedDFA.toDFA, imp_iff_not_or]

private def tailTest (m : Nat) (set : Bool) (D : EncodedDFA Letter) (q : Nat) : Bool :=
  let A := [false, true]
  let E := table A D.states q (fun s b => D.step s (insertBit m set b (blank m))) (memB D.accept)
  checkAll A E E.start

private theorem tailTest_iff {m : Nat} {set : Bool} {D : EncodedDFA Letter} {q : Nat}
    (hq : q ∈ D.states) :
    tailTest m set D q = true ↔
      ∀ bs, D.toDFA.evalFrom q (liftWord m set [] bs) ∈ D.accept := by
  have h (q : Nat) (bs : List Bool) :
      bs.foldl (fun s b => D.step s (insertBit m set b (blank m))) q =
        D.toDFA.evalFrom q (liftWord m set [] bs) := by
    induction bs generalizing q with
    | nil => rfl
    | cons b bs ih => exact ih _
  let E := table [false, true] D.states q
    (fun s b => D.step s (insertBit m set b (blank m))) (memB D.accept)
  have test (bs : List Bool) :
      bs ∈ E.language ↔ D.toDFA.evalFrom q (liftWord m set [] bs) ∈ D.accept := by
    exact (table_language (fun _ hs b _ =>
      D.step_mem_states hs (insertBit m set b (blank m))) hq
      (fun b _ => mem_bools b)).trans ((memB_iff).trans (h q bs ▸ Iff.rfl))
  change checkAll [false, true] E E.start = true ↔ _
  rw [checkAll_iff List.mem_cons_self]
  exact ⟨fun hf bs => (test bs).1 (hf bs (fun b _ => mem_bools b)),
    fun hf bs _ => (test bs).2 (hf bs)⟩

private def projectStep (m : Nat) (set : Bool) (D : EncodedDFA Letter)
    (Q : List Nat) (a : Letter) : List Nat :=
  D.states.filter fun t => Q.any fun s =>
    D.step s (insertBit m set false a) == t || D.step s (insertBit m set true a) == t

private theorem mem_projectStep {m : Nat} {set : Bool} {D : EncodedDFA Letter}
    {Q : List Nat} {a : Letter} {t : Nat} (hQ : Q ⊆ D.states) :
    t ∈ projectStep m set D Q a ↔ ∃ s ∈ Q, ∃ b : Bool, D.step s (insertBit m set b a) = t := by
  simp only [projectStep, List.mem_filter, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨_, s, hs, hh⟩
    exact hh.elim (fun h => ⟨s, hs, false, h⟩) (fun h => ⟨s, hs, true, h⟩)
  · rintro ⟨s, hs, b, rfl⟩
    exact ⟨D.step_mem_states (hQ hs) _, s, hs, by cases b <;> simp⟩

private def universal (m : Nat) (set : Bool) (D : EncodedDFA Letter) : EncodedDFA Letter :=
  table (letters m) D.states.sublists [D.start] (projectStep m set D)
    (fun Q => Q.all (tailTest m set D))

private theorem projectStep_sublist (m : Nat) (set : Bool) (D : EncodedDFA Letter)
    (Q : List Nat) (a : Letter) : List.Sublist (projectStep m set D Q a) D.states :=
  List.filter_sublist

private theorem projectFold {m : Nat} {set : Bool} {D : EncodedDFA Letter}
    (w : List Letter) (Q : List Nat) (hQ : Q ⊆ D.states) :
    (w.foldl (projectStep m set D) Q).all (tailTest m set D) = true ↔
      ∀ q ∈ Q, ∀ bs, D.toDFA.evalFrom q (liftWord m set w bs) ∈ D.accept := by
  induction w generalizing Q with
  | nil =>
    simp only [List.foldl_nil, List.all_eq_true]
    exact forall_congr' fun q => forall_congr' fun hq => tailTest_iff (hQ hq)
  | cons a w ih =>
    rw [List.foldl_cons, ih _ (projectStep_sublist m set D Q a).subset]
    constructor
    · intro h q hq bs
      exact h _ ((mem_projectStep hQ).2 ⟨q, hq, bs.headD false, rfl⟩) bs.tail
    · intro h t ht bs
      obtain ⟨q, hq, b, rfl⟩ := (mem_projectStep hQ).1 ht
      exact h q hq (b :: bs)

private theorem universal_language {m : Nat} {set : Bool} {D : EncodedDFA Letter}
    {w : List Letter} (hw : ∀ a ∈ w, a ∈ letters m) :
    w ∈ (universal m set D).language ↔ ∀ bs, liftWord m set w bs ∈ D.language := by
  rw [universal, table_language (fun Q _ a _ =>
    List.mem_sublists.2 (projectStep_sublist m set D Q a))
    (List.mem_sublists.2 (List.singleton_sublist.2 List.mem_cons_self)) hw,
    projectFold w [D.start] (fun q h => (List.mem_singleton.1 h) ▸ List.mem_cons_self)]
  simp [EncodedDFA.mem_language_iff, DFA.eval, EncodedDFA.toDFA]

/-! ### Correctness for assignments -/

private def Represents (m : Nat) (w : List Letter) (v : Nat → Nat) (V : Nat → Finset Nat) : Prop :=
  ∀ i < m, lead i w = v i ∧ ∀ j, wordBit true i w j = true ↔ j ∈ V i

private def push {α : Type} (a : α) (v : Nat → α) : Nat → α
  | 0 => a
  | i + 1 => v i

private theorem getD_map_range {α : Type} (f : Nat → α) (d : α) (n j : Nat) :
    ((List.range n).map f).getD j d = if j < n then f j else d := by
  by_cases h : j < n <;> simp [List.getD, h]

private theorem set_prefix (X : Finset Nat) (j : Nat) :
    ((List.range (X.sup id + 1)).map fun i => decide (i ∈ X)).getD j false =
      decide (j ∈ X) := by
  rw [getD_map_range]
  split
  · rfl
  · rename_i h
    exact (decide_eq_false fun hj => h (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))).symm

private theorem nat_prefix (x j : Nat) :
    (List.replicate x true).getD j false = decide (j < x) := by
  by_cases h : j < x <;> simp [List.getD, h]

private theorem lift_rep_first {m : Nat} {w : List Letter}
    {v : Nat → Nat} {V : Nat → Finset Nat} (hr : Represents m w v V) (bs : List Bool)
    {x : Nat} (hx : lead 0 (liftWord m false w bs) = x) :
    Represents m (liftWord m false w bs) (push x v) V := by
  intro i hi
  refine ⟨?_, fun j => by
    have h : wordBit true i (liftWord m false w bs) j = wordBit true i w j :=
      wordBit_lift_other m false i w bs j
    rw [h]
    exact (hr i hi).2 j⟩
  cases i with
  | zero => exact hx
  | succ i =>
    have H (j : Nat) := wordBit_lift_same hi false w bs j
    rw [push, lead_eq]
    simpa only [H] using lead_eq.1 (hr i (by omega)).1

private theorem lift_rep_set {m : Nat} {w : List Letter} {v : Nat → Nat}
    {V : Nat → Finset Nat} (hr : Represents m w v V) (bs : List Bool) {X : Finset Nat}
    (hX : ∀ j, wordBit true 0 (liftWord m true w bs) j = true ↔ j ∈ X) :
    Represents m (liftWord m true w bs) v (push X V) := by
  intro i hi
  refine ⟨?_, ?_⟩
  · rw [lead_eq]
    have h (j : Nat) : wordBit false i (liftWord m true w bs) j = wordBit false i w j :=
      wordBit_lift_other m true i w bs j
    simpa only [h] using lead_eq.1 (hr i hi).1
  · cases i with
    | zero => exact hX
    | succ i =>
      intro j
      rw [wordBit_lift_same hi true w bs j]
      exact (hr i (by omega)).2 j

private theorem wordBit_getD (set : Bool) (i : Nat) (w : List Letter) (j : Nat) :
    wordBit set i w j = bit set i (w.getD j ([], [])) := by
  induction w generalizing j with
  | nil => cases set <;> rfl
  | cons a w ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

private theorem exists_representation (m : Nat) (v : Nat → Nat) (V : Nat → Finset Nat) :
    ∃ w : List Letter, (∀ a ∈ w, a ∈ letters m) ∧ Represents m w v V := by
  let n := (Finset.range m).sup fun i => max (v i) ((V i).sup id + 1)
  let row (j : Nat) : Letter :=
    ((List.range m).map fun i => decide (j < v i), (List.range m).map fun i => decide (j ∈ V i))
  let w := (List.range n).map row
  refine ⟨w, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
    simp [row, mem_letters]
  · intro i hi
    have hb : max (v i) ((V i).sup id + 1) ≤ n :=
      Finset.le_sup (f := fun i => max (v i) ((V i).sup id + 1)) (Finset.mem_range.2 hi)
    have h (set : Bool) (j : Nat) :
        wordBit set i w j = (bif set then decide (j ∈ V i) else decide (j < v i)) := by
      rw [wordBit_getD, getD_map_range]
      split
      · cases set <;> simp [bit, column, row, hi]
      · rename_i h
        have hn : ¬ j < v i := by omega
        have hV : j ∉ V i := fun hj => by
          have := Finset.le_sup (f := id) hj
          change j ≤ (V i).sup id at this
          omega
        cases set <;> simp [bit, column, hn, hV]
    exact ⟨lead_eq.2 ⟨by simp [h], fun j hj => by simp [h, hj]⟩, fun j => by simp [h]⟩

private def termFits (m : Nat) (t : WS1STerm) : Prop :=
  ∀ i, (termSpec t).1 = some i → i < m

private def fits (m : Nat) : WS1SFormula → Prop
  | .eq t u | .lt t u => termFits m t ∧ termFits m u
  | .mem t i => termFits m t ∧ i < m
  | .falsum => True
  | .imp φ ψ => fits m φ ∧ fits m ψ
  | .all φ | .allSet φ => fits m φ

private theorem term_rep {m : Nat} {w : List Letter} {v : Nat → Nat} {V : Nat → Finset Nat}
    {t : WS1STerm} (hr : Represents m w v V) (ht : termFits m t) :
    termVal (fun i => lead i w) (termSpec t) = t.eval v := by
  rw [← termVal_spec v t]
  unfold termVal
  cases h : (termSpec t).1 with
  | none => rfl
  | some i => simp [(hr i (ht i h)).1]

private def emptyDFA : EncodedDFA Letter := ⟨0, [], []⟩

private def compile (m : Nat) : WS1SFormula → EncodedDFA Letter
  | .eq t u => atomDFA (letters m) (false, false, termSpec t, termSpec u)
  | .lt t u => atomDFA (letters m) (false, true, termSpec t, termSpec u)
  | .mem t i => atomDFA (letters m) (true, false, termSpec t, (some i, 0))
  | .falsum => emptyDFA
  | .imp φ ψ => implication (letters m) (compile m φ) (compile m ψ)
  | .all φ => universal m false (compile m φ)
  | .allSet φ => universal m true (compile m φ)

private theorem compile_correct {m : Nat} (hm : 0 < m) (φ : WS1SFormula) (hf : fits m φ)
    {w : List Letter} (hw : ∀ a ∈ w, a ∈ letters m) {v : Nat → Nat} {V : Nat → Finset Nat}
    (hr : Represents m w v V) :
    w ∈ (compile m φ).language ↔ φ.Holds v V := by
  induction φ generalizing w v V with
  | eq t u =>
    rcases hf with ⟨ht, hu⟩
    rw [compile, atomDFA_language hw]
    simp [compareValues, term_rep hr ht, term_rep hr hu, WS1SFormula.Holds]
  | lt t u =>
    rcases hf with ⟨ht, hu⟩
    rw [compile, atomDFA_language hw]
    simp [compareValues, term_rep hr ht, term_rep hr hu, WS1SFormula.Holds]
  | mem t i =>
    rcases hf with ⟨ht, hi⟩
    rw [compile, atomDFA_language hw]
    simpa only [Bool.cond_true, term_rep hr ht, WS1SFormula.Holds, track, Option.getD_some]
      using (hr i hi).2 (t.eval v)
  | falsum =>
    simp [compile, emptyDFA, EncodedDFA.mem_language_iff, WS1SFormula.Holds]
  | imp φ ψ ihφ ihψ =>
    rw [compile, implication_language hw, WS1SFormula.Holds,
      ihφ hf.1 hw hr, ihψ hf.2 hw hr]
  | all φ ih =>
    rw [compile, universal_language hw, WS1SFormula.Holds]
    constructor
    · intro h x
      let bs := List.replicate x true
      have hx : lead 0 (liftWord m false w bs) = x := by
        rw [lead_eq]
        simp only [wordBit_lift_same hm false, bs, nat_prefix]
        simp
      exact (ih hf (liftWord_mem m false w bs hw)
        (lift_rep_first hr bs hx)).1 (h bs)
    · intro h bs
      exact (ih hf (liftWord_mem m false w bs hw)
        (lift_rep_first hr bs rfl)).2 (h (lead 0 (liftWord m false w bs)))
  | allSet φ ih =>
    rw [compile, universal_language hw, WS1SFormula.Holds]
    constructor
    · intro h X
      let bs := (List.range (X.sup id + 1)).map fun j => decide (j ∈ X)
      have hx (j : Nat) : wordBit true 0 (liftWord m true w bs) j = true ↔ j ∈ X := by
        simp only [wordBit_lift_same hm true, bs, set_prefix, decide_eq_true_eq]
      exact (ih hf (liftWord_mem m true w bs hw) (lift_rep_set hr bs hx)).1 (h bs)
    · intro h bs
      exact (ih hf (liftWord_mem m true w bs hw)
        (lift_rep_set hr bs fun _ => mem_setValue.symm)).2 (h (setValue (liftWord m true w bs) 0))

private theorem compile_univ {m : Nat} (hm : 0 < m) (φ : WS1SFormula) (hf : fits m φ) :
    checkAll (letters m) (compile m φ) (compile m φ).start = true ↔ ∀ v V, φ.Holds v V := by
  rw [checkAll_iff List.mem_cons_self]
  change (∀ w, (∀ a ∈ w, a ∈ letters m) → w ∈ (compile m φ).language) ↔ _
  constructor
  · intro h v V
    obtain ⟨w, hw, hr⟩ := exists_representation m v V
    exact (compile_correct hm φ hf hw hr).1 (h w hw)
  · intro h w hw
    exact (compile_correct hm φ hf hw (fun i _ => ⟨rfl, fun _ => mem_setValue.symm⟩)).2
      (h (fun i => lead i w) (setValue w))

/-! ### Decoding the Gödel numbering -/

-- A scan memoizes the results for all codes strictly below the current code.
private def scan {α : Type} (f : List α → α) : Nat → List α
  | 0 => []
  | n + 1 => scan f n ++ [f (scan f n)]

private theorem length_scan {α : Type} (f : List α → α) (n : Nat) :
    (scan f n).length = n := by
  induction n <;> simp_all [scan]

private theorem scan_get {α : Type} (f : List α → α) (d : α) {n i : Nat} (hi : i < n) :
    (scan f n).getD i d = f (scan f i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i < n
    · have h' : i < (scan f n).length := by simpa [length_scan] using h
      simpa only [scan, List.getD, List.getElem?_append_left h'] using ih h
    · have he : i = n := by omega
      subst i
      simp [scan, List.getD, length_scan]

private theorem payload_lt (tag k : Nat) (h : 0 < tag) : k < Nat.pair tag k :=
  (by omega : k < tag + k).trans_le (Nat.add_le_pair _ _)

private def termNode (tag k : Nat) (sub : Option TermSpec) : Option TermSpec :=
  if tag = 0 then some (some k, 0)
  else if tag = 1 ∧ k = 0 then some (none, 0)
  else if tag = 2 then sub.map fun t => (t.1, t.2 + 1)
  else none

private def termStep (ts : List (Option TermSpec)) : Option TermSpec :=
  let p := ts.length.unpair
  termNode p.1 p.2 (ts.getD p.2 none)

private def decodeTerm (n : Nat) : Option TermSpec := termStep (scan termStep n)

private theorem decodeTerm_pair (tag k : Nat) :
    decodeTerm (Nat.pair tag k) = termNode tag k (decodeTerm k) := by
  conv_lhs => rw [decodeTerm, termStep, length_scan, Nat.unpair_pair]
  dsimp only
  by_cases h : tag = 2
  · congr 1
    exact scan_get termStep none (payload_lt tag k (by omega))
  · unfold termNode
    simp [h]

private theorem decodeTerm_spec (t : WS1STerm) :
    decodeTerm (codeWS1STerm t) = some (termSpec t) := by
  induction t with
  | var i => simp [codeWS1STerm, decodeTerm_pair, termNode, termSpec]
  | zero => simp [codeWS1STerm, decodeTerm_pair, termNode, termSpec]
  | succ t ih => simp [codeWS1STerm, decodeTerm_pair, termNode, termSpec, ih]

private theorem decodeTerm_sound (n : Nat) {t : TermSpec} (h : decodeTerm n = some t) :
    ∃ u : WS1STerm, codeWS1STerm u = n ∧ termSpec u = t := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    let tag := n.unpair.1
    let k := n.unpair.2
    have hn : Nat.pair tag k = n := Nat.pair_unpair n
    rw [← hn, decodeTerm_pair] at h
    by_cases h0 : tag = 0
    · have he : termSpec (.var k) = t := by simpa [termNode, termSpec, h0] using h
      exact ⟨.var k, by simpa [codeWS1STerm, h0] using hn, he⟩
    by_cases h1 : tag = 1 ∧ k = 0
    · have he : termSpec .zero = t := by simpa [termNode, termSpec, h0, h1] using h
      exact ⟨.zero, by simpa [codeWS1STerm, h1.1, h1.2] using hn, he⟩
    by_cases h2 : tag = 2
    · cases hd : decodeTerm k with
      | none => simp [termNode, h2, hd] at h
      | some s =>
        have hk : k < n := hn ▸ payload_lt tag k (by omega)
        obtain ⟨u, hu, hspec⟩ := ih k hk hd
        exact ⟨.succ u, by simpa [codeWS1STerm, hu, h2] using hn,
          by simpa [termNode, h0, h1, h2, hd, termSpec, hspec] using h⟩
    · simp [termNode, h0, h1, h2] at h

private def formulaNode (m tag k : Nat) (t u : Option TermSpec)
    (left right body : Option (EncodedDFA Letter)) : Option (EncodedDFA Letter) :=
  if tag < 2 then
    t.bind fun x => u.map fun y => atomDFA (letters m) (false, tag == 1, x, y)
  else if tag = 2 then
    t.map fun x => atomDFA (letters m) (true, false, x, (some k.unpair.2, 0))
  else if tag = 3 ∧ k = 0 then some emptyDFA
  else if tag = 4 then
    left.bind fun D => right.map fun E => implication (letters m) D E
  else if tag = 5 ∨ tag = 6 then
    body.map fun D => universal m (tag == 6) D
  else none

private def formulaStep (m : Nat) (ds : List (Option (EncodedDFA Letter))) :
    Option (EncodedDFA Letter) :=
  let p := ds.length.unpair
  let k := p.2.unpair
  formulaNode m p.1 p.2 (decodeTerm k.1) (decodeTerm k.2)
    (ds.getD k.1 none) (ds.getD k.2 none) (ds.getD p.2 none)

private def decodeFormula (m n : Nat) : Option (EncodedDFA Letter) :=
  formulaStep m (scan (formulaStep m) n)

private theorem decodeFormula_pair (m tag k : Nat) :
    decodeFormula m (Nat.pair tag k) =
      formulaNode m tag k (decodeTerm k.unpair.1) (decodeTerm k.unpair.2)
        (decodeFormula m k.unpair.1) (decodeFormula m k.unpair.2) (decodeFormula m k) := by
  by_cases h : 0 < tag
  · have hk := payload_lt tag k h
    have hl := (Nat.unpair_left_le k).trans_lt hk
    have hr := (Nat.unpair_right_le k).trans_lt hk
    conv_lhs => rw [decodeFormula, formulaStep, length_scan, Nat.unpair_pair]
    dsimp only
    rw [scan_get (formulaStep m) none hl, scan_get (formulaStep m) none hr,
      scan_get (formulaStep m) none hk]
    rfl
  · have ht : tag = 0 := by omega
    simp [decodeFormula, formulaStep, length_scan, ht, formulaNode]

private theorem decodeFormula_spec (m : Nat) (φ : WS1SFormula) :
    decodeFormula m (codeWS1S φ) = some (compile m φ) := by
  induction φ <;>
    simp_all [codeWS1S, decodeFormula_pair, decodeTerm_spec, formulaNode, compile]

private theorem decodeFormula_sound (m n : Nat) {D : EncodedDFA Letter}
    (h : decodeFormula m n = some D) :
    ∃ φ : WS1SFormula, codeWS1S φ = n ∧ compile m φ = D := by
  induction n using Nat.strong_induction_on generalizing D with
  | ind n ih =>
    let tag := n.unpair.1
    let k := n.unpair.2
    have hn : Nat.pair tag k = n := Nat.pair_unpair n
    have hp : Nat.pair k.unpair.1 k.unpair.2 = k := Nat.pair_unpair k
    have hk (ht : 0 < tag) : k < n := hn ▸ payload_lt tag k ht
    rw [← hn, decodeFormula_pair] at h
    by_cases hlt : tag < 2
    · simp only [formulaNode, ite_eq_left hlt, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at h
      obtain ⟨t, ht, u, hu, hD⟩ := h
      obtain ⟨a, ha, hta⟩ := decodeTerm_sound _ ht
      obtain ⟨b, hb, hub⟩ := decodeTerm_sound _ hu
      have htag : tag = 0 ∨ tag = 1 := by omega
      rcases htag with h0 | h1
      · exact ⟨.eq a b, by simpa [codeWS1S, ha, hb, hp, h0] using hn,
          by simpa [compile, hta, hub, h0] using hD⟩
      · exact ⟨.lt a b, by simpa [codeWS1S, ha, hb, hp, h1] using hn,
          by simpa [compile, hta, hub, h1] using hD⟩
    by_cases h2 : tag = 2
    · simp only [formulaNode, ite_eq_right hlt, ite_eq_left h2, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, hD⟩ := h
      obtain ⟨a, ha, hta⟩ := decodeTerm_sound _ ht
      exact ⟨.mem a k.unpair.2, by simpa [codeWS1S, ha, hp, h2] using hn,
        by simpa [compile, hta] using hD⟩
    by_cases h3 : tag = 3 ∧ k = 0
    · exact ⟨.falsum, by simpa [codeWS1S, h3.1, h3.2] using hn,
        by simpa [formulaNode, hlt, h2, h3, compile] using h⟩
    by_cases h4 : tag = 4
    · simp only [formulaNode, ite_eq_right hlt, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4,
        Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨L, hL, R, hR, hD⟩ := h
      obtain ⟨φ, hφ, hcφ⟩ := ih _ ((Nat.unpair_left_le k).trans_lt (hk (by omega))) hL
      obtain ⟨ψ, hψ, hcψ⟩ := ih _ ((Nat.unpair_right_le k).trans_lt (hk (by omega))) hR
      exact ⟨.imp φ ψ, by simpa [codeWS1S, hφ, hψ, hp, h4] using hn,
        by simpa [compile, hcφ, hcψ] using hD⟩
    by_cases h56 : tag = 5 ∨ tag = 6
    · simp only [formulaNode, ite_eq_right hlt, ite_eq_right h2, ite_eq_right h3,
        ite_eq_right h4, ite_eq_left h56, Option.map_eq_some_iff] at h
      obtain ⟨E, hE, hD⟩ := h
      obtain ⟨φ, hφ, hcomp⟩ := ih _ (hk (by omega)) hE
      rcases h56 with h5 | h6
      · exact ⟨.all φ, by simpa [codeWS1S, hφ, h5] using hn,
          by simpa [compile, hcomp, h5] using hD⟩
      · exact ⟨.allSet φ, by simpa [codeWS1S, hφ, h6] using hn,
          by simpa [compile, hcomp, h6] using hD⟩
    · simp [formulaNode, hlt, h2, h3, h4, h56] at h

private theorem term_index_le (t : WS1STerm) {i : Nat} (hi : (termSpec t).1 = some i) :
    i ≤ codeWS1STerm t := by
  induction t with
  | var j =>
    have h : j = i := Option.some.inj hi
    exact h ▸ Nat.right_le_pair 0 j
  | zero => cases hi
  | succ t ih => exact ih hi |>.trans (Nat.right_le_pair 2 _)

private theorem fits_of_code {m : Nat} (φ : WS1SFormula) (h : codeWS1S φ < m) : fits m φ := by
  have termFit (t : WS1STerm) (ht : codeWS1STerm t < m) : termFits m t :=
    fun _ hi => (term_index_le t hi).trans_lt ht
  induction φ with
  | eq t u | lt t u =>
    have hp : Nat.pair (codeWS1STerm t) (codeWS1STerm u) < m :=
      (Nat.right_le_pair _ _).trans_lt h
    exact ⟨termFit t ((Nat.left_le_pair _ _).trans_lt hp),
      termFit u ((Nat.right_le_pair _ _).trans_lt hp)⟩
  | mem t i =>
    have hp : Nat.pair (codeWS1STerm t) i < m := (Nat.right_le_pair _ _).trans_lt h
    exact ⟨termFit t ((Nat.left_le_pair _ _).trans_lt hp), (Nat.right_le_pair _ _).trans_lt hp⟩
  | falsum => trivial
  | imp φ ψ ihφ ihψ =>
    have hp : Nat.pair (codeWS1S φ) (codeWS1S ψ) < m := (Nat.right_le_pair _ _).trans_lt h
    exact ⟨ihφ ((Nat.left_le_pair _ _).trans_lt hp), ihψ ((Nat.right_le_pair _ _).trans_lt hp)⟩
  | all φ ih | allSet φ ih => exact ih ((Nat.right_le_pair _ _).trans_lt h)

private def decision (n : Nat) : Bool :=
  ((decodeFormula (n + 1) n).map fun D => checkAll (letters (n + 1)) D D.start).getD false

private theorem decision_spec (n : Nat) :
    decision n = true ↔ ∃ φ : WS1SFormula,
      codeWS1S φ = n ∧ ∀ (v : Nat → Nat) (V : Nat → Finset Nat), φ.Holds v V := by
  have H (φ : WS1SFormula) (hφ : codeWS1S φ = n) :=
    compile_univ (Nat.succ_pos n) φ (fits_of_code φ (hφ ▸ Nat.lt_succ_self n))
  constructor
  · intro h
    cases hD : decodeFormula (n + 1) n with
    | none => simp [decision, hD] at h
    | some D =>
      obtain ⟨φ, hφ, hc⟩ := decodeFormula_sound _ _ hD
      exact ⟨φ, hφ, (H φ hφ).1 (by simpa [decision, hD, hc] using h)⟩
  · rintro ⟨φ, hφ, h⟩
    have hD := decodeFormula_spec (n + 1) φ
    rw [hφ] at hD
    simpa [decision, hD] using (H φ hφ).2 h

/-! ### Primitive recursiveness of the decision procedure -/

section Computability

attribute [local fun_prop] Primrec
attribute [local fun_prop] Primrec.id Primrec.const Primrec.comp Primrec.pair
  Primrec.fst Primrec.snd Primrec.encode Primrec.unpair Primrec.list_length
  Primrec.list_range Primrec.option_some Primrec.option_isSome Primrec.not Primrec.cond

variable {ρ α σ : Type} [Primcodable ρ] [Primcodable α] [Primcodable σ]

@[local fun_prop] private theorem pr_add {f g : ρ → Nat} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => f x + g x := Primrec.nat_add.comp hf hg

@[local fun_prop] private theorem pr_sub {f g : ρ → Nat} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => f x - g x := Primrec.nat_sub.comp hf hg

@[local fun_prop] private theorem pr_lt {f g : ρ → Nat} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => decide (f x < g x) := Primrec.nat_lt.decide.comp hf hg

@[local fun_prop] private theorem pr_beq {f g : ρ → α} [DecidableEq α]
    (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x == g x :=
  Primrec.beq.comp hf hg

@[local fun_prop] private theorem pr_and {f g : ρ → Bool} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => f x && g x := Primrec.and.comp hf hg

@[local fun_prop] private theorem pr_or {f g : ρ → Bool} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => f x || g x := Primrec.or.comp hf hg

@[local fun_prop] private theorem pr_cons {f : ρ → α} {g : ρ → List α}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x :: g x :=
  Primrec.list_cons.comp hf hg

@[local fun_prop] private theorem pr_getD {f : ρ → List α} {g : ρ → Nat} {a : α}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun x => (f x).getD (g x) a :=
  (Primrec.list_getD a).comp hf hg

@[local fun_prop] private theorem pr_option_getD {f : ρ → Option α} {g : ρ → α}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun x => (f x).getD (g x) :=
  Primrec.option_getD.comp hf hg

@[local fun_prop] private theorem pr_take {f : ρ → Nat} {g : ρ → List α}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun x => (g x).take (f x) :=
  Primrec.list_take.comp hf hg

@[local fun_prop] private theorem pr_memB {f : ρ → List Nat} {g : ρ → Nat}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun x => memB (f x) (g x) :=
  primrec_memB.comp hf hg

attribute [local fun_prop] EncodedDFA.primrec_start EncodedDFA.primrec_accept

private theorem pr_states {f : ρ → EncodedDFA α} (hf : Primrec f) :
    Primrec fun x => (f x).states := by
  unfold EncodedDFA.states
  refine Primrec.list_cons.comp (EncodedDFA.primrec_start.comp hf) ?_
  exact Primrec.list_map (EncodedDFA.primrec_trans.comp hf) (by unfold Primrec₂; fun_prop)

attribute [local fun_prop] pr_states

@[local fun_prop] private theorem pr_step [DecidableEq α] {f : ρ → EncodedDFA α}
    {g : ρ → Nat} {h : ρ → α} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun x => (f x).step (g x) (h x) :=
  EncodedDFA.primrec_step.comp (Primrec.pair hf (Primrec.pair hg hh))

private theorem pr_table {A : ρ → List α} {S : ρ → List σ} {o : ρ → σ}
    {δ : ρ → σ → α → σ} {F : ρ → σ → Bool}
    (hA : Primrec A) (hS : Primrec S) (ho : Primrec o)
    (hδ : Primrec fun p : ρ × σ × α => δ p.1 p.2.1 p.2.2) (hF : Primrec₂ F) :
    Primrec fun x => table (A x) (S x) (o x) (δ x) (F x) := by
  unfold table
  refine EncodedDFA.primrec_mk.comp (Primrec.pair (Primrec.encode.comp ho) (Primrec.pair ?_ ?_))
  · exact Primrec.list_map (primrec_list_filter hF hS) (Primrec.encode.comp₂ Primrec₂.right)
  · refine Primrec.list_flatMap hS ?_
    unfold Primrec₂
    refine Primrec.list_map (hA.comp Primrec.fst) ?_
    unfold Primrec₂
    have hargs : Primrec fun q : (ρ × σ) × α => (q.1.1, q.1.2, q.2) := by fun_prop
    exact Primrec.pair (by fun_prop) (Primrec.encode.comp (hδ.comp hargs))

private theorem pr_reachRound [DecidableEq α] {A : ρ → List α} {D : ρ → EncodedDFA α}
    {q : ρ → Nat} {R : ρ → List Nat} (hA : Primrec A) (hD : Primrec D)
    (hq : Primrec q) (hR : Primrec R) :
    Primrec fun x => reachRound (A x) (D x) (q x) (R x) := by
  unfold reachRound
  refine primrec_list_filter ?_ (pr_states hD)
  unfold Primrec₂
  refine Primrec.or.comp (by fun_prop) ?_
  refine Primrec.list_any (hR.comp Primrec.fst) ?_
  unfold Primrec₂
  refine Primrec.or.comp (by fun_prop) ?_
  exact Primrec.list_any (by fun_prop) (by unfold Primrec₂; fun_prop)

private theorem pr_checkAll [DecidableEq α] {A : ρ → List α} {D : ρ → EncodedDFA α}
    {q : ρ → Nat} (hA : Primrec A) (hD : Primrec D) (hq : Primrec q) :
    Primrec fun x => checkAll (A x) (D x) (q x) := by
  unfold checkAll
  refine Primrec.list_all ?_ (by unfold Primrec₂; fun_prop)
  exact Primrec.nat_iterate (by fun_prop) (Primrec.const [])
    (by
      unfold Primrec₂
      exact pr_reachRound (hA.comp Primrec.fst) (hD.comp Primrec.fst)
        (hq.comp Primrec.fst) Primrec.snd)

attribute [local fun_prop] pr_checkAll

private theorem pr_bitWords : Primrec bitWords := by
  have h : Primrec₂ fun (_ : Nat) (ws : List (List Bool)) =>
      ws.flatMap fun w => [false :: w, true :: w] := by
    unfold Primrec₂
    exact Primrec.list_flatMap Primrec.snd (by unfold Primrec₂; fun_prop)
  refine (Primrec.nat_rec₁ [[]] h).of_eq ?_
  intro n
  induction n <;> simp_all [bitWords]

@[local fun_prop] private theorem pr_letters : Primrec letters := by
  unfold letters
  refine Primrec.list_flatMap pr_bitWords ?_
  unfold Primrec₂
  exact Primrec.list_map (pr_bitWords.comp Primrec.fst) (by unfold Primrec₂; fun_prop)

private theorem pr_sublists : Primrec (List.sublists : List α → List (List α)) := by
  refine (Primrec.list_foldr (h := fun _ p => p.2.flatMap fun l => [l, p.1 :: l])
    Primrec.id (Primrec.const [[]]) ?_).of_eq ?_
  · unfold Primrec₂
    exact Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) (by unfold Primrec₂; fun_prop)
  · intro l
    induction l <;> simp_all [List.sublists_cons, List.bind_eq_flatMap]

attribute [local fun_prop] pr_sublists

@[local fun_prop] private theorem pr_blank : Primrec blank := by
  have h : Primrec fun m => List.replicate m false := by
    have step : Primrec₂ fun (_ : Nat) (l : List Bool) => false :: l :=
      Primrec.list_cons.comp₂ (Primrec₂.const false) Primrec₂.right
    refine (Primrec.nat_rec₁ [] step).of_eq ?_
    intro n
    induction n <;> simp_all [List.replicate_succ]
  exact Primrec.pair h h

@[local fun_prop] private theorem pr_insertBit {m : ρ → Nat} {set b : ρ → Bool}
    {a : ρ → Letter} (hm : Primrec m) (hs : Primrec set) (hb : Primrec b) (ha : Primrec a) :
    Primrec fun x => insertBit (m x) (set x) (b x) (a x) := by
  unfold insertBit
  fun_prop

@[local fun_prop] private theorem pr_bit {set : ρ → Bool} {i : ρ → Nat} {a : ρ → Letter}
    (hs : Primrec set) (hi : Primrec i) (ha : Primrec a) :
    Primrec fun x => bit (set x) (i x) (a x) := by
  unfold bit column
  fun_prop

@[local fun_prop] private theorem pr_initial : Primrec initial := by
  unfold initial
  fun_prop

@[local fun_prop] private theorem pr_track : Primrec track := by
  unfold track
  fun_prop

@[local fun_prop] private theorem pr_counters : Primrec counters := by
  unfold counters
  exact Primrec.list_flatMap (by fun_prop) (by unfold Primrec₂; fun_prop)

@[local fun_prop] private theorem pr_waits {t : ρ → TermSpec} {s : ρ → Counter}
    {a : ρ → Letter} (ht : Primrec t) (hs : Primrec s) (ha : Primrec a) :
    Primrec fun x => waits (t x) (s x) (a x) := by
  unfold waits
  fun_prop

@[local fun_prop] private theorem pr_positive {t : ρ → TermSpec} {s : ρ → Counter}
    {a : ρ → Letter} (ht : Primrec t) (hs : Primrec s) (ha : Primrec a) :
    Primrec fun x => positive (t x) (s x) (a x) := by
  unfold positive
  fun_prop

@[local fun_prop] private theorem pr_advance {t : ρ → TermSpec} {s : ρ → Counter}
    {a : ρ → Letter} (ht : Primrec t) (hs : Primrec s) (ha : Primrec a) :
    Primrec fun x => advance (t x) (s x) (a x) := by
  unfold advance
  fun_prop

@[local fun_prop] private theorem pr_compareValues {lt : ρ → Bool} {a b : ρ → Nat}
    (hl : Primrec lt) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => compareValues (lt x) (a x) (b x) := by
  unfold compareValues
  fun_prop

@[local fun_prop] private theorem pr_bool_toNat : Primrec Bool.toNat := Primrec.dom_bool _

private theorem pr_atomDone : Primrec₂ atomDone := by
  change Primrec (fun p : Atom × AtomState => atomDone p.1 p.2)
  unfold atomDone
  fun_prop

private theorem pr_atomStep :
    Primrec fun p : Atom × AtomState × Letter => atomStep p.1 p.2.1 p.2.2 := by
  unfold atomStep
  simp only [← Bool.cond_eq_ite]
  fun_prop

private theorem pr_atomStates : Primrec atomStates := by
  unfold atomStates
  refine Primrec.list_flatMap (Primrec.const [none, some false, some true]) ?_
  unfold Primrec₂
  refine Primrec.list_flatMap (by fun_prop) ?_
  unfold Primrec₂
  exact Primrec.list_map (by fun_prop) (by unfold Primrec₂; fun_prop)

@[local fun_prop] private theorem pr_atomDFA {A : ρ → List Letter} {p : ρ → Atom}
    (hA : Primrec A) (hp : Primrec p) : Primrec fun x => atomDFA (A x) (p x) := by
  unfold atomDFA
  refine pr_table hA (pr_atomStates.comp hp) (by fun_prop) ?_ ?_
  · exact pr_atomStep.comp (Primrec.pair (hp.comp Primrec.fst) Primrec.snd)
  · exact (pr_atomDone.comp (hp.comp Primrec.fst) Primrec.snd).to₂

@[local fun_prop] private theorem pr_implication {A : ρ → List Letter}
    {D E : ρ → EncodedDFA Letter} (hA : Primrec A) (hD : Primrec D) (hE : Primrec E) :
    Primrec fun x => implication (A x) (D x) (E x) := by
  unfold implication
  refine pr_table hA ?_ (by fun_prop) (by fun_prop) (by unfold Primrec₂; fun_prop)
  refine Primrec.list_flatMap (pr_states hD) ?_
  unfold Primrec₂
  exact Primrec.list_map (by fun_prop) (by unfold Primrec₂; fun_prop)

@[local fun_prop] private theorem pr_tailTest {m : ρ → Nat} {set : ρ → Bool}
    {D : ρ → EncodedDFA Letter} {q : ρ → Nat}
    (hm : Primrec m) (hs : Primrec set) (hD : Primrec D) (hq : Primrec q) :
    Primrec fun x => tailTest (m x) (set x) (D x) (q x) := by
  unfold tailTest
  let E (x : ρ) := table [false, true] (D x).states (q x)
    (fun s b => (D x).step s (insertBit (m x) (set x) b (blank (m x)))) (memB (D x).accept)
  have hE : Primrec E :=
    pr_table (Primrec.const _) (pr_states hD) hq (by fun_prop) (by unfold Primrec₂; fun_prop)
  exact pr_checkAll (Primrec.const _) hE (EncodedDFA.primrec_start.comp hE)

@[local fun_prop] private theorem pr_projectStep {m : ρ → Nat} {set : ρ → Bool}
    {D : ρ → EncodedDFA Letter} {Q : ρ → List Nat} {a : ρ → Letter}
    (hm : Primrec m) (hs : Primrec set) (hD : Primrec D) (hQ : Primrec Q) (ha : Primrec a) :
    Primrec fun x => projectStep (m x) (set x) (D x) (Q x) (a x) := by
  unfold projectStep
  refine primrec_list_filter ?_ (pr_states hD)
  unfold Primrec₂
  exact Primrec.list_any (hQ.comp Primrec.fst) (by unfold Primrec₂; fun_prop)

@[local fun_prop] private theorem pr_universal {m : ρ → Nat} {set : ρ → Bool}
    {D : ρ → EncodedDFA Letter} (hm : Primrec m) (hs : Primrec set) (hD : Primrec D) :
    Primrec fun x => universal (m x) (set x) (D x) := by
  unfold universal
  refine pr_table (pr_letters.comp hm) (by fun_prop) (by fun_prop) (by fun_prop) ?_
  unfold Primrec₂
  exact Primrec.list_all Primrec.snd (by unfold Primrec₂; fun_prop)

private theorem pr_scan (f : ρ → List α → α) (hf : Primrec₂ f) :
    Primrec fun p : ρ × Nat => scan (f p.1) p.2 := by
  refine (Primrec.nat_iterate (h := fun p l => l ++ [f p.1 l]) Primrec.snd (Primrec.const [])
    ?_).of_eq ?_
  · unfold Primrec₂
    exact Primrec.list_append.comp Primrec.snd
      (Primrec.list_cons.comp (hf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.const []))
  · rintro ⟨a, n⟩
    dsimp only
    induction n <;> simp_all [Function.iterate_succ_apply', scan]

private theorem pr_termStep : Primrec termStep := by
  unfold termStep termNode
  dsimp only
  refine Primrec.ite (Primrec.eq.comp (by fun_prop) (Primrec.const 0)) (by fun_prop) ?_
  refine Primrec.ite ((Primrec.eq.comp (by fun_prop) (Primrec.const 1)).and
    (Primrec.eq.comp (by fun_prop) (Primrec.const 0))) (Primrec.const (some (none, 0))) ?_
  refine Primrec.ite (Primrec.eq.comp (by fun_prop) (Primrec.const 2)) ?_ (Primrec.const none)
  exact Primrec.option_map (by fun_prop) (by unfold Primrec₂; fun_prop)

@[local fun_prop] private theorem pr_decodeTerm : Primrec decodeTerm :=
  pr_termStep.comp ((pr_scan (fun (_ : Unit) => termStep) (pr_termStep.comp Primrec.snd).to₂).comp
    (Primrec.pair (Primrec.const ()) Primrec.id))

private theorem pr_formulaNode {m tag k : ρ → Nat} {t u : ρ → Option TermSpec}
    {l r b : ρ → Option (EncodedDFA Letter)} (hm : Primrec m) (ht : Primrec tag) (hk : Primrec k)
    (htm : Primrec t) (hu : Primrec u) (hl : Primrec l) (hr : Primrec r) (hb : Primrec b) :
    Primrec fun x => formulaNode (m x) (tag x) (k x) (t x) (u x) (l x) (r x) (b x) := by
  unfold formulaNode
  refine Primrec.ite (Primrec.nat_lt.comp ht (Primrec.const 2)) ?_ ?_
  · refine Primrec.option_bind htm ?_
    unfold Primrec₂
    exact Primrec.option_map (hu.comp Primrec.fst) (by unfold Primrec₂; fun_prop)
  · refine Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) ?_ ?_
    · exact Primrec.option_map htm (by unfold Primrec₂; fun_prop)
    · refine Primrec.ite ((Primrec.eq.comp ht (Primrec.const 3)).and
        (Primrec.eq.comp hk (Primrec.const 0))) (Primrec.const (some emptyDFA)) ?_
      refine Primrec.ite (Primrec.eq.comp ht (Primrec.const 4)) ?_ ?_
      · refine Primrec.option_bind hl ?_
        unfold Primrec₂
        exact Primrec.option_map (hr.comp Primrec.fst) (by unfold Primrec₂; fun_prop)
      · exact Primrec.ite ((Primrec.eq.comp ht (Primrec.const 5)).or
          (Primrec.eq.comp ht (Primrec.const 6)))
          (Primrec.option_map hb (by unfold Primrec₂; fun_prop)) (Primrec.const none)

private theorem pr_formulaStep : Primrec₂ formulaStep := by
  change Primrec (fun p : Nat × List (Option (EncodedDFA Letter)) => formulaStep p.1 p.2)
  unfold formulaStep
  exact pr_formulaNode (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

private theorem pr_decodeFormula : Primrec₂ decodeFormula :=
  (pr_formulaStep.comp Primrec.fst (pr_scan formulaStep pr_formulaStep)).to₂

private theorem pr_decision : Primrec decision :=
  Primrec.option_getD.comp
    (Primrec.option_map (pr_decodeFormula.comp (by fun_prop) Primrec.id)
      (by unfold Primrec₂; fun_prop))
    (Primrec.const false)

end Computability

/-- Decidability of WS1S: the set of Gödel codes of WS1S formulas valid under every
assignment is computable. The statement is a `ComputablePred` over `Nat` via the
explicit Gödel numbering `codeWS1S`: a bare `∃ dec : WS1SFormula → Bool` would not
express algorithmic decidability, since classical choice supplies a characteristic
function for every predicate. The standard proof compiles formulas to Büchi automata
over finite words and checks emptiness.
Source: J. R. Büchi, "Weak second-order arithmetic and finite automata", Zeitschrift für
mathematische Logik und Grundlagen der Mathematik 6 (1960), 66-92; see also
W. Thomas, "Languages, Automata, and Logic", in Handbook of Formal Languages, Vol. 3,
Springer, 1997, §7. -/
public theorem ws1s_decidable :
    ComputablePred (fun n : Nat => ∃ φ : WS1SFormula,
      codeWS1S φ = n ∧ ∀ (v : Nat → Nat) (V : Nat → Finset Nat), φ.Holds v V)
    := by
  exact computablePred_of_primrec_bool pr_decision decision_spec

end Cslib.Logic.WS1SWanted
