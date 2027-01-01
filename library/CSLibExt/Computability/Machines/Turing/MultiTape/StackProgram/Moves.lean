/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.StackProgram
public import Mathlib.Tactic.Ring
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Basic stack programs

Small programs of the language of `StackProgram` with their exact effect on stores: moving,
copying and clearing stacks, rewinding the input head, decrementing a binary counter, reading one
self-delimiting block, and completing a bitstring to the canonical binary form of the number it
decodes to.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Turing.MultiTapeTM.StackProgram

open _root_.Turing MetaMathlibExt.BitstringEncoding

variable {K σ : Type} [DecidableEq K] {x : List Bool} {B : ℕ}

/-! ### Binary words -/

/-- **The number written by a binary word.** The number that a list of bits writes in binary, its
least significant bit first: the empty word writes `0`, and the word with first bit `b` and rest `l`
writes `b + 2 * natOf l`, where `true` counts as `1` and `false` as `0`. -/
def natOf : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * natOf l

/-- **Canonical binary words.** A binary word, least significant bit first, is canonical when it has
no superfluous leading zero: its last letter, if any, is `true`. The empty word is canonical. -/
def Canon (l : List Bool) : Prop := l.getLast? ≠ some false

/-- **Completion to a canonical word.** The binary word `l` followed by `true` if its last letter is
`false`, and `l` itself otherwise. It is the canonical binary form of the number that
`Computability.decodeNat` reads from `l` (`encodeNat_decodeNat`). -/
def normBits (l : List Bool) : List Bool :=
  if l.getLast? = some false then l ++ [true] else l

/-- **Predecessor on binary words.** The operation on binary words, least significant bit first,
that takes the binary form of `n + 1` to that of `n` (`decBits_encodeNat`): every `false` in front
of the first `true` becomes `true`, and that first `true` becomes `false`, or is dropped when it is
the last letter. In a word without `true` every letter becomes `true`. -/
def decBits : List Bool → List Bool
  | [] => []
  | true :: l => if l = [] then [] else false :: l
  | false :: l => true :: decBits l

/-- The empty binary word writes the number `0`. -/
@[simp] lemma natOf_nil : natOf [] = 0 := rfl

/-- The binary word with least significant bit `b` and further bits `l` writes the number
`b + 2 * natOf l`, where `true` counts as `1` and `false` as `0`. -/
@[simp] lemma natOf_cons (b : Bool) (l : List Bool) : natOf (b :: l) = b.toNat + 2 * natOf l := rfl

/-- The concatenation `l ++ l'` of two binary words, least significant bits first, writes the number
`natOf l + 2 ^ |l| * natOf l'`, where `|l|` is the length of `l`. -/
lemma natOf_append (l l' : List Bool) : natOf (l ++ l') = natOf l + 2 ^ l.length * natOf l' := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih, pow_succ]; ring

/-- A binary word of length `m` writes a number below `2 ^ m`. -/
lemma natOf_lt (l : List Bool) : natOf l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have := Bool.toNat_le b
    rw [natOf_cons, List.length_cons, pow_succ]
    omega

private lemma canon_nil : Canon [] := by simp [Canon]

/-- The binary word with first bit `b` and rest `l` is canonical exactly when `l` is canonical and,
if `l` is empty, `b` is `true`. -/
lemma canon_cons_iff {b : Bool} {l : List Bool} :
    Canon (b :: l) ↔ Canon l ∧ (l = [] → b = true) := by
  cases l with
  | nil => cases b <;> simp [Canon]
  | cons c l => simp [Canon, List.getLast?_cons_cons]

/-- A binary word that ends with a nonempty canonical word is canonical: if `l'` is canonical and
not empty, then `l ++ l'` is canonical for every word `l`. -/
lemma canon_append {l l' : List Bool} (h : Canon l') (hl : l' ≠ []) : Canon (l ++ l') := by
  unfold Canon at *
  rwa [List.getLast?_append_of_ne_nil _ hl]

private lemma canon_normBits (l : List Bool) : Canon (normBits l) := by
  unfold Canon normBits
  split_ifs with h
  · simp
  · exact h

private lemma Canon.normBits_eq {l : List Bool} (h : Canon l) : normBits l = l := ite_eq_right h

private lemma Canon.natOf_pos {l : List Bool} (h : Canon l) (hl : l ≠ []) : 0 < natOf l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons b l ih =>
    rw [canon_cons_iff] at h
    by_cases hl' : l = []
    · simp [hl', h.2 hl']
    · have := ih h.1 hl'
      simp
      omega

/-- Two canonical binary words that write the same number are equal. -/
lemma Canon.natOf_inj {l l' : List Bool} (h : Canon l) (h' : Canon l') (he : natOf l = natOf l') :
    l = l' := by
  induction l generalizing l' with
  | nil =>
    by_contra hl'
    have := h'.natOf_pos (Ne.symm hl')
    simp at he
    omega
  | cons b l ih =>
    cases l' with
    | nil =>
      have := h.natOf_pos (by simp)
      simp only [natOf_nil] at he
      omega
    | cons b' l' =>
      rw [canon_cons_iff] at h h'
      have hb : b = b' ∧ natOf l = natOf l' := by
        rw [natOf_cons, natOf_cons] at he
        cases b <;> cases b' <;> simp at he ⊢ <;> omega
      rw [hb.1, ih h.1 h'.1 hb.2]

private lemma cast_decodePosNum (l : List Bool) :
    ((Computability.decodePosNum l : PosNum) : ℕ) =
      if l.getLast? = some true then natOf l else natOf l + 2 ^ l.length := by
  induction l with
  | nil => simp [Computability.decodePosNum]
  | cons b l ih =>
    cases b with
    | false =>
      cases l with
      | nil => simp [Computability.decodePosNum]
      | cons c l =>
        rw [List.getLast?_cons_cons]
        simp only [Computability.decodePosNum] at ih ⊢
        rw [PosNum.cast_bit0, ih]
        split_ifs <;> simp [pow_succ] <;> ring
    | true =>
      cases l with
      | nil => simp [Computability.decodePosNum]
      | cons c l =>
        rw [List.getLast?_cons_cons]
        simp only [Computability.decodePosNum, reduceCtorEq, ↓reduceIte] at ih ⊢
        rw [PosNum.cast_bit1, ih]
        split_ifs <;> simp [pow_succ] <;> ring

private lemma decodeNat_eq_natOf (l : List Bool) :
    Computability.decodeNat l = natOf (normBits l) := by
  cases l with
  | nil => rfl
  | cons b l =>
    have h := cast_decodePosNum (b :: l)
    have h1 : Computability.decodeNat (b :: l) =
        ((Computability.decodePosNum (b :: l) : PosNum) : ℕ) := by
      simp [Computability.decodeNat, Computability.decodeNum]
    rw [h1, h]
    unfold normBits
    obtain ⟨c, hc⟩ : ∃ c, (b :: l).getLast? = some c := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
    rw [hc]
    cases c
    · simp [natOf_append, pow_succ]
      ring
    · simp

private lemma canon_encodePosNum (p : PosNum) : Canon (Computability.encodePosNum p) := by
  induction p with
  | one => simp [Canon, Computability.encodePosNum]
  | bit0 p ih =>
    exact canon_cons_iff.mpr ⟨ih, fun h => absurd h (Computability.encodePosNum_nonempty p)⟩
  | bit1 p ih => exact canon_cons_iff.mpr ⟨ih, fun _ => rfl⟩

/-- The binary form `Computability.encodeNat n` of a natural number `n` is a canonical binary
word. -/
lemma canon_encodeNat (n : ℕ) : Canon (Computability.encodeNat n) := by
  unfold Computability.encodeNat Computability.encodeNum
  cases (n : Num) with
  | zero => exact canon_nil
  | pos p => exact canon_encodePosNum p

/-- The binary form `Computability.encodeNat n` of a natural number `n` writes the number `n`. -/
@[simp] lemma natOf_encodeNat (n : ℕ) : natOf (Computability.encodeNat n) = n := by
  have h := decodeNat_eq_natOf (Computability.encodeNat n)
  rwa [Computability.decode_encodeNat, (canon_encodeNat n).normBits_eq, eq_comm] at h

/-- A canonical binary word `l` is the binary form `Computability.encodeNat` of the number `natOf l`
that it writes. -/
lemma Canon.encodeNat_natOf {l : List Bool} (h : Canon l) : Computability.encodeNat (natOf l) = l :=
  (canon_encodeNat _).natOf_inj h (natOf_encodeNat _)

/-- For every binary word `l`, the binary form of the number that `Computability.decodeNat` reads
from `l` is the completion `normBits l`: the word `l`, followed by `true` if its last letter is
`false`. -/
lemma encodeNat_decodeNat (l : List Bool) :
    Computability.encodeNat (Computability.decodeNat l) = normBits l := by
  rw [decodeNat_eq_natOf]
  exact (canon_normBits l).encodeNat_natOf

/-- The binary form `Computability.encodeNat n` of a natural number `n` has at most `m` bits exactly
when `n < 2 ^ m`. -/
lemma length_encodeNat_le_iff {n m : ℕ} : (Computability.encodeNat n).length ≤ m ↔ n < 2 ^ m := by
  rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
  exact Nat.size_le

/-- The binary form `Computability.encodeNat n` of a natural number `n` is the empty word exactly
when `n = 0`. -/
lemma encodeNat_eq_nil {n : ℕ} : Computability.encodeNat n = [] ↔ n = 0 := by
  constructor
  · intro h
    have := natOf_encodeNat n
    rw [h] at this
    exact this.symm
  · rintro rfl
    rfl

private lemma length_decBits_le (l : List Bool) : (decBits l).length ≤ l.length := by
  induction l with
  | nil => simp [decBits]
  | cons b l ih =>
    cases b
    · simpa [decBits] using ih
    · simp only [decBits]
      split_ifs <;> simp

private lemma Canon.decBits {l : List Bool} (h : Canon l) (hl : l ≠ []) :
    Canon (decBits l) ∧ natOf (StackProgram.decBits l) + 1 = natOf l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons b l ih =>
    rw [canon_cons_iff] at h
    cases b with
    | true =>
      simp only [StackProgram.decBits]
      split_ifs with hl'
      · simp [hl', canon_nil]
      · refine ⟨canon_cons_iff.mpr ⟨h.1, fun h => absurd h hl'⟩, by simp; omega⟩
    | false =>
      have hl' : l ≠ [] := fun hl' => by simpa using h.2 hl'
      obtain ⟨h1, h2⟩ := ih h.1 hl'
      exact ⟨canon_cons_iff.mpr ⟨h1, fun _ => rfl⟩, by simp [StackProgram.decBits]; omega⟩

/-- The operation `decBits` on binary words takes the binary form of `n + 1` to the binary form of
`n`. -/
lemma decBits_encodeNat (n : ℕ) :
    decBits (Computability.encodeNat (n + 1)) = Computability.encodeNat n := by
  have hne : Computability.encodeNat (n + 1) ≠ [] := fun h => by simp [encodeNat_eq_nil] at h
  obtain ⟨h1, h2⟩ := (canon_encodeNat (n + 1)).decBits hne
  refine h1.natOf_inj (canon_encodeNat n) ?_
  rw [natOf_encodeNat] at h2 ⊢
  omega

/-! ### Updating stores -/

/-- The store `S` with the contents of the stack `k` replaced by `l`; the register, the other
stacks, the input head and the output are unchanged. -/
def Store.set (S : Store K σ x) (k : K) (l : List Bool) : Store K σ x :=
  { S with stk := Function.update S.stk k l }

/-- The store `S` with its register replaced by `r`; the stacks, the input head and the output are
unchanged. -/
def Store.setReg {σ : Type} {K : Type} {x : List Bool} (S : Store K σ x) (r : σ) : Store K σ x :=
  { S with reg := r }

/-- Replacing the contents of a stack does not change the register. -/
@[simp] lemma Store.set_reg (S : Store K σ x) (k : K) (l : List Bool) :
    (S.set k l).reg = S.reg := rfl

/-- Replacing the contents of a stack does not change the position of the input head. -/
@[simp] lemma Store.set_pos (S : Store K σ x) (k : K) (l : List Bool) :
    (S.set k l).pos = S.pos := rfl

/-- Replacing the contents of a stack does not change the output. -/
@[simp] lemma Store.set_out (S : Store K σ x) (k : K) (l : List Bool) :
    (S.set k l).out = S.out := rfl

/-- After the contents of the stack `k` have been replaced by `l`, the stack `j` holds `l` if
`j = k`, and what it held before otherwise. -/
@[simp] lemma Store.set_stk (S : Store K σ x) (k j : K) (l : List Bool) :
    (S.set k l).stk j = if j = k then l else S.stk j := by
  simp [Store.set, Function.update_apply]

omit [DecidableEq K] in
@[simp] private lemma Store.setReg_reg (S : Store K σ x) (r : σ) : (S.setReg r).reg = r := rfl

omit [DecidableEq K] in
@[simp] private lemma Store.setReg_pos (S : Store K σ x) (r : σ) : (S.setReg r).pos = S.pos := rfl

omit [DecidableEq K] in
@[simp] private lemma Store.setReg_out (S : Store K σ x) (r : σ) : (S.setReg r).out = S.out := rfl

omit [DecidableEq K] in
/-- Replacing the register does not change the stacks. -/
@[simp] lemma Store.setReg_stk (S : Store K σ x) (r : σ) : (S.setReg r).stk = S.stk := rfl

/-- If all stacks of a store have length at most `B`, this remains true after the contents of one of
them have been replaced by a word of length at most `B`. -/
lemma Store.Fits.set {S : Store K σ x} (h : S.Fits B) {k : K} {l : List Bool}
    (hl : l.length ≤ B) : (S.set k l).Fits B := by
  intro j
  rw [Store.set_stk]
  split_ifs
  · exact hl
  · exact h j

/-! ### Executions -/

omit [DecidableEq K] in
/-- If a program takes the store `S` to the store `T`, every stack staying of length at most `B`,
then the stacks of `S` and those of `T` have length at most `B`. -/
lemma Exec.fits {p : Prog K σ} {S T : Store K σ x} (h : Exec x B p S T) :
    S.Fits B ∧ T.Fits B := by
  induction h with
  | act h h' => exact ⟨h, h'⟩
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | iteT hS _ _ ih => exact ⟨hS, ih.2⟩
  | iteF hS _ _ ih => exact ⟨hS, ih.2⟩
  | loopF hS _ => exact ⟨hS, hS⟩
  | loopT hS _ _ _ _ ih₂ => exact ⟨hS, ih₂.2⟩

omit [DecidableEq K] in
/-- **Execution of an atomic action.** Let `f` choose an action from the register, the input symbol
and the stack tops, and let `T` be the store after the action that it chooses on `S`. If the stacks
of `S` and those of `T` have length at most `B`, the atomic program of `f` takes `S` to `T`, every
stack staying of length at most `B`. -/
lemma exec_act {f : σ → Option Bool → (K → Option Bool) → Act K σ} {S T : Store K σ x}
    (hS : S.Fits B) (hT : T.Fits B) (h : (S.eval f).run S = T) : Exec x B (.act f) S T := by
  subst h
  exact .act hS hT

omit [DecidableEq K] in
/-- An execution of a program from `S` to `T` is an execution from `S'` to `T'` if `S' = S` and
`T' = T`, with the same input word and the same bound for the stacks. -/
lemma Exec.congr {p : Prog K σ} {S S' T T' : Store K σ x} (h : Exec x B p S T) (hS : S' = S)
    (hT : T' = T) : Exec x B p S' T' := by
  subst hS hT
  exact h

omit [DecidableEq K] in
/-- **Execution of a loop.** Let `g 0, …, g m` be stores such that the test `c` holds on `g i` and
the program `p` takes `g i` to `g (i + 1)` for every `i < m`, while `c` fails on `g m`, whose stacks
have length at most `B`. Then the loop with the test `c` and the body `p` takes `g 0` to `g m`. All
these executions keep every stack of length at most `B`. -/
lemma exec_loop {c : σ → Option Bool → (K → Option Bool) → Bool} {p : Prog K σ}
    (g : ℕ → Store K σ x) (m : ℕ) (hm : (g m).Fits B) (hc : ∀ i < m, (g i).eval c = true)
    (hs : ∀ i < m, Exec x B p (g i) (g (i + 1))) (he : (g m).eval c = false) :
    Exec x B (.loop c p) (g 0) (g m) := by
  induction m generalizing g with
  | zero => exact .loopF hm he
  | succ m ih =>
    exact .loopT (hs 0 (by omega)).fits.1 (hc 0 (by omega)) (hs 0 (by omega))
      (ih (fun i => g (i + 1)) hm (fun i hi => hc (i + 1) (by omega))
        (fun i hi => hs (i + 1) (by omega)) he)

/-- The program that does nothing: one atomic action that keeps the register, the stacks and the
input head and writes nothing. -/
def skip : Prog K σ := .act fun r _ _ => ⟨r, fun _ => .keep, 0, none⟩

omit [DecidableEq K] in
/-- On a store `S` whose stacks have length at most `B`, the program `skip` ends in `S` itself,
every stack staying of length at most `B`. -/
lemma exec_skip {S : Store K σ x} (hS : S.Fits B) : Exec x B skip S S :=
  exec_act hS hS (Store.ext rfl rfl (moveInputPos_zero _) (List.append_nil _))

/-- The program that replaces the register by the value of `f` on the register, the input symbol and
the stack tops, in one atomic action. -/
def regP (f : σ → Option Bool → (K → Option Bool) → σ) : Prog K σ :=
  .act fun r i t => ⟨f r i t, fun _ => .keep, 0, none⟩

omit [DecidableEq K] in
/-- On a store `S` whose stacks have length at most `B`, the program `regP f` replaces the register
by the value of `f` on the register, the input symbol and the stack tops of `S` and changes nothing
else, every stack staying of length at most `B`. -/
lemma exec_regP {f : σ → Option Bool → (K → Option Bool) → σ} {S : Store K σ x}
    (hS : S.Fits B) : Exec x B (regP f) S (S.setReg (S.eval f)) :=
  exec_act hS hS (Store.ext rfl rfl (moveInputPos_zero _) (List.append_nil _))

/-- The program that pushes on the stack `a` the bit that `f` computes from the register, the input
symbol and the stack tops, in one atomic action. -/
def pushP (a : K) (f : σ → Option Bool → (K → Option Bool) → Bool) : Prog K σ :=
  .act fun r i t => ⟨r, fun k => if k = a then .push (f r i t) else .keep, 0, none⟩

/-- On a store `S` whose stacks have length at most `B` and whose stack `a` has length less than
`B`, the program `pushP a f` pushes on `a` the bit that `f` computes from the register, the input
symbol and the stack tops of `S` and changes nothing else, every stack staying of length at most
`B`. -/
lemma exec_pushP {a : K} {f : σ → Option Bool → (K → Option Bool) → Bool} {S : Store K σ x}
    (hS : S.Fits B) (h : (S.stk a).length + 1 ≤ B) :
    Exec x B (pushP a f) S (S.set a (S.eval f :: S.stk a)) := by
  refine exec_act hS (hS.set (by simpa using h))
    (Store.ext rfl (funext fun k => ?_) (moveInputPos_zero _) (List.append_nil _))
  by_cases hk : k = a
  · subst hk
    simp [Act.run, Store.eval]
  · simp [Act.run, Store.eval, hk]

/-- The program that removes the top of the stack `a`, if any, in one atomic action. -/
def popP (a : K) : Prog K σ :=
  .act fun r _ _ => ⟨r, fun k => if k = a then .pop else .keep, 0, none⟩

/-- On a store `S` whose stacks have length at most `B`, the program `popP a` removes the top of the
stack `a`, if any, and changes nothing else, every stack staying of length at most `B`. -/
lemma exec_popP {a : K} {S : Store K σ x} (hS : S.Fits B) :
    Exec x B (popP a) S (S.set a (S.stk a).tail) := by
  refine exec_act hS (hS.set (by have := hS a; simp; omega))
    (Store.ext rfl (funext fun k => ?_) (moveInputPos_zero _) (List.append_nil _))
  by_cases hk : k = a
  · subst hk
    simp [Act.run, Store.eval]
  · simp [Act.run, Store.eval, hk]

/-! ### Moving, copying and clearing stacks -/

/-- The program that moves the bits of the stack `a` one by one onto the stack `b` until `a` is
empty, which reverses their order. -/
def moveAll (a b : K) : Prog K σ :=
  .loop (fun _ _ t => (t a).isSome) <| .act fun r _ t =>
    ⟨r, fun k => if k = a then .pop else if k = b then (t a).elim .keep .push else .keep, 0, none⟩

/-- Let `a ≠ b` be stacks of a store `S` whose stacks have length at most `B`, the lengths of `a`
and `b` adding up to at most `B`. The program `moveAll a b` empties `a`, puts the reversal of its
contents on top of `b` and changes nothing else, every stack staying of length at most `B`. -/
lemma exec_moveAll {a b : K} (hab : a ≠ b) {S : Store K σ x} (hS : S.Fits B)
    (h : (S.stk a).length + (S.stk b).length ≤ B) :
    Exec x B (moveAll a b) S
      ((S.set b ((S.stk a).reverse ++ S.stk b)).set a []) := by
  obtain ⟨l, hl⟩ : ∃ l, S.stk a = l := ⟨_, rfl⟩
  induction l generalizing S with
  | nil =>
    have hT : (S.set b ((S.stk a).reverse ++ S.stk b)).set a [] = S := by
      refine Store.ext rfl (funext fun k => ?_) rfl rfl
      by_cases hka : k = a
      · subst hka; simp [hl]
      · by_cases hkb : k = b
        · subst hkb; simp [hka, hl]
        · simp [hka, hkb]
    rw [hT]
    exact .loopF hS (by simp [Store.eval, hl])
  | cons c l ih =>
    rw [hl] at h
    simp only [List.length_cons] at h
    have hS' : ((S.set b (c :: S.stk b)).set a l).Fits B :=
      (hS.set (by simp; omega)).set (by omega)
    have h1 := ih (S := (S.set b (c :: S.stk b)).set a l) hS'
      (by simp [hab.symm]; omega) (by simp)
    have hT : ((((S.set b (c :: S.stk b)).set a l).set b
        ((((S.set b (c :: S.stk b)).set a l).stk a).reverse ++
          ((S.set b (c :: S.stk b)).set a l).stk b)).set a []) =
        ((S.set b ((S.stk a).reverse ++ S.stk b)).set a []) := by
      refine Store.ext rfl (funext fun k => ?_) rfl rfl
      by_cases hka : k = a
      · subst hka; simp
      · by_cases hkb : k = b
        · subst hkb; simp [hka, hl]
        · simp [hka, hkb]
    rw [hT] at h1
    refine .loopT hS (by simp [Store.eval, hl]) (exec_act hS hS' ?_) h1
    refine Store.ext rfl (funext fun k => ?_) (moveInputPos_zero _) (List.append_nil _)
    by_cases hka : k = a
    · subst hka; simp [Act.run, Store.eval, hl]
    · by_cases hkb : k = b
      · subst hkb; simp [Act.run, Store.eval, hl, hka]
      · simp [Act.run, Store.eval, hka, hkb]

/- Moving a stack onto two others, which reverses it. -/
private def moveTwo (t a b : K) : Prog K σ :=
  .loop (fun _ _ s => (s t).isSome) <| .act fun r _ s =>
    ⟨r, fun k => if k = t then .pop else if k = a ∨ k = b then (s t).elim .keep .push else .keep,
      0, none⟩

private lemma exec_moveTwo {t a b : K} (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b) {S : Store K σ x}
    (hS : S.Fits B) (ha : (S.stk t).length + (S.stk a).length ≤ B)
    (hb : (S.stk t).length + (S.stk b).length ≤ B) :
    Exec x B (moveTwo t a b) S
      (((S.set a ((S.stk t).reverse ++ S.stk a)).set b ((S.stk t).reverse ++ S.stk b)).set
        t []) := by
  obtain ⟨l, hl⟩ : ∃ l, S.stk t = l := ⟨_, rfl⟩
  induction l generalizing S with
  | nil =>
    have hT : (((S.set a ((S.stk t).reverse ++ S.stk a)).set b
        ((S.stk t).reverse ++ S.stk b)).set t []) = S := by
      refine Store.ext rfl (funext fun k => ?_) rfl rfl
      by_cases hk : k = t
      · subst hk; simp [hl]
      · by_cases hkb : k = b
        · subst hkb; simp [hk, hl]
        · by_cases hka : k = a
          · subst hka; simp [hk, hkb, hl]
          · simp [hk, hka, hkb]
    rw [hT]
    exact .loopF hS (by simp [Store.eval, hl])
  | cons c l ih =>
    rw [hl] at ha hb
    simp only [List.length_cons] at ha hb
    set S' := ((S.set a (c :: S.stk a)).set b (c :: S.stk b)).set t l with hS'def
    have hS' : S'.Fits B :=
      ((hS.set (by simp; omega)).set (by simp; omega)).set (by omega)
    have hta' : S'.stk t = l := by simp [S']
    have haa' : S'.stk a = c :: S.stk a := by simp [S', hta.symm, hab]
    have hbb' : S'.stk b = c :: S.stk b := by simp [S', htb.symm]
    have h1 := ih (S := S') hS' (by rw [hta', haa']; simp; omega)
      (by rw [hta', hbb']; simp; omega) hta'
    have hT : (((S'.set a ((S'.stk t).reverse ++ S'.stk a)).set b
        ((S'.stk t).reverse ++ S'.stk b)).set t []) =
        (((S.set a ((S.stk t).reverse ++ S.stk a)).set b ((S.stk t).reverse ++ S.stk b)).set
          t []) := by
      rw [hta', haa', hbb', hl]
      refine Store.ext rfl (funext fun k => ?_) rfl rfl
      by_cases hk : k = t
      · subst hk; simp
      · by_cases hkb : k = b
        · subst hkb; simp [hk]
        · by_cases hka : k = a
          · subst hka; simp [hk, hkb]
          · simp [S', hk, hka, hkb]
    rw [hT] at h1
    refine .loopT hS (by simp [Store.eval, hl]) (exec_act hS hS' ?_) h1
    refine Store.ext rfl (funext fun k => ?_) (moveInputPos_zero _) (List.append_nil _)
    by_cases hk : k = t
    · subst hk; simp [Act.run, Store.eval, hl, S']
    · by_cases hkb : k = b
      · subst hkb; simp [Act.run, Store.eval, hl, hk, S']
      · by_cases hka : k = a
        · subst hka; simp [Act.run, Store.eval, hl, hk, hkb, S']
        · simp [Act.run, Store.eval, hk, hka, hkb, S']

/-- The program that copies the contents of the stack `a` on top of the stack `b`, with the help of
a stack `t` that must be empty at the start: it moves `a` to `t`, and then `t` to `a` and `b` at
once. -/
@[no_expose] def copyP (a t b : K) : Prog K σ := moveAll a t ;; moveTwo t a b

/-- Let `a`, `b` and `t` be three distinct stacks of a store `S` whose stacks have length at most
`B`, `t` being empty and the lengths of `a` and `b` adding up to at most `B`. The program
`copyP a t b` puts a copy of the contents of `a`, in the same order, on top of `b` and changes
nothing else, every stack staying of length at most `B`. -/
lemma exec_copyP {a t b : K} (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b) {S : Store K σ x}
    (hS : S.Fits B) (ht : S.stk t = []) (hb : (S.stk a).length + (S.stk b).length ≤ B) :
    Exec x B (copyP a t b) S (S.set b (S.stk a ++ S.stk b)) := by
  have h1 := exec_moveAll (σ := σ) hta.symm hS (by simpa [ht] using hS a)
  refine .seq h1 ?_
  have h2 := exec_moveTwo hta htb hab h1.fits.2 (by simpa [ht, hta] using hS a)
    (by simpa [ht, hta, htb.symm, hab.symm] using hb)
  convert h2 using 1
  refine Store.ext rfl (funext fun k => ?_) rfl rfl
  by_cases hk : k = t
  · subst hk; simp [htb, ht]
  · by_cases hkb : k = b
    · subst hkb; simp [hk, ht, hta, hab.symm]
    · by_cases hka : k = a
      · subst hka; simp [hk, hkb, ht, hta]
      · simp [hk, hka, hkb]

/-- The program that empties all stacks `k` with `P k = true` of a finite set of stacks: as long as
one of them is not empty, it removes the tops of all of them at once. -/
def clearAll [Fintype K] (P : K → Bool) : Prog K σ :=
  .loop (fun _ _ t => decide (∃ k, P k = true ∧ (t k).isSome = true)) <| .act fun r _ _ =>
    ⟨r, fun k => if P k then .pop else .keep, 0, none⟩

omit [DecidableEq K] in
/-- On a store `S` with finitely many stacks, all of length at most `B`, the program `clearAll P`
empties every stack `k` with `P k = true` and changes nothing else, every stack staying of length at
most `B`. -/
lemma exec_clearAll [Fintype K] {P : K → Bool} {S : Store K σ x} (hS : S.Fits B) :
    Exec x B (clearAll P) S { S with stk := fun k => if P k then [] else S.stk k } := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ k, P k = true → (S.stk k).length ≤ n := ⟨B, fun k _ => hS k⟩
  induction n generalizing S with
  | zero =>
    have hT : ({ S with stk := fun k => if P k then [] else S.stk k } : Store K σ x) = S := by
      refine Store.ext rfl (funext fun k => ?_) rfl rfl
      by_cases hk : P k = true
      · have h0 : S.stk k = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hn k hk))
        simp [hk, h0]
      · simp [hk]
    rw [hT]
    refine .loopF hS ?_
    simp only [Store.eval, decide_eq_false_iff_not, not_exists, not_and]
    intro k hk
    have := hn k hk
    simp only [Nat.le_zero, List.length_eq_zero_iff] at this
    simp [this]
  | succ n ih =>
    by_cases hc : ∃ k, P k = true ∧ ((S.stk k).head?).isSome = true
    · set S' : Store K σ x := { S with stk := fun k => if P k then (S.stk k).tail else S.stk k }
      have hS' : S'.Fits B := by
        intro k
        have := hS k
        simp only [S']
        split_ifs
        · simp; omega
        · exact this
      have h1 := ih (S := S') hS' (fun k hk => by have := hn k hk; simp [S', hk]; omega)
      have hT : ({ S' with stk := fun k => if P k then [] else S'.stk k } : Store K σ x) =
          { S with stk := fun k => if P k then [] else S.stk k } := by
        refine Store.ext rfl (funext fun k => ?_) rfl rfl
        by_cases hk : P k = true <;> simp [S', hk]
      rw [hT] at h1
      refine .loopT hS (by simpa [Store.eval] using hc) (exec_act hS hS' ?_) h1
      refine Store.ext rfl (funext fun k => ?_) (moveInputPos_zero _) (List.append_nil _)
      by_cases hk : P k = true <;> simp [Act.run, Store.eval, S', hk]
    · have hT : ({ S with stk := fun k => if P k then [] else S.stk k } : Store K σ x) = S := by
        refine Store.ext rfl (funext fun k => ?_) rfl rfl
        by_cases hk : P k = true
        · have : ¬ ((S.stk k).head?).isSome = true := fun h => hc ⟨k, hk, h⟩
          simp only [hk, ↓reduceIte]
          cases h : S.stk k with
          | nil => rfl
          | cons => simp [h] at this
        · simp [hk]
      rw [hT]
      exact .loopF hS (by simpa [Store.eval] using hc)

/-- The program that empties the stack `a`, one of finitely many stacks. -/
def clearP [Fintype K] (a : K) : Prog K σ := clearAll fun k => decide (k = a)

/-- On a store `S` with finitely many stacks, all of length at most `B`, the program `clearP a`
empties the stack `a` and changes nothing else, every stack staying of length at most `B`. -/
lemma exec_clearP [Fintype K] {a : K} {S : Store K σ x} (hS : S.Fits B) :
    Exec x B (clearP a) S (S.set a []) := by
  have h := exec_clearAll (P := fun k => decide (k = a)) hS
  have hT : ({ S with stk := fun k => if decide (k = a) = true then [] else S.stk k } :
      Store K σ x) = S.set a [] := Store.ext rfl (funext fun k => by simp) rfl rfl
  rwa [hT] at h

/-! ### The input head -/

/-- The symbol of the input word `x` at position `p` is a letter, and not blank, exactly when
`1 ≤ p ≤ |x|`. -/
lemma inputAt_isSome {p : Fin (x.length + 2)} :
    (inputAt x p).isSome = true ↔ 1 ≤ p.val ∧ p.val ≤ x.length := by
  unfold inputAt
  split_ifs with h
  · simp [h]
  · simp
    omega

/-- The symbol of the input word `x` at position `p`, where `0 ≤ p ≤ |x| + 1`, is blank exactly when
`p = 0` or `p = |x| + 1`. -/
lemma inputAt_eq_none {p : Fin (x.length + 2)} :
    inputAt x p = none ↔ p.val = 0 ∨ p.val = x.length + 1 := by
  rw [← Option.not_isSome_iff_eq_none, inputAt_isSome]
  have := p.isLt
  omega

/-- The symbol of the input word `x` at position `i + 1` is the letter of `x` with index `i`,
counted from `0`, and blank if there is none. -/
lemma inputAt_eq {p : Fin (x.length + 2)} {i : ℕ} (hp : p.val = i + 1) : inputAt x p = x[i]? := by
  unfold inputAt
  rw [ite_eq_right (by omega), hp, Nat.add_sub_cancel]

/-- A move to the left takes the input head from position `p` to position `p - 1`, and leaves it at
position `0` if `p = 0`. -/
lemma val_move_neg (p : Fin (x.length + 2)) : (moveInputPos p (-1)).val = p.val - 1 := by
  by_cases h : p = 0
  · subst h
    simp
  · exact congrArg Fin.val (moveInputPos_neg_of_ne_left p h)

/-- On an input word `x`, a move to the right takes the input head from position `p` to position
`p + 1`, and leaves it at position `|x| + 1` if `p = |x| + 1`. -/
lemma val_move_pos (p : Fin (x.length + 2)) :
    (moveInputPos p 1).val = if p.val = x.length + 1 then x.length + 1 else p.val + 1 := by
  split_ifs with h
  · have : p = ⟨x.length + 1, by omega⟩ := Fin.ext h
    rw [this]
    simp
  · exact congrArg Fin.val (moveInputPos_pos_of_ne_right p h)

/-- The store `S` with its input head at position `p`; the register, the stacks and the output are
unchanged. -/
def Store.setPos {σ : Type} {K : Type} {x : List Bool} (S : Store K σ x)
    (p : Fin (x.length + 2)) : Store K σ x := { S with pos := p }

omit [DecidableEq K] in
@[simp] private lemma Store.setPos_reg (S : Store K σ x) (p : Fin (x.length + 2)) :
    (S.setPos p).reg = S.reg := rfl

omit [DecidableEq K] in
/-- After the input head has been placed at position `p`, it is at position `p`. -/
@[simp] lemma Store.setPos_pos (S : Store K σ x) (p : Fin (x.length + 2)) :
    (S.setPos p).pos = p := rfl

omit [DecidableEq K] in
@[simp] private lemma Store.setPos_out (S : Store K σ x) (p : Fin (x.length + 2)) :
    (S.setPos p).out = S.out := rfl

omit [DecidableEq K] in
/-- Placing the input head at another position does not change the stacks. -/
@[simp] lemma Store.setPos_stk (S : Store K σ x) (p : Fin (x.length + 2)) :
    (S.setPos p).stk = S.stk := rfl

/-- The program that moves the input head once in the direction `d`, in one atomic action: to the
left for `-1`, to the right for `1`, and not at all for `0`. -/
def moveP (d : SignType) : Prog K σ := .act fun r _ _ => ⟨r, fun _ => .keep, d, none⟩

omit [DecidableEq K] in
/-- On a store `S` whose stacks have length at most `B`, the program `moveP d` moves the input head
once in the direction `d`, except that it stays where it is on an attempt to leave the positions
`0, …, |x| + 1` on the input word `x`, and changes nothing else, every stack staying of length at
most `B`. -/
lemma exec_moveP {d : SignType} {S : Store K σ x} (hS : S.Fits B) :
    Exec x B (moveP d) S (S.setPos (moveInputPos S.pos d)) :=
  exec_act hS hS (Store.ext rfl rfl rfl (List.append_nil _))

/-- The program that moves the input head to position `1`, where the first letter of a nonempty
input word is: one step to the left, then further to the left as long as the head is on a letter,
and then one step to the right. -/
def rewindP : Prog K σ := moveP (-1) ;; .loop (fun _ i _ => i.isSome) (moveP (-1)) ;; moveP 1

omit [DecidableEq K] in
/-- On a store `S` whose stacks have length at most `B`, the program `rewindP` moves the input head
from any position to position `1` and changes nothing else, every stack staying of length at most
`B`. -/
lemma exec_rewindP {S : Store K σ x} (hS : S.Fits B) : Exec x B rewindP S (S.setPos 1) := by
  refine .seq (exec_moveP hS) ?_
  have hp : (moveInputPos S.pos (-1)).val ≤ x.length := by
    rw [val_move_neg]
    omega
  generalize moveInputPos S.pos (-1) = p at hp
  have hloop : ∀ (n : ℕ) (p : Fin (x.length + 2)), p.val = n → n ≤ x.length →
      Exec x B (.loop (fun _ i _ => i.isSome) (moveP (-1))) (S.setPos p) (S.setPos 0) := by
    intro n
    induction n with
    | zero =>
      intro p hpn _
      obtain rfl : p = 0 := Fin.ext hpn
      exact .loopF hS (by simp [Store.eval, inputAt])
    | succ n ih =>
      intro p hpn hn
      refine .loopT hS ?_ (exec_moveP hS) (ih _ ?_ (by omega))
      · exact inputAt_isSome.mpr (by simp; omega)
      · rw [Store.setPos_pos, val_move_neg]
        omega
  refine .seq (hloop _ p rfl hp) ?_
  have h1 := exec_moveP (d := 1) (B := B) (S := S.setPos 0) hS
  have h2 : moveInputPos (S.setPos 0).pos 1 = 1 := by
    refine Fin.ext ?_
    rw [Store.setPos_pos, val_move_pos]
    simp
  rw [h2] at h1
  exact h1

/-! ### Binary words and blocks on stacks -/

/-- The program that moves the top of the stack `a`, if any, onto another stack `b`, in one atomic
action. -/
def moveOne (a b : K) : Prog K σ := .act fun r _ t =>
  ⟨r, fun k => if k = a then .pop else if k = b then (t a).elim .keep .push else .keep, 0, none⟩

/-- Let `a ≠ b` be stacks of a store `S` whose stacks have length at most `B`, `a` holding the
letter `c` on top of the word `l`, and `b` having length less than `B`. The program `moveOne a b`
pushes `c` on `b`, leaves `l` on `a` and changes nothing else, every stack staying of length at most
`B`. -/
lemma exec_moveOne {a b : K} (hab : a ≠ b) {S : Store K σ x} (hS : S.Fits B) {c : Bool}
    {l : List Bool} (hl : S.stk a = c :: l) (h : (S.stk b).length + 1 ≤ B) :
    Exec x B (moveOne a b) S ((S.set b (c :: S.stk b)).set a l) := by
  refine exec_act hS ((hS.set (by simpa using h)).set (by have := hS a; simp [hl] at this; omega))
    ?_
  refine Store.ext rfl (funext fun k => ?_) (moveInputPos_zero _) (List.append_nil _)
  by_cases hka : k = a
  · subst hka; simp [Act.run, Store.eval, hl]
  · by_cases hkb : k = b
    · subst hkb; simp [Act.run, Store.eval, hl, hka]
    · simp [Act.run, Store.eval, hka, hkb]

/-- The program that applies `decBits` to the binary word on the stack `a`, its least significant
bit on top, with the help of a stack `t` that must be empty at the start: the binary form of `n + 1`
becomes that of `n`. -/
def decP (a t : K) : Prog K σ :=
  .loop (fun _ _ s => decide (s a = some false)) (popP a ;; pushP t fun _ _ _ => true) ;;
  .ite (fun _ _ s => decide (s a = some true))
    (popP a ;; .ite (fun _ _ s => (s a).isNone) skip (pushP a fun _ _ _ => false)) skip ;;
  moveAll t a

/-- Let `a ≠ t` be stacks of a store `S` whose stacks have length at most `B`, `t` being empty. The
program `decP a t` replaces the contents `l` of `a`, a binary word with its least significant bit on
top, by `decBits l`, which is the binary form of `n` if `l` is that of `n + 1`, and changes nothing
else, every stack staying of length at most `B`. -/
lemma exec_decP {a t : K} (hat : a ≠ t) {S : Store K σ x} (hS : S.Fits B) (ht : S.stk t = []) :
    Exec x B (decP a t) S (S.set a (decBits (S.stk a))) := by
  have hloop : ∀ (l m : List Bool) (S : Store K σ x), S.Fits B → S.stk a = l → S.stk t = m →
      l.length + m.length ≤ B → ∃ rest i, l = List.replicate i false ++ rest ∧
        rest.head? ≠ some false ∧ Exec x B (.loop (fun _ _ s => decide (s a = some false))
          (popP a ;; pushP t fun _ _ _ => true)) S
          ((S.set a rest).set t (List.replicate i true ++ m)) := by
    intro l
    induction l with
    | nil =>
      intro m S hS hl hm _
      refine ⟨[], 0, rfl, by simp, ?_⟩
      have hT : ((S.set a []).set t (List.replicate 0 true ++ m)) = S := by
        refine Store.ext rfl (funext fun k => ?_) rfl rfl
        by_cases hkt : k = t
        · subst hkt; simp [hm]
        · by_cases hka : k = a
          · subst hka; simp [hkt, hl]
          · simp [hka, hkt]
      rw [hT]
      exact .loopF hS (by simp [Store.eval, hl])
    | cons b l ih =>
      intro m S hS hl hm hB
      simp only [List.length_cons] at hB
      cases b with
      | true =>
        refine ⟨true :: l, 0, rfl, by simp, ?_⟩
        have hT : ((S.set a (true :: l)).set t (List.replicate 0 true ++ m)) = S := by
          refine Store.ext rfl (funext fun k => ?_) rfl rfl
          by_cases hkt : k = t
          · subst hkt; simp [hm]
          · by_cases hka : k = a
            · subst hka; simp [hkt, hl]
            · simp [hka, hkt]
        rw [hT]
        exact .loopF hS (by simp [Store.eval, hl])
      | false =>
        have h1 := exec_popP (a := a) hS
        have h2 := exec_pushP (a := t) (f := fun _ _ _ => true) h1.fits.2
          (by simp [hat.symm, hm]; omega)
        obtain ⟨rest, i, hl', hr, h3⟩ := ih (true :: m) _ h2.fits.2 (by simp [hat, hl])
          (by simp [hat.symm, hm, Store.eval]) (by simp; omega)
        refine ⟨rest, i + 1, by simp [List.replicate_succ, hl'], hr, ?_⟩
        refine .loopT hS (by simp [Store.eval, hl]) (.seq h1 h2) ?_
        convert h3 using 1
        refine Store.ext rfl (funext fun k => ?_) rfl rfl
        by_cases hkt : k = t
        · subst hkt
          simp [List.replicate_succ', List.append_assoc]
        · by_cases hka : k = a
          · subst hka; simp [hkt]
          · simp [hka, hkt]
  obtain ⟨rest, i, hl, hr, h1⟩ := hloop (S.stk a) [] S hS rfl ht (by simpa using hS a)
  have hlen : (S.stk a).length = i + rest.length := by rw [hl]; simp
  have hBa := hS a
  have hdec : ∀ i, decBits (List.replicate i false ++ rest) =
      List.replicate i true ++ decBits rest := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => simp [List.replicate_succ, decBits, ih]
  refine .seq h1 ?_
  set S₁ := (S.set a rest).set t (List.replicate i true ++ []) with hS₁
  have hS₁a : S₁.stk a = rest := by simp [S₁, hat]
  have hS₁t : S₁.stk t = List.replicate i true := by simp [S₁]
  have hmid : Exec x B (.ite (fun _ _ s => decide (s a = some true))
      (popP a ;; .ite (fun _ _ s => (s a).isNone) skip (pushP a fun _ _ _ => false)) skip) S₁
      (S₁.set a (decBits rest)) := by
    cases rest with
    | nil =>
      have hT : S₁.set a (decBits []) = S₁ := by
        refine Store.ext rfl (funext fun k => ?_) rfl rfl
        by_cases hka : k = a
        · subst hka; simp [hS₁a, decBits]
        · simp [hka]
      rw [hT]
      exact .iteF h1.fits.2 (by simp [Store.eval, hS₁a]) (exec_skip h1.fits.2)
    | cons b l =>
      obtain rfl : b = true := by
        cases b
        · simp at hr
        · rfl
      refine .iteT h1.fits.2 (by simp [Store.eval, hS₁a]) ?_
      have h2 := exec_popP (a := a) h1.fits.2
      refine .seq h2 ?_
      cases l with
      | nil =>
        have hT : S₁.set a (S₁.stk a).tail = S₁.set a (decBits [true]) := by
          rw [hS₁a]; rfl
        rw [hT] at h2 ⊢
        exact .iteT h2.fits.2 (by simp [Store.eval, decBits]) (exec_skip h2.fits.2)
      | cons c l =>
        have h3 := exec_pushP (a := a) (f := fun _ _ _ => false) h2.fits.2
          (by simp [hS₁a]; simp at hlen; omega)
        refine .iteF h2.fits.2 (by simp [Store.eval, hS₁a]) ?_
        convert h3 using 1
        refine Store.ext rfl (funext fun k => ?_) rfl rfl
        by_cases hka : k = a
        · subst hka; simp [hS₁a, decBits, Store.eval]
        · simp [hka]
  refine .seq hmid ?_
  have h4 := exec_moveAll hat.symm hmid.fits.2 (by
    have := length_decBits_le rest
    simp [hat.symm, hS₁t]
    omega)
  convert h4 using 1
  refine Store.ext rfl (funext fun k => ?_) rfl rfl
  by_cases hkt : k = t
  · subst hkt; simp [hat.symm, ht]
  · by_cases hka : k = a
    · subst hka
      simp only [Store.set_stk, ↓reduceIte, hkt, hat.symm, hS₁t, List.reverse_replicate]
      rw [hl, hdec]
    · simp [hka, hkt, S₁]

/-- The program that reads one self-delimiting block from the top of the stack `d` and pushes the
letters of its word on the stack `a`, one after the other. The block of a word consists of its
letters, each one after `true`, and a final `false`. -/
def undelimP (d a : K) : Prog K σ :=
  .loop (fun _ _ s => decide (s d = some true)) (popP d ;; moveOne d a) ;; popP d

/-- Let `d ≠ a` be stacks of a store `S` whose stacks have length at most `B`, `d` holding the
self-delimiting block of a word `w` (its letters, each one after `true`, and a final `false`) on top
of a word `rest`, and the lengths of `a` and `w` adding up to at most `B`. The program
`undelimP d a` removes the block from `d`, puts the reversal of `w` on top of `a` and changes
nothing else, every stack staying of length at most `B`. -/
lemma exec_undelimP {d a : K} (hda : d ≠ a) {S : Store K σ x} (hS : S.Fits B) {w rest : List Bool}
    (hd : S.stk d = delimit w ++ rest) (h : (S.stk a).length + w.length ≤ B) :
    Exec x B (undelimP d a) S ((S.set a (w.reverse ++ S.stk a)).set d rest) := by
  induction w generalizing S with
  | nil =>
    have hd' : S.stk d = false :: rest := by rw [hd]; rfl
    refine .seq (.loopF hS (by simp [Store.eval, hd'])) ?_
    convert exec_popP (a := d) hS using 1
    refine Store.ext rfl (funext fun k => ?_) rfl rfl
    by_cases hkd : k = d
    · subst hkd; simp [hd']
    · by_cases hka : k = a
      · subst hka; simp [hkd]
      · simp [hka, hkd]
  | cons c w ih =>
    have hd' : S.stk d = true :: c :: (delimit w ++ rest) := by rw [hd]; rfl
    simp only [List.length_cons] at h
    have h1 := exec_popP (a := d) hS
    have h2 := exec_moveOne hda h1.fits.2 (c := c) (l := delimit w ++ rest) (by simp [hd'])
      (by simp [hda.symm]; omega)
    have h3 := ih h2.fits.2 (by simp) (by simp [hda.symm]; omega)
    have hT : ((((S.set d (S.stk d).tail).set a (c :: (S.set d (S.stk d).tail).stk a)).set d
        (delimit w ++ rest)).set a (w.reverse ++ (((S.set d (S.stk d).tail).set a
          (c :: (S.set d (S.stk d).tail).stk a)).set d (delimit w ++ rest)).stk a)).set d rest =
        (S.set a ((c :: w).reverse ++ S.stk a)).set d rest := by
      refine Store.ext rfl (funext fun k => ?_) rfl rfl
      by_cases hkd : k = d
      · subst hkd; simp
      · by_cases hka : k = a
        · subst hka; simp [hkd]
        · simp [hka, hkd]
    rw [hT] at h3
    cases h3 with
    | seq h4 h5 => exact .seq (.loopT hS (by simp [Store.eval, hd']) (.seq h1 h2) h4) h5

/-- The program that completes the binary word on the stack `a`, its last letter on top, to a
canonical one: it pushes `true` if the top is `false`, and does nothing otherwise. -/
def normP (a : K) : Prog K σ :=
  .ite (fun _ _ s => decide (s a = some false)) (pushP a fun _ _ _ => true) skip

/-- Let `S` be a store whose stacks have length at most `B`, the stack `a` holding the reversal of a
word `w` of length less than `B`. The program `normP a` replaces it by the reversal of the
completion `normBits w` (the word `w`, followed by `true` if its last letter is `false`) and changes
nothing else, every stack staying of length at most `B`. -/
lemma exec_normP {a : K} {S : Store K σ x} (hS : S.Fits B) {w : List Bool}
    (ha : S.stk a = w.reverse) (h : w.length + 1 ≤ B) :
    Exec x B (normP a) S (S.set a (normBits w).reverse) := by
  unfold normBits
  split_ifs with hw
  · have h1 := exec_pushP (a := a) (f := fun _ _ _ => true) hS (by simpa [ha] using h)
    refine .iteT hS (by simp [Store.eval, ha, hw]) ?_
    convert h1 using 2
    simp [ha, Store.eval]
  · have hT : S.set a w.reverse = S := by
      refine Store.ext rfl (funext fun k => ?_) rfl rfl
      by_cases hka : k = a
      · subst hka; simp [ha]
      · simp [hka]
    rw [hT]
    exact .iteF hS (by simp [Store.eval, ha, hw]) (exec_skip hS)

end Cslib.Turing.MultiTapeTM.StackProgram
