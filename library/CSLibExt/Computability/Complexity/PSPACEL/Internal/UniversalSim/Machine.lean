/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.Relabel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.PSPACEL.Internal.UniversalSim

open _root_.Turing Cslib.Turing.MultiTapeTM

-- ---------------------------------------------------------------------------
-- 1. Bit-level encodings for 1-work-tape machines over Fin (2 ^ b)
-- ---------------------------------------------------------------------------

def encSign : SignType → Bool × Bool
  | .neg => (false, true)
  | .zero => (false, false)
  | .pos => (true, false)

def decSign (b1 b2 : Bool) : SignType :=
  if b1 then .pos else if b2 then .neg else .zero

lemma decSign_encSign (s : SignType) : decSign (encSign s).1 (encSign s).2 = s := by
  cases s <;> rfl

def encOptBool : Option Bool → Bool × Bool
  | none => (false, false)
  | some false => (true, false)
  | some true => (true, true)

def decOptBool (b1 b2 : Bool) : Option Bool :=
  if b1 then some b2 else none

lemma decOptBool_encOptBool (o : Option Bool) :
    decOptBool (encOptBool o).1 (encOptBool o).2 = o := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

def symIdx : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

def idxSym : Fin 3 → Option Bool
  | ⟨0, _⟩ => none
  | ⟨1, _⟩ => some false
  | ⟨2, _⟩ => some true

lemma idxSym_symIdx (o : Option Bool) : idxSym (symIdx o) = o := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

def bitsOfNat : ℕ → ℕ → List Bool
  | 0, _ => []
  | b + 1, n => (n % 2 == 1) :: bitsOfNat b (n / 2)

def natOfBits : List Bool → ℕ
  | [] => 0
  | bit :: bs => (if bit then 1 else 0) + 2 * natOfBits bs

lemma length_bitsOfNat (b n : ℕ) : (bitsOfNat b n).length = b := by
  induction b generalizing n with
  | zero => rfl
  | succ b ih => simp [bitsOfNat, ih]

lemma natOfBits_lt (bs : List Bool) : natOfBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [natOfBits]
  | cons bit bs ih =>
    simp only [natOfBits, List.length_cons, pow_succ']
    cases bit <;> simp <;> omega

lemma natOfBits_bitsOfNat (b n : ℕ) (hn : n < 2 ^ b) : natOfBits (bitsOfNat b n) = n := by
  induction b generalizing n with
  | zero => simp at hn; simp [bitsOfNat, natOfBits, hn]
  | succ b ih =>
    have hdiv : n / 2 < 2 ^ b := by rw [pow_succ'] at hn; omega
    simp only [bitsOfNat, natOfBits, ih (n / 2) hdiv]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

lemma bitsOfNat_natOfBits (bs : List Bool) : bitsOfNat bs.length (natOfBits bs) = bs := by
  induction bs with
  | nil => rfl
  | cons bit bs ih =>
    simp only [List.length_cons, bitsOfNat, natOfBits]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      have hm : 2 * natOfBits bs % 2 = 0 := by omega
      have hd : 2 * natOfBits bs / 2 = natOfBits bs := by omega
      simp [hm, hd, ih]
    · simp only [↓reduceIte]
      have hm : (1 + 2 * natOfBits bs) % 2 = 1 := by omega
      have hd : (1 + 2 * natOfBits bs) / 2 = natOfBits bs := by omega
      simp [hm, hd, ih]

lemma bitsOfNat_zero (b : ℕ) : bitsOfNat b 0 = List.replicate b false := by
  induction b with
  | zero => rfl
  | succ b ih => simp [bitsOfNat, List.replicate_succ, ih]

def applyWrite (old : Option Bool) (w : Option (Option Bool)) : Option Bool :=
  match w with
  | none => old
  | some s => s

noncomputable def encodeEntry {b : ℕ} (tm : MultiTapeTM 1 Bool (Fin (2 ^ b)))
    (q : Fin (2 ^ b)) (a w : Option Bool) : List Bool :=
  let act := tm.tr q a (fun _ => w)
  let im := encSign act.inputTape
  let ww := encOptBool (applyWrite w (act.workTapes 0).1)
  let wm := encSign (act.workTapes 0).2
  let ob := encOptBool act.output
  let cont := act.state.isSome
  let qnext := act.state.elim 0 Fin.val
  [im.1, im.2, ww.1, ww.2, wm.1, wm.2, ob.1, ob.2, cont] ++ bitsOfNat b qnext

lemma length_encodeEntry {b : ℕ} (tm : MultiTapeTM 1 Bool (Fin (2 ^ b)))
    (q : Fin (2 ^ b)) (a w : Option Bool) :
    (encodeEntry tm q a w).length = 9 + b := by
  simp [encodeEntry, length_bitsOfNat]; omega

noncomputable def encodeRow {b : ℕ} (tm : MultiTapeTM 1 Bool (Fin (2 ^ b)))
    (q : Fin (2 ^ b)) : List Bool :=
  (List.finRange 9).flatMap fun off =>
    encodeEntry tm q (idxSym ⟨off.val / 3, by omega⟩)
      (idxSym ⟨off.val % 3, Nat.mod_lt _ (by decide)⟩)

lemma length_encodeRow {b : ℕ} (tm : MultiTapeTM 1 Bool (Fin (2 ^ b))) (q : Fin (2 ^ b)) :
    (encodeRow tm q).length = 9 * (9 + b) := by
  unfold encodeRow
  rw [List.length_flatMap]
  have hmap : ((List.finRange 9).map fun off : Fin 9 =>
      (encodeEntry tm q (idxSym ⟨off.val / 3, by omega⟩)
        (idxSym ⟨off.val % 3, Nat.mod_lt _ (by decide)⟩)).length) = List.replicate 9 (9 + b) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp [length_encodeEntry]
  rw [hmap, List.sum_replicate, smul_eq_mul]

noncomputable def encodeTable {b : ℕ} (tm : MultiTapeTM 1 Bool (Fin (2 ^ b))) : List Bool :=
  (List.finRange (2 ^ b)).flatMap (encodeRow tm)

noncomputable def encodeMachine (b : ℕ) (tm : MultiTapeTM 1 Bool (Fin (2 ^ b))) : List Bool :=
  List.replicate b true ++ false :: encodeTable tm

lemma encodeTable_getElem_entry {b : ℕ} (tm : MultiTapeTM 1 Bool (Fin (2 ^ b)))
    (q : Fin (2 ^ b)) (a w : Option Bool) (pad : List Bool) (j : ℕ) (hj : j < 9 + b) :
    (encodeMachine b tm ++ pad)[(b + 1) + q.val * (9 * (9 + b)) +
      (3 * (symIdx a).val + (symIdx w).val) * (9 + b) + j]? =
      some ((encodeEntry tm q a w)[j]'(by rw [length_encodeEntry]; exact hj)) := by
  have hrow_split : ∀ (r : Fin (2 ^ b)),
      ∃ pre suf, encodeTable tm = pre ++ encodeRow tm r ++ suf ∧
        pre.length = r.val * (9 * (9 + b)) := by
    intro r
    have hsp := List.take_append_drop r.val (List.finRange (2 ^ b))
    have hdrop : (List.finRange (2 ^ b)).drop r.val =
        r :: (List.finRange (2 ^ b)).drop (r.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [r.isLt])]
      simp
    refine ⟨((List.finRange (2 ^ b)).take r.val).flatMap (encodeRow tm),
      ((List.finRange (2 ^ b)).drop (r.val + 1)).flatMap (encodeRow tm), ?_, ?_⟩
    · unfold encodeTable
      conv_lhs => rw [← hsp, hdrop]
      simp [List.flatMap_append, List.append_assoc]
    · rw [List.length_flatMap]
      have hlen : (((List.finRange (2 ^ b)).take r.val).map fun x => (encodeRow tm x).length) =
          List.replicate r.val (9 * (9 + b)) := by
        apply List.ext_getElem
        · simp
        · intro i hi _; simp [length_encodeRow]
      rw [hlen, List.sum_replicate, smul_eq_mul]
  have hoff_lt : 3 * (symIdx a).val + (symIdx w).val < 9 := by
    have := (symIdx a).isLt; have := (symIdx w).isLt; omega
  let off : Fin 9 := ⟨3 * (symIdx a).val + (symIdx w).val, hoff_lt⟩
  have hent_split : ∃ pre suf, encodeRow tm q = pre ++ encodeEntry tm q a w ++ suf ∧
      pre.length = off.val * (9 + b) := by
    have hsp := List.take_append_drop off.val (List.finRange 9)
    have hdrop : (List.finRange 9).drop off.val = off :: (List.finRange 9).drop (off.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [off.isLt])]
      simp
    have hdiv : (⟨off.val / 3, by omega⟩ : Fin 3) = symIdx a := by
      apply Fin.ext; simp only [off]; have := (symIdx w).isLt; omega
    have hmod : (⟨off.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = symIdx w := by
      apply Fin.ext; simp only [off]; have := (symIdx w).isLt; omega
    refine ⟨((List.finRange 9).take off.val).flatMap (fun o => encodeEntry tm q
        (idxSym ⟨o.val / 3, by omega⟩) (idxSym ⟨o.val % 3, Nat.mod_lt _ (by decide)⟩)),
      ((List.finRange 9).drop (off.val + 1)).flatMap (fun o => encodeEntry tm q
        (idxSym ⟨o.val / 3, by omega⟩) (idxSym ⟨o.val % 3, Nat.mod_lt _ (by decide)⟩)), ?_, ?_⟩
    · unfold encodeRow
      conv_lhs => rw [← hsp, hdrop]
      simp only [List.flatMap_append, List.flatMap_cons, hdiv, hmod, idxSym_symIdx,
        List.append_assoc]
    · rw [List.length_flatMap]
      have hlen : (((List.finRange 9).take off.val).map fun o =>
          (encodeEntry tm q (idxSym ⟨o.val / 3, by omega⟩)
            (idxSym ⟨o.val % 3, Nat.mod_lt _ (by decide)⟩)).length) =
          List.replicate off.val (9 + b) := by
        apply List.ext_getElem
        · simp
        · intro i hi _
          rw [List.getElem_map, List.getElem_replicate]
          exact length_encodeEntry _ _ _ _
      rw [hlen, List.sum_replicate, smul_eq_mul]
  obtain ⟨pre1, suf1, htab, hpre1⟩ := hrow_split q
  obtain ⟨pre2, suf2, hrow, hpre2⟩ := hent_split
  have hfull : encodeMachine b tm ++ pad =
      ((List.replicate b true ++ [false]) ++ pre1 ++ pre2) ++
        encodeEntry tm q a w ++ (suf2 ++ suf1 ++ pad) := by
    simp only [encodeMachine, htab, hrow, List.cons_append, List.nil_append, List.append_assoc]
  rw [hfull]
  set P := (List.replicate b true ++ [false]) ++ pre1 ++ pre2
  have hP : P.length = (b + 1) + q.val * (9 * (9 + b)) + off.val * (9 + b) := by
    simp only [P, List.length_append, List.length_replicate, List.length_singleton, hpre1, hpre2]
  have hidx : (b + 1) + q.val * (9 * (9 + b)) +
      (3 * (symIdx a).val + (symIdx w).val) * (9 + b) + j = P.length + j := by rw [hP]
  rw [hidx, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [length_encodeEntry]; exact hj),
    List.getElem?_eq_getElem (by rw [length_encodeEntry]; exact hj)]

-- ---------------------------------------------------------------------------
-- 2. Output-class tracker and universal 6-tape machine
-- ---------------------------------------------------------------------------

inductive OutState
  | empty
  | accepted
  | other
deriving DecidableEq

def stepOut (st : OutState) (bit : Option Bool) : OutState :=
  match st, bit with
  | s, none => s
  | .empty, some true => .accepted
  | _, some _ => .other

def outOfList : List Bool → OutState
  | [] => .empty
  | [true] => .accepted
  | _ => .other

lemma stepOut_outOfList (l : List Bool) (bit : Option Bool) :
    stepOut (outOfList l) bit = outOfList (l ++ bit.toList) := by
  cases bit with
  | none => simp [stepOut]
  | some b =>
    cases l with
    | nil => cases b <;> rfl
    | cons h t => cases h <;> cases t <;> simp [stepOut, outOfList]

inductive UState
  | initStart
  | initR
  | initBack1
  | initL
  | initBack2
  | parseB (seenOne : Bool)
  | parseRew
  | simStart (o : OutState)
  | copyState (o : OutState) (off : Fin 9)
  | copyRew (o : OutState) (off : Fin 9)
  | skipHdr (o : OutState) (off : Fin 9)
  | decIdx (o : OutState) (off : Fin 9)
  | decRewHit (o : OutState) (off : Fin 9)
  | decRewZero (o : OutState) (off : Fin 9)
  | skipEntries (o : OutState) (off : Fin 9) (mode : Bool) (rem : Fin 10)
  | skipFixed (o : OutState) (off : Fin 9) (mode : Bool) (rem : Fin 9) (f : Fin 10)
  | skipB (o : OutState) (off : Fin 9) (mode : Bool) (rem : Fin 9)
  | skipBRew (o : OutState) (off : Fin 9) (mode : Bool) (rem : Fin 9)
  | readEntry (o : OutState) (j : Fin 10) (bits : Fin 9 → Bool)
  | loadState (o : OutState) (im : SignType) (ww : Option Bool) (wm : SignType)
  | loadRew (o : OutState) (im : SignType) (ww : Option Bool) (wm : SignType)
  | rewCode (o : OutState) (im : SignType) (ww : Option Bool) (wm : SignType)
  | tickClk (o : OutState)
  | tickRew (o : OutState)

instance instFiniteOutState : Finite OutState :=
  Finite.of_injective (fun s : OutState =>
    match s with | .empty => (0 : Fin 3) | .accepted => 1 | .other => 2)
    (by intro a b h; cases a <;> cases b <;> simp at h ⊢)

instance instFiniteUState : Finite UState := by
  have : Finite SignType := Finite.of_injective (fun s : SignType =>
    match s with | .neg => (0 : Fin 3) | .zero => 1 | .pos => 2)
    (by intro a b h; cases a <;> cases b <;> simp at h ⊢)
  let enc : UState → Fin 24 × Bool × OutState × Fin 9 × Fin 10 × Fin 10 ×
      (Fin 9 → Bool) × SignType × Option Bool × SignType
    | .initStart => (0, false, .empty, 0, 0, 0, fun _ => false, 0, none, 0)
    | .initR => (1, false, .empty, 0, 0, 0, fun _ => false, 0, none, 0)
    | .initBack1 => (2, false, .empty, 0, 0, 0, fun _ => false, 0, none, 0)
    | .initL => (3, false, .empty, 0, 0, 0, fun _ => false, 0, none, 0)
    | .initBack2 => (4, false, .empty, 0, 0, 0, fun _ => false, 0, none, 0)
    | .parseB s => (5, s, .empty, 0, 0, 0, fun _ => false, 0, none, 0)
    | .parseRew => (6, false, .empty, 0, 0, 0, fun _ => false, 0, none, 0)
    | .simStart o => (7, false, o, 0, 0, 0, fun _ => false, 0, none, 0)
    | .copyState o off => (8, false, o, off, 0, 0, fun _ => false, 0, none, 0)
    | .copyRew o off => (9, false, o, off, 0, 0, fun _ => false, 0, none, 0)
    | .skipHdr o off => (10, false, o, off, 0, 0, fun _ => false, 0, none, 0)
    | .decIdx o off => (11, false, o, off, 0, 0, fun _ => false, 0, none, 0)
    | .decRewHit o off => (12, false, o, off, 0, 0, fun _ => false, 0, none, 0)
    | .decRewZero o off => (13, false, o, off, 0, 0, fun _ => false, 0, none, 0)
    | .skipEntries o off m r => (14, m, o, off, r, 0, fun _ => false, 0, none, 0)
    | .skipFixed o off m r f => (15, m, o, off, r.castSucc, f, fun _ => false, 0, none, 0)
    | .skipB o off m r => (16, m, o, off, r.castSucc, 0, fun _ => false, 0, none, 0)
    | .skipBRew o off m r => (17, m, o, off, r.castSucc, 0, fun _ => false, 0, none, 0)
    | .readEntry o j bs => (18, false, o, 0, j, 0, bs, 0, none, 0)
    | .loadState o im ww wm => (19, false, o, 0, 0, 0, fun _ => false, im, ww, wm)
    | .loadRew o im ww wm => (20, false, o, 0, 0, 0, fun _ => false, im, ww, wm)
    | .rewCode o im ww wm => (21, false, o, 0, 0, 0, fun _ => false, im, ww, wm)
    | .tickClk o => (22, false, o, 0, 0, 0, fun _ => false, 0, none, 0)
    | .tickRew o => (23, false, o, 0, 0, 0, fun _ => false, 0, none, 0)
  exact Finite.of_injective enc fun a b h => by
    cases a <;> cases b <;>
      simp only [enc, Prod.mk.injEq, Fin.castSucc_inj, Fin.reduceEq, false_and] at h
    all_goals simp_all

abbrev WM := Option (Option Bool) × SignType

def uAct (q : Option UState) (dm : SignType := 0)
    (t0 : WM := (none, 0)) (t1 : WM := (none, 0)) (t2 : WM := (none, 0))
    (t3 : WM := (none, 0)) (t4 : WM := (none, 0)) (t5 : WM := (none, 0))
    (out : Option Bool := none) : Action 6 Bool UState :=
  ⟨dm, fun i => match i with
    | ⟨0, _⟩ => t0 | ⟨1, _⟩ => t1 | ⟨2, _⟩ => t2
    | ⟨3, _⟩ => t3 | ⟨4, _⟩ => t4 | ⟨5, _⟩ => t5, out, q⟩

def abortAct : Action 6 Bool UState := uAct none (out := some false)

def uTr (s : UState) (inp : Option Bool) (w : Fin 6 → Option Bool) :
    Action 6 Bool UState :=
  match s with
  | .initStart =>
    match inp with
    | none => abortAct
    | some _ => uAct (some .initR) (t0 := (some (some false), 0)) (t1 := (some (some false), 0))
  | .initR =>
    match inp with
    | some b =>
      uAct (some .initR) (dm := 1)
        (t0 := (some (some false), 1)) (t1 := (some (some false), 1))
        (t2 := (some (some b), 1)) (t5 := (some (some false), 1))
    | none =>
      uAct (some .initBack1) (dm := -1)
        (t0 := (some (some false), -1)) (t1 := (some (some false), -1))
        (t2 := (none, -1)) (t5 := (none, -1))
  | .initBack1 =>
    match inp with
    | some _ =>
      uAct (some .initBack1) (dm := -1) (t0 := (none, -1)) (t1 := (none, -1))
        (t2 := (none, -1)) (t5 := (none, -1))
    | none =>
      uAct (some .initL) (dm := 1) (t0 := (none, 1)) (t1 := (none, 1))
        (t2 := (none, 1)) (t5 := (none, 1))
  | .initL =>
    match inp with
    | some _ =>
      uAct (some .initL) (dm := 1)
        (t0 := (some (some false), -1)) (t1 := (some (some false), -1))
    | none =>
      uAct (some .initBack2) (dm := -1)
        (t0 := (some (some false), 1)) (t1 := (some (some false), 1))
  | .initBack2 =>
    match inp with
    | some _ =>
      uAct (some .initBack2) (dm := -1) (t0 := (none, 1)) (t1 := (none, 1))
    | none =>
      uAct (some (.parseB false)) (dm := 1) (t0 := (none, -1)) (t1 := (none, -1))
  | .parseB seen =>
    match w 2 with
    | some true =>
      uAct (some (.parseB true)) (t2 := (none, 1))
        (t3 := (some (some false), 1)) (t4 := (some (some false), 1))
    | some false =>
      if seen then
        uAct (some .parseRew) (t2 := (none, -1)) (t3 := (none, -1)) (t4 := (none, -1))
      else abortAct
    | none => abortAct
  | .parseRew =>
    match w 3 with
    | some _ => uAct (some .parseRew) (t2 := (none, -1)) (t3 := (none, -1)) (t4 := (none, -1))
    | none => uAct (some (.simStart .empty)) (t2 := (none, 1)) (t3 := (none, 1)) (t4 := (none, 1))
  | .simStart o =>
    match w 0 with
    | none => abortAct
    | some d =>
      let ws := decOptBool d ((w 1).getD false)
      let off : Fin 9 := ⟨3 * (symIdx inp).val + (symIdx ws).val,
        by have := (symIdx inp).isLt; have := (symIdx ws).isLt; omega⟩
      uAct (some (.copyState o off))
  | .copyState o off =>
    match w 3, w 4 with
    | some bit, some _ =>
      uAct (some (.copyState o off)) (t3 := (none, 1)) (t4 := (some (some bit), 1))
    | _, _ => uAct (some (.copyRew o off)) (t3 := (none, -1)) (t4 := (none, -1))
  | .copyRew o off =>
    match w 3, w 4 with
    | some _, some _ => uAct (some (.copyRew o off)) (t3 := (none, -1)) (t4 := (none, -1))
    | _, _ => uAct (some (.skipHdr o off)) (t3 := (none, 1)) (t4 := (none, 1))
  | .skipHdr o off =>
    match w 2 with
    | some true => uAct (some (.skipHdr o off)) (t2 := (none, 1))
    | some false => uAct (some (.decIdx o off)) (t2 := (none, 1))
    | none => abortAct
  | .decIdx o off =>
    match w 4 with
    | some false => uAct (some (.decIdx o off)) (t4 := (some (some true), 1))
    | some true => uAct (some (.decRewHit o off)) (t4 := (some (some false), -1))
    | none => uAct (some (.decRewZero o off)) (t4 := (none, -1))
  | .decRewHit o off =>
    match w 4 with
    | some _ => uAct (some (.decRewHit o off)) (t4 := (none, -1))
    | none => uAct (some (.skipEntries o off true 9)) (t4 := (none, 1))
  | .decRewZero o off =>
    match w 4 with
    | some _ => uAct (some (.decRewZero o off)) (t4 := (some (some false), -1))
    | none => uAct (some (.skipEntries o off false off.castSucc)) (t4 := (none, 1))
  | .skipEntries o off mode rem =>
    if h : 0 < rem.val then
      uAct (some (.skipFixed o off mode ⟨rem.val - 1, by omega⟩ 9))
    else if mode then
      uAct (some (.decIdx o off))
    else
      uAct (some (.readEntry o 0 (fun _ => false)))
  | .skipFixed o off mode rem f =>
    if h : 0 < f.val then
      match w 2 with
      | some _ => uAct (some (.skipFixed o off mode rem ⟨f.val - 1, by omega⟩)) (t2 := (none, 1))
      | none => abortAct
    else
      uAct (some (.skipB o off mode rem))
  | .skipB o off mode rem =>
    match w 3 with
    | some _ =>
      match w 2 with
      | some _ => uAct (some (.skipB o off mode rem)) (t2 := (none, 1)) (t3 := (none, 1))
      | none => abortAct
    | none => uAct (some (.skipBRew o off mode rem)) (t3 := (none, -1))
  | .skipBRew o off mode rem =>
    match w 3 with
    | some _ => uAct (some (.skipBRew o off mode rem)) (t3 := (none, -1))
    | none => uAct (some (.skipEntries o off mode rem.castSucc)) (t3 := (none, 1))
  | .readEntry o j bits =>
    if h : j.val < 9 then
      match w 2 with
      | some bit =>
        uAct (some (.readEntry o ⟨j.val + 1, by omega⟩ (Function.update bits ⟨j.val, h⟩ bit)))
          (t2 := (none, 1))
      | none => abortAct
    else
      let im := decSign (bits 0) (bits 1)
      let ww := decOptBool (bits 2) (bits 3)
      let wm := decSign (bits 4) (bits 5)
      let ob := decOptBool (bits 6) (bits 7)
      let o' := stepOut o ob
      if bits 8 then
        uAct (some (.loadState o' im ww wm))
      else
        uAct none (out := some (decide (o' ≠ .accepted)))
  | .loadState o im ww wm =>
    match w 3 with
    | some _ =>
      match w 2 with
      | some bit =>
        uAct (some (.loadState o im ww wm)) (t2 := (none, 1)) (t3 := (some (some bit), 1))
      | none => abortAct
    | none => uAct (some (.loadRew o im ww wm)) (t3 := (none, -1))
  | .loadRew o im ww wm =>
    match w 3 with
    | some _ => uAct (some (.loadRew o im ww wm)) (t3 := (none, -1))
    | none => uAct (some (.rewCode o im ww wm)) (t2 := (none, -1)) (t3 := (none, 1))
  | .rewCode o im ww wm =>
    match w 2 with
    | some _ => uAct (some (.rewCode o im ww wm)) (t2 := (none, -1))
    | none =>
      let ew := encOptBool ww
      uAct (some (.tickClk o)) (dm := im)
        (t0 := (some (some ew.1), wm)) (t1 := (some (some ew.2), wm)) (t2 := (none, 1))
  | .tickClk o =>
    match w 5 with
    | some true => uAct (some (.tickClk o)) (t5 := (some (some false), 1))
    | some false => uAct (some (.tickRew o)) (t5 := (some (some true), -1))
    | none => abortAct
  | .tickRew o =>
    match w 5 with
    | some _ => uAct (some (.tickRew o)) (t5 := (none, -1))
    | none => uAct (some (.simStart o)) (t5 := (none, 1))

def univTM : MultiTapeTM 6 Bool UState :=
  MultiTapeTM.ofTr .initStart uTr

-- ---------------------------------------------------------------------------
-- 3. Static space invariant (independent of the simulation correctness proof)
-- ---------------------------------------------------------------------------

private structure InBounds {x : List Bool} (c : Cfg 6 Bool UState x) : Prop where
  supp0 : ∀ z, z < -(x.length : ℤ) ∨ (x.length : ℤ) < z →
    c.workTapes 0 z = none ∧ c.workTapes 1 z = none
  supp2 : ∀ z, z < 0 ∨ (x.length : ℤ) ≤ z → c.workTapes 2 z = none
  supp3 : ∀ z, z < 0 ∨ (x.length : ℤ) ≤ z → c.workTapes 3 z = none
  supp4 : ∀ z, z < 0 ∨ (x.length : ℤ) ≤ z → c.workTapes 4 z = none
  supp5 : ∀ z, z < 0 ∨ (x.length : ℤ) ≤ z → c.workTapes 5 z = none
  pos01 : -(x.length : ℤ) - 1 ≤ c.workTapePos 0 ∧ c.workTapePos 0 ≤ (x.length : ℤ) + 1 ∧
    c.workTapePos 1 = c.workTapePos 0
  pos2 : -1 ≤ c.workTapePos 2 ∧ c.workTapePos 2 ≤ x.length
  pos3 : -1 ≤ c.workTapePos 3 ∧ c.workTapePos 3 ≤ x.length
  pos4 : -1 ≤ c.workTapePos 4 ∧ c.workTapePos 4 ≤ x.length
  pos5 : -1 ≤ c.workTapePos 5 ∧ c.workTapePos 5 ≤ x.length
  phase : match c.state with
    | some .initStart => c.inputPos.val = 1 ∧ c.workTapePos 0 = 0 ∧ c.workTapePos 2 = 0 ∧
        c.workTapePos 3 = 0 ∧ c.workTapePos 4 = 0 ∧ c.workTapePos 5 = 0
    | some .initR => 1 ≤ c.inputPos.val ∧ 1 ≤ x.length ∧
        c.workTapePos 0 = (c.inputPos.val : ℤ) - 1 ∧
        c.workTapePos 2 = (c.inputPos.val : ℤ) - 1 ∧
        c.workTapePos 3 = 0 ∧ c.workTapePos 4 = 0 ∧
        c.workTapePos 5 = (c.inputPos.val : ℤ) - 1
    | some .initBack1 => c.inputPos.val ≤ x.length ∧ 1 ≤ x.length ∧
        c.workTapePos 0 = (c.inputPos.val : ℤ) - 1 ∧
        c.workTapePos 2 = (c.inputPos.val : ℤ) - 1 ∧
        c.workTapePos 3 = 0 ∧ c.workTapePos 4 = 0 ∧
        c.workTapePos 5 = (c.inputPos.val : ℤ) - 1
    | some .initL => 1 ≤ c.inputPos.val ∧ 1 ≤ x.length ∧
        c.workTapePos 0 = -((c.inputPos.val : ℤ) - 1) ∧ c.workTapePos 2 = 0 ∧
        c.workTapePos 3 = 0 ∧ c.workTapePos 4 = 0 ∧ c.workTapePos 5 = 0
    | some .initBack2 => c.inputPos.val ≤ x.length ∧ 1 ≤ x.length ∧
        c.workTapePos 0 = -((c.inputPos.val : ℤ) - 1) ∧ c.workTapePos 2 = 0 ∧
        c.workTapePos 3 = 0 ∧ c.workTapePos 4 = 0 ∧ c.workTapePos 5 = 0
    | some (.parseB _) => c.workTapePos 3 = c.workTapePos 2 ∧ c.workTapePos 4 = c.workTapePos 2 ∧
        0 ≤ c.workTapePos 5
    | some .parseRew => c.workTapePos 3 < x.length ∧ c.workTapePos 2 = c.workTapePos 3 ∧
        c.workTapePos 4 = c.workTapePos 3 ∧ 0 ≤ c.workTapePos 5
    | some (.simStart _) => 0 ≤ c.workTapePos 2 ∧ 0 ≤ c.workTapePos 3 ∧ 0 ≤ c.workTapePos 4 ∧
        0 ≤ c.workTapePos 5
    | some (.copyState _ _) => -(x.length : ℤ) ≤ c.workTapePos 0 ∧ c.workTapePos 0 ≤ x.length ∧
        0 ≤ c.workTapePos 2 ∧ 0 ≤ c.workTapePos 3 ∧ 0 ≤ c.workTapePos 4 ∧ 0 ≤ c.workTapePos 5
    | some (.copyRew _ _) => -(x.length : ℤ) ≤ c.workTapePos 0 ∧ c.workTapePos 0 ≤ x.length ∧
        0 ≤ c.workTapePos 2 ∧ c.workTapePos 3 < x.length ∧ c.workTapePos 4 < x.length ∧
        0 ≤ c.workTapePos 5
    | some (.skipHdr _ _) => -(x.length : ℤ) ≤ c.workTapePos 0 ∧ c.workTapePos 0 ≤ x.length ∧
        0 ≤ c.workTapePos 2 ∧ 0 ≤ c.workTapePos 3 ∧ 0 ≤ c.workTapePos 4 ∧ 0 ≤ c.workTapePos 5
    | some (.decIdx _ _) => -(x.length : ℤ) ≤ c.workTapePos 0 ∧ c.workTapePos 0 ≤ x.length ∧
        0 ≤ c.workTapePos 2 ∧ 0 ≤ c.workTapePos 3 ∧ 0 ≤ c.workTapePos 4 ∧ 0 ≤ c.workTapePos 5
    | some (.decRewHit _ _) => -(x.length : ℤ) ≤ c.workTapePos 0 ∧ c.workTapePos 0 ≤ x.length ∧
        0 ≤ c.workTapePos 2 ∧ 0 ≤ c.workTapePos 3 ∧ c.workTapePos 4 < x.length ∧ 0 ≤ c.workTapePos 5
    | some (.decRewZero _ _) => -(x.length : ℤ) ≤ c.workTapePos 0 ∧ c.workTapePos 0 ≤ x.length ∧
        0 ≤ c.workTapePos 2 ∧ 0 ≤ c.workTapePos 3 ∧ c.workTapePos 4 < x.length ∧ 0 ≤ c.workTapePos 5
    | some (.skipEntries _ _ _ _) => -(x.length : ℤ) ≤ c.workTapePos 0 ∧
        c.workTapePos 0 ≤ x.length ∧ 0 ≤ c.workTapePos 2 ∧ 0 ≤ c.workTapePos 3 ∧
        0 ≤ c.workTapePos 4 ∧ 0 ≤ c.workTapePos 5
    | some (.skipFixed _ _ _ _ _) => -(x.length : ℤ) ≤ c.workTapePos 0 ∧
        c.workTapePos 0 ≤ x.length ∧ 0 ≤ c.workTapePos 2 ∧ 0 ≤ c.workTapePos 3 ∧
        0 ≤ c.workTapePos 4 ∧ 0 ≤ c.workTapePos 5
    | some (.skipB _ _ _ _) => -(x.length : ℤ) ≤ c.workTapePos 0 ∧ c.workTapePos 0 ≤ x.length ∧
        0 ≤ c.workTapePos 2 ∧ 0 ≤ c.workTapePos 3 ∧ 0 ≤ c.workTapePos 4 ∧ 0 ≤ c.workTapePos 5
    | some (.skipBRew _ _ _ _) => -(x.length : ℤ) ≤ c.workTapePos 0 ∧ c.workTapePos 0 ≤ x.length ∧
        0 ≤ c.workTapePos 2 ∧ c.workTapePos 3 < x.length ∧ 0 ≤ c.workTapePos 4 ∧ 0 ≤ c.workTapePos 5
    | some (.readEntry _ _ _) => -(x.length : ℤ) ≤ c.workTapePos 0 ∧ c.workTapePos 0 ≤ x.length ∧
        0 ≤ c.workTapePos 2 ∧ 0 ≤ c.workTapePos 3 ∧ 0 ≤ c.workTapePos 4 ∧ 0 ≤ c.workTapePos 5
    | some (.loadState _ _ _ _) => -(x.length : ℤ) ≤ c.workTapePos 0 ∧ c.workTapePos 0 ≤ x.length ∧
        0 ≤ c.workTapePos 2 ∧ 0 ≤ c.workTapePos 3 ∧ 0 ≤ c.workTapePos 4 ∧ 0 ≤ c.workTapePos 5
    | some (.loadRew _ _ _ _) => -(x.length : ℤ) ≤ c.workTapePos 0 ∧ c.workTapePos 0 ≤ x.length ∧
        0 ≤ c.workTapePos 2 ∧ c.workTapePos 3 < x.length ∧ 0 ≤ c.workTapePos 4 ∧ 0 ≤ c.workTapePos 5
    | some (.rewCode _ _ _ _) => -(x.length : ℤ) ≤ c.workTapePos 0 ∧ c.workTapePos 0 ≤ x.length ∧
        c.workTapePos 2 < x.length ∧ 0 ≤ c.workTapePos 3 ∧ 0 ≤ c.workTapePos 4 ∧ 0 ≤ c.workTapePos 5
    | some (.tickClk _) => 0 ≤ c.workTapePos 2 ∧ 0 ≤ c.workTapePos 3 ∧ 0 ≤ c.workTapePos 4 ∧
        0 ≤ c.workTapePos 5
    | some (.tickRew _) => 0 ≤ c.workTapePos 2 ∧ 0 ≤ c.workTapePos 3 ∧ 0 ≤ c.workTapePos 4 ∧
        c.workTapePos 5 < x.length
    | none => True

private lemma inBounds_init (x : List Bool) : InBounds (univTM.initCfg x) := by
  refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change -(x.length : ℤ) - 1 ≤ 0 ∧ (0 : ℤ) ≤ (x.length : ℤ) + 1 ∧ (0 : ℤ) = 0; omega
  · change (-1 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ x.length; omega
  · change (-1 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ x.length; omega
  · change (-1 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ x.length; omega
  · change (-1 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ x.length; omega
  · change ((1 : Fin (x.length + 2)).val = 1) ∧ _
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
    change 1 % (x.length + 2) = 1
    exact Nat.mod_eq_of_lt (by omega)

private lemma pos_of_some {n : ℕ} {t : ℤ → Option Bool} {p : ℤ} {b : Bool}
    (hs : ∀ z, z < 0 ∨ (n : ℤ) ≤ z → t z = none) (hb : t p = some b) :
    0 ≤ p ∧ p < n := by
  by_contra h
  have h1 : p < 0 ∨ (n : ℤ) ≤ p := by omega
  rw [hs p h1] at hb; cases hb

private lemma pos0_of_some {n : ℕ} {t0 t1 : ℤ → Option Bool} {p : ℤ} {b : Bool}
    (hs : ∀ z, z < -(n : ℤ) ∨ (n : ℤ) < z → t0 z = none ∧ t1 z = none) (hb : t0 p = some b) :
    -(n : ℤ) ≤ p ∧ p ≤ n := by
  by_contra h
  have h1 : p < -(n : ℤ) ∨ (n : ℤ) < p := by omega
  rw [(hs p h1).1] at hb; cases hb

private lemma update_supp {a b p : ℤ} {t : ℤ → Option Bool} {s : Option Bool}
    (hs : ∀ z, z < a ∨ b ≤ z → t z = none) (hp1 : a ≤ p) (hp2 : p < b) :
    ∀ z, z < a ∨ b ≤ z → Function.update t p s z = none := by
  intro z hz
  rw [Function.update_of_ne (by rcases hz with h | h <;> omega)]
  exact hs z hz

private lemma update_supp0 {n : ℕ} {t0 t1 : ℤ → Option Bool} {p : ℤ} {s0 s1 : Option Bool}
    (hs : ∀ z, z < -(n : ℤ) ∨ (n : ℤ) < z → t0 z = none ∧ t1 z = none)
    (hp1 : -(n : ℤ) ≤ p) (hp2 : p ≤ n) :
    ∀ z, z < -(n : ℤ) ∨ (n : ℤ) < z →
      Function.update t0 p s0 z = none ∧ Function.update t1 p s1 z = none := by
  intro z hz
  have hne : z ≠ p := by rcases hz with h | h <;> omega
  simp only [Function.update_of_ne hne]
  exact hs z hz

private lemma inputPos_of_some {k : ℕ} {S : Type} {x : List Bool} {c : Cfg k Bool S x} {b : Bool}
    (hb : c.inputSymbol = some b) : 1 ≤ c.inputPos.val ∧ c.inputPos.val ≤ x.length := by
  have hlt := c.inputPos.isLt
  by_contra h
  have hbd : c.inputPos.val = 0 ∨ c.inputPos.val = x.length + 1 := by omega
  rw [inputSymbol_eq_none_of_boundary hbd] at hb; cases hb

private lemma inputPos_of_none {k : ℕ} {S : Type} {x : List Bool} {c : Cfg k Bool S x}
    (hb : c.inputSymbol = none) : c.inputPos.val = 0 ∨ c.inputPos.val = x.length + 1 := by
  have hlt := c.inputPos.isLt
  by_contra h
  have hs := inputSymbolInner (cfg := c) (c.inputPos.val - 1) (by omega) (by omega)
  rw [hs] at hb; cases hb

private lemma sign_bounds (s : SignType) : -1 ≤ (s.cast : ℤ) ∧ (s.cast : ℤ) ≤ 1 := by
  cases s <;> decide

private lemma inBounds_abort {x : List Bool} {c : Cfg 6 Bool UState x} (hc : InBounds c) :
    InBounds (abortAct.apply c) :=
  ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5,
    by simpa [abortAct, uAct, Action.apply] using hc.pos01,
    by simpa [abortAct, uAct, Action.apply] using hc.pos2,
    by simpa [abortAct, uAct, Action.apply] using hc.pos3,
    by simpa [abortAct, uAct, Action.apply] using hc.pos4,
    by simpa [abortAct, uAct, Action.apply] using hc.pos5, trivial⟩

private lemma inBounds_step {x : List Bool} {c : Cfg 6 Bool UState x} (hc : InBounds c) :
    InBounds (univTM.step c) := by
  cases hq : c.state with
  | none => rwa [MultiTapeTM.step_of_halt hq]
  | some s =>
    rw [univTM, MultiTapeTM.step_of_state hq, MultiTapeTM.tr_ofTr]
    have hph := hc.phase; rw [hq] at hph
    have hlt := c.inputPos.isLt
    have hp01 := hc.pos01; have hp2 := hc.pos2; have hp3 := hc.pos3
    have hp4 := hc.pos4; have hp5 := hc.pos5
    cases s with
    | initStart =>
      cases hin : c.inputSymbol with
      | none => simp only [uTr]; exact inBounds_abort hc
      | some b =>
        have hinp := inputPos_of_some hin
        simp only [uTr, uAct, Action.apply]
        refine ⟨?_, hc.supp2, hc.supp3, hc.supp4, hc.supp5, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; rw [hp01.2.2]; exact update_supp0 hc.supp0 (by omega) (by omega)
        · simp [hp01.1, hp01.2.1, hp01.2.2]
        · simpa using hp2
        · simpa using hp3
        · simpa using hp4
        · simpa using hp5
        · simp [hph, show 1 ≤ x.length by omega]
    | initR =>
      cases hin : c.inputSymbol with
      | some b =>
        have hinp := inputPos_of_some hin
        have hmv : (moveInputPos c.inputPos 1).val = c.inputPos.val + 1 := by
          have := val_moveInputPos_eq c.inputPos 1; simp [SignType.cast] at this; omega
        simp only [uTr, uAct, Action.apply]
        refine ⟨?_, ?_, hc.supp3, hc.supp4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; rw [hp01.2.2]; exact update_supp0 hc.supp0 (by omega) (by omega)
        · exact update_supp hc.supp2 (by omega) (by omega)
        · exact update_supp hc.supp5 (by omega) (by omega)
        · simp only [SignType.coe_one]; omega
        · simp only [SignType.coe_one]; omega
        · simpa using hp3
        · simpa using hp4
        · simp only [SignType.coe_one]; omega
        · simp only [SignType.coe_one, SignType.coe_zero, add_zero, hmv]; omega
      | none =>
        have hbd := inputPos_of_none hin
        have hip : c.inputPos.val = x.length + 1 := by omega
        have hmv : (moveInputPos c.inputPos (-1)).val = x.length := by
          have := val_moveInputPos_eq c.inputPos (-1); simp [SignType.cast] at this; omega
        simp only [uTr, uAct, Action.apply]
        refine ⟨?_, hc.supp2, hc.supp3, hc.supp4, hc.supp5, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; rw [hp01.2.2]; exact update_supp0 hc.supp0 (by omega) (by omega)
        · simp only [SignType.coe_neg_one]; omega
        · simp only [SignType.coe_neg_one]; omega
        · simpa using hp3
        · simpa using hp4
        · simp only [SignType.coe_neg_one]; omega
        · simp only [SignType.coe_neg_one, SignType.coe_zero, add_zero, hmv]; omega
    | initBack1 =>
      cases hin : c.inputSymbol with
      | some b =>
        have hinp := inputPos_of_some hin
        have hmv : (moveInputPos c.inputPos (-1)).val = c.inputPos.val - 1 := by
          have := val_moveInputPos_eq c.inputPos (-1); simp [SignType.cast] at this; omega
        simp only [uTr, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5,
          by simp only [SignType.coe_neg_one]; omega,
          by simp only [SignType.coe_neg_one]; omega, by simpa using hp3, by simpa using hp4,
          by simp only [SignType.coe_neg_one]; omega,
          by simp only [SignType.coe_neg_one, SignType.coe_zero, add_zero, hmv]; omega⟩
      | none =>
        have hbd := inputPos_of_none hin
        have hip : c.inputPos.val = 0 := by omega
        have hmv : (moveInputPos c.inputPos 1).val = 1 := by
          have := val_moveInputPos_eq c.inputPos 1; simp [SignType.cast] at this; omega
        simp only [uTr, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5,
          by simp only [SignType.coe_one]; omega,
          by simp only [SignType.coe_one]; omega, by simpa using hp3, by simpa using hp4,
          by simp only [SignType.coe_one]; omega,
          by simp only [SignType.coe_one, SignType.coe_zero, add_zero, hmv]; omega⟩
    | initL =>
      cases hin : c.inputSymbol with
      | some b =>
        have hinp := inputPos_of_some hin
        have hmv : (moveInputPos c.inputPos 1).val = c.inputPos.val + 1 := by
          have := val_moveInputPos_eq c.inputPos 1; simp [SignType.cast] at this; omega
        simp only [uTr, uAct, Action.apply]
        refine ⟨?_, hc.supp2, hc.supp3, hc.supp4, hc.supp5, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; rw [hp01.2.2]; exact update_supp0 hc.supp0 (by omega) (by omega)
        · simp only [SignType.coe_neg_one]; omega
        · simpa using hp2
        · simpa using hp3
        · simpa using hp4
        · simpa using hp5
        · simp only [SignType.coe_neg_one, SignType.coe_zero, add_zero, hmv]; omega
      | none =>
        have hbd := inputPos_of_none hin
        have hip : c.inputPos.val = x.length + 1 := by omega
        have hmv : (moveInputPos c.inputPos (-1)).val = x.length := by
          have := val_moveInputPos_eq c.inputPos (-1); simp [SignType.cast] at this; omega
        simp only [uTr, uAct, Action.apply]
        refine ⟨?_, hc.supp2, hc.supp3, hc.supp4, hc.supp5, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; rw [hp01.2.2]; exact update_supp0 hc.supp0 (by omega) (by omega)
        · simp only [SignType.coe_one]; omega
        · simpa using hp2
        · simpa using hp3
        · simpa using hp4
        · simpa using hp5
        · simp only [SignType.coe_one, SignType.coe_zero, add_zero, hmv]; omega
    | initBack2 =>
      cases hin : c.inputSymbol with
      | some b =>
        have hinp := inputPos_of_some hin
        have hmv : (moveInputPos c.inputPos (-1)).val = c.inputPos.val - 1 := by
          have := val_moveInputPos_eq c.inputPos (-1); simp [SignType.cast] at this; omega
        simp only [uTr, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5,
          by simp only [SignType.coe_one]; omega,
          by simpa using hp2, by simpa using hp3, by simpa using hp4, by simpa using hp5,
          by simp only [SignType.coe_one, SignType.coe_zero, add_zero, hmv]; omega⟩
      | none =>
        have hbd := inputPos_of_none hin
        have hip : c.inputPos.val = 0 := by omega
        simp only [uTr, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5,
          by simp only [SignType.coe_neg_one]; omega,
          by simpa using hp2, by simpa using hp3, by simpa using hp4, by simpa using hp5,
          by simp only [SignType.coe_zero, add_zero]; omega⟩
    | parseB seen =>
      cases hw2 : c.workTapeSymbols 2 with
      | none => simp only [uTr, hw2]; exact inBounds_abort hc
      | some b =>
        have hb := pos_of_some hc.supp2 hw2
        cases b with
        | true =>
          simp only [uTr, hw2, uAct, Action.apply]
          exact ⟨hc.supp0, hc.supp2, update_supp hc.supp3 (by omega) (by omega),
            update_supp hc.supp4 (by omega) (by omega), hc.supp5,
            by simpa using hp01, by simp only [SignType.coe_one]; omega,
            by simp only [SignType.coe_one]; omega, by simp only [SignType.coe_one]; omega,
            by simpa using hp5, by simp only [SignType.coe_one, SignType.coe_zero, add_zero]; omega⟩
        | false =>
          cases seen with
          | false => simp only [uTr, hw2, Bool.false_eq_true, ↓reduceIte]; exact inBounds_abort hc
          | true =>
            simp only [uTr, hw2, ↓reduceIte, uAct, Action.apply]
            exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
              by simp only [SignType.coe_neg_one]; omega,
              by simp only [SignType.coe_neg_one]; omega,
              by simp only [SignType.coe_neg_one]; omega, by simpa using hp5,
              by simp only [SignType.coe_neg_one, SignType.coe_zero, add_zero]; omega⟩
    | parseRew =>
      cases hw3 : c.workTapeSymbols 3 with
      | some b =>
        have hb := pos_of_some hc.supp3 hw3
        simp only [uTr, hw3, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
          by simp only [SignType.coe_neg_one]; omega, by simp only [SignType.coe_neg_one]; omega,
          by simp only [SignType.coe_neg_one]; omega, by simpa using hp5,
          by simp only [SignType.coe_neg_one, SignType.coe_zero, add_zero]; omega⟩
      | none =>
        simp only [uTr, hw3, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
          by simp only [SignType.coe_one]; omega, by simp only [SignType.coe_one]; omega,
          by simp only [SignType.coe_one]; omega, by simpa using hp5,
          by simp only [SignType.coe_one, SignType.coe_zero, add_zero]; omega⟩
    | simStart o =>
      cases hw0 : c.workTapeSymbols 0 with
      | none => simp only [uTr, hw0]; exact inBounds_abort hc
      | some d =>
        have hb0 := pos0_of_some hc.supp0 hw0
        simp only [uTr, hw0, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
          by simpa using hp2, by simpa using hp3, by simpa using hp4, by simpa using hp5,
          by simp only [SignType.coe_zero, add_zero]; omega⟩
    | copyState o off =>
      cases hw3 : c.workTapeSymbols 3 with
      | some b =>
        have hb3 := pos_of_some hc.supp3 hw3
        cases hw4 : c.workTapeSymbols 4 with
        | some b4 =>
          have hb4 := pos_of_some hc.supp4 hw4
          simp only [uTr, hw3, hw4, uAct, Action.apply]
          exact ⟨hc.supp0, hc.supp2, hc.supp3, update_supp hc.supp4 (by omega) (by omega), hc.supp5,
            by simpa using hp01, by simpa using hp2, by simp only [SignType.coe_one]; omega,
            by simp only [SignType.coe_one]; omega, by simpa using hp5,
            by simp only [SignType.coe_one, SignType.coe_zero, add_zero]; omega⟩
        | none =>
          simp only [uTr, hw3, hw4, uAct, Action.apply]
          exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
            by simpa using hp2, by simp only [SignType.coe_neg_one]; omega,
            by simp only [SignType.coe_neg_one]; omega, by simpa using hp5,
            by simp only [SignType.coe_neg_one, SignType.coe_zero, add_zero]; omega⟩
      | none =>
        simp only [uTr, hw3, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
          by simpa using hp2, by simp only [SignType.coe_neg_one]; omega,
          by simp only [SignType.coe_neg_one]; omega, by simpa using hp5,
          by simp only [SignType.coe_neg_one, SignType.coe_zero, add_zero]; omega⟩
    | copyRew o off =>
      cases hw3 : c.workTapeSymbols 3 with
      | some b =>
        have hb3 := pos_of_some hc.supp3 hw3
        cases hw4 : c.workTapeSymbols 4 with
        | some b4 =>
          have hb4 := pos_of_some hc.supp4 hw4
          simp only [uTr, hw3, hw4, uAct, Action.apply]
          exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
            by simpa using hp2, by simp only [SignType.coe_neg_one]; omega,
            by simp only [SignType.coe_neg_one]; omega, by simpa using hp5,
            by simp only [SignType.coe_neg_one, SignType.coe_zero, add_zero]; omega⟩
        | none =>
          simp only [uTr, hw3, hw4, uAct, Action.apply]
          exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
            by simpa using hp2, by simp only [SignType.coe_one]; omega,
            by simp only [SignType.coe_one]; omega, by simpa using hp5,
            by simp only [SignType.coe_one, SignType.coe_zero, add_zero]; omega⟩
      | none =>
        simp only [uTr, hw3, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
          by simpa using hp2, by simp only [SignType.coe_one]; omega,
          by simp only [SignType.coe_one]; omega, by simpa using hp5,
          by simp only [SignType.coe_one, SignType.coe_zero, add_zero]; omega⟩
    | skipHdr o off =>
      cases hw2 : c.workTapeSymbols 2 with
      | none => simp only [uTr, hw2]; exact inBounds_abort hc
      | some b =>
        have hb := pos_of_some hc.supp2 hw2
        cases b <;> (
          simp only [uTr, hw2, uAct, Action.apply]
          exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
            by simp only [SignType.coe_one]; omega, by simpa using hp3, by simpa using hp4,
            by simpa using hp5,
            by simp only [SignType.coe_one, SignType.coe_zero, add_zero]; omega⟩)
    | decIdx o off =>
      cases hw4 : c.workTapeSymbols 4 with
      | some b =>
        have hb := pos_of_some hc.supp4 hw4
        cases b with
        | false =>
          simp only [uTr, hw4, uAct, Action.apply]
          exact ⟨hc.supp0, hc.supp2, hc.supp3, update_supp hc.supp4 (by omega) (by omega), hc.supp5,
            by simpa using hp01, by simpa using hp2, by simpa using hp3,
            by simp only [SignType.coe_one]; omega, by simpa using hp5,
            by simp only [SignType.coe_one, SignType.coe_zero, add_zero]; omega⟩
        | true =>
          simp only [uTr, hw4, uAct, Action.apply]
          exact ⟨hc.supp0, hc.supp2, hc.supp3, update_supp hc.supp4 (by omega) (by omega), hc.supp5,
            by simpa using hp01, by simpa using hp2, by simpa using hp3,
            by simp only [SignType.coe_neg_one]; omega, by simpa using hp5,
            by simp only [SignType.coe_neg_one, SignType.coe_zero, add_zero]; omega⟩
      | none =>
        simp only [uTr, hw4, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
          by simpa using hp2, by simpa using hp3, by simp only [SignType.coe_neg_one]; omega,
          by simpa using hp5,
          by simp only [SignType.coe_neg_one, SignType.coe_zero, add_zero]; omega⟩
    | decRewHit o off =>
      cases hw4 : c.workTapeSymbols 4 with
      | some b =>
        have hb := pos_of_some hc.supp4 hw4
        simp only [uTr, hw4, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
          by simpa using hp2, by simpa using hp3, by simp only [SignType.coe_neg_one]; omega,
          by simpa using hp5,
          by simp only [SignType.coe_neg_one, SignType.coe_zero, add_zero]; omega⟩
      | none =>
        simp only [uTr, hw4, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
          by simpa using hp2, by simpa using hp3, by simp only [SignType.coe_one]; omega,
          by simpa using hp5, by simp only [SignType.coe_one, SignType.coe_zero, add_zero]; omega⟩
    | decRewZero o off =>
      cases hw4 : c.workTapeSymbols 4 with
      | some b =>
        have hb := pos_of_some hc.supp4 hw4
        simp only [uTr, hw4, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, update_supp hc.supp4 (by omega) (by omega), hc.supp5,
          by simpa using hp01, by simpa using hp2, by simpa using hp3,
          by simp only [SignType.coe_neg_one]; omega, by simpa using hp5,
          by simp only [SignType.coe_neg_one, SignType.coe_zero, add_zero]; omega⟩
      | none =>
        simp only [uTr, hw4, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
          by simpa using hp2, by simpa using hp3, by simp only [SignType.coe_one]; omega,
          by simpa using hp5, by simp only [SignType.coe_one, SignType.coe_zero, add_zero]; omega⟩
    | skipEntries o off mode rem =>
      by_cases hr : 0 < rem.val
      · simp only [uTr, hr, ↓reduceDIte, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
          by simpa using hp2, by simpa using hp3, by simpa using hp4, by simpa using hp5,
          by simp only [SignType.coe_zero, add_zero]; omega⟩
      · cases mode <;> (
          simp only [uTr, hr, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, uAct, Action.apply]
          exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
            by simpa using hp2, by simpa using hp3, by simpa using hp4, by simpa using hp5,
            by simp only [SignType.coe_zero, add_zero]; omega⟩)
    | skipFixed o off mode rem f =>
      by_cases hf : 0 < f.val
      · cases hw2 : c.workTapeSymbols 2 with
        | none =>
          simp only [uTr, hf, ↓reduceDIte, hw2]; exact inBounds_abort hc
        | some b =>
          have hb := pos_of_some hc.supp2 hw2
          simp only [uTr, hf, ↓reduceDIte, hw2, uAct, Action.apply]
          exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
            by simp only [SignType.coe_one]; omega, by simpa using hp3, by simpa using hp4,
            by simpa using hp5, by simp only [SignType.coe_one, SignType.coe_zero, add_zero]; omega⟩
      · simp only [uTr, hf, ↓reduceDIte, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
          by simpa using hp2, by simpa using hp3, by simpa using hp4, by simpa using hp5,
          by simp only [SignType.coe_zero, add_zero]; omega⟩
    | skipB o off mode rem =>
      cases hw3 : c.workTapeSymbols 3 with
      | none =>
        simp only [uTr, hw3, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
          by simpa using hp2, by simp only [SignType.coe_neg_one]; omega, by simpa using hp4,
          by simpa using hp5,
          by simp only [SignType.coe_neg_one, SignType.coe_zero, add_zero]; omega⟩
      | some b3 =>
        have hb3 := pos_of_some hc.supp3 hw3
        cases hw2 : c.workTapeSymbols 2 with
        | none => simp only [uTr, hw3, hw2]; exact inBounds_abort hc
        | some b2 =>
          have hb2 := pos_of_some hc.supp2 hw2
          simp only [uTr, hw3, hw2, uAct, Action.apply]
          exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
            by simp only [SignType.coe_one]; omega, by simp only [SignType.coe_one]; omega,
            by simpa using hp4, by simpa using hp5,
            by simp only [SignType.coe_one, SignType.coe_zero, add_zero]; omega⟩
    | skipBRew o off mode rem =>
      cases hw3 : c.workTapeSymbols 3 with
      | some b =>
        have hb := pos_of_some hc.supp3 hw3
        simp only [uTr, hw3, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
          by simpa using hp2, by simp only [SignType.coe_neg_one]; omega, by simpa using hp4,
          by simpa using hp5,
          by simp only [SignType.coe_neg_one, SignType.coe_zero, add_zero]; omega⟩
      | none =>
        simp only [uTr, hw3, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
          by simpa using hp2, by simp only [SignType.coe_one]; omega, by simpa using hp4,
          by simpa using hp5, by simp only [SignType.coe_one, SignType.coe_zero, add_zero]; omega⟩
    | readEntry o j bits =>
      by_cases hj : j.val < 9
      · cases hw2 : c.workTapeSymbols 2 with
        | none => simp only [uTr, hj, ↓reduceDIte, hw2]; exact inBounds_abort hc
        | some b =>
          have hb := pos_of_some hc.supp2 hw2
          simp only [uTr, hj, ↓reduceDIte, hw2, uAct, Action.apply]
          exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
            by simp only [SignType.coe_one]; omega, by simpa using hp3, by simpa using hp4,
            by simpa using hp5, by simp only [SignType.coe_one, SignType.coe_zero, add_zero]; omega⟩
      · cases hb8 : bits 8 with
        | false =>
          simp only [uTr, hj, ↓reduceDIte, hb8, Bool.false_eq_true, ↓reduceIte, uAct, Action.apply]
          exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
            by simpa using hp2, by simpa using hp3, by simpa using hp4, by simpa using hp5, trivial⟩
        | true =>
          simp only [uTr, hj, ↓reduceDIte, hb8, ↓reduceIte, uAct, Action.apply]
          exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
            by simpa using hp2, by simpa using hp3, by simpa using hp4, by simpa using hp5,
            by simp only [SignType.coe_zero, add_zero]; omega⟩
    | loadState o im ww wm =>
      cases hw3 : c.workTapeSymbols 3 with
      | none =>
        simp only [uTr, hw3, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
          by simpa using hp2, by simp only [SignType.coe_neg_one]; omega, by simpa using hp4,
          by simpa using hp5,
          by simp only [SignType.coe_neg_one, SignType.coe_zero, add_zero]; omega⟩
      | some b3 =>
        have hb3 := pos_of_some hc.supp3 hw3
        cases hw2 : c.workTapeSymbols 2 with
        | none => simp only [uTr, hw3, hw2]; exact inBounds_abort hc
        | some b2 =>
          have hb2 := pos_of_some hc.supp2 hw2
          simp only [uTr, hw3, hw2, uAct, Action.apply]
          exact ⟨hc.supp0, hc.supp2, update_supp hc.supp3 (by omega) (by omega), hc.supp4, hc.supp5,
            by simpa using hp01, by simp only [SignType.coe_one]; omega,
            by simp only [SignType.coe_one]; omega, by simpa using hp4, by simpa using hp5,
            by simp only [SignType.coe_one, SignType.coe_zero, add_zero]; omega⟩
    | loadRew o im ww wm =>
      cases hw3 : c.workTapeSymbols 3 with
      | some b =>
        have hb := pos_of_some hc.supp3 hw3
        simp only [uTr, hw3, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
          by simpa using hp2, by simp only [SignType.coe_neg_one]; omega, by simpa using hp4,
          by simpa using hp5,
          by simp only [SignType.coe_neg_one, SignType.coe_zero, add_zero]; omega⟩
      | none =>
        simp only [uTr, hw3, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
          by simp only [SignType.coe_neg_one]; omega, by simp only [SignType.coe_one]; omega,
          by simpa using hp4, by simpa using hp5,
          by simp only [SignType.coe_neg_one, SignType.coe_one, SignType.coe_zero, add_zero]; omega⟩
    | rewCode o im ww wm =>
      cases hw2 : c.workTapeSymbols 2 with
      | some b =>
        have hb := pos_of_some hc.supp2 hw2
        simp only [uTr, hw2, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
          by simp only [SignType.coe_neg_one]; omega, by simpa using hp3, by simpa using hp4,
          by simpa using hp5,
          by simp only [SignType.coe_neg_one, SignType.coe_zero, add_zero]; omega⟩
      | none =>
        have hwm := sign_bounds wm
        simp only [uTr, hw2, uAct, Action.apply]
        refine ⟨?_, hc.supp2, hc.supp3, hc.supp4, hc.supp5, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; rw [hp01.2.2]; exact update_supp0 hc.supp0 (by omega) (by omega)
        · dsimp only; omega
        · simp only [SignType.coe_one]; omega
        · simpa using hp3
        · simpa using hp4
        · simpa using hp5
        · simp only [SignType.coe_one, SignType.coe_zero, add_zero]; omega
    | tickClk o =>
      cases hw5 : c.workTapeSymbols 5 with
      | none => simp only [uTr, hw5]; exact inBounds_abort hc
      | some b =>
        have hb := pos_of_some hc.supp5 hw5
        cases b with
        | true =>
          simp only [uTr, hw5, uAct, Action.apply]
          exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, update_supp hc.supp5 (by omega) (by omega),
            by simpa using hp01, by simpa using hp2, by simpa using hp3, by simpa using hp4,
            by simp only [SignType.coe_one]; omega,
            by simp only [SignType.coe_one, SignType.coe_zero, add_zero]; omega⟩
        | false =>
          simp only [uTr, hw5, uAct, Action.apply]
          exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, update_supp hc.supp5 (by omega) (by omega),
            by simpa using hp01, by simpa using hp2, by simpa using hp3, by simpa using hp4,
            by simp only [SignType.coe_neg_one]; omega,
            by simp only [SignType.coe_neg_one, SignType.coe_zero, add_zero]; omega⟩
    | tickRew o =>
      cases hw5 : c.workTapeSymbols 5 with
      | some b =>
        have hb := pos_of_some hc.supp5 hw5
        simp only [uTr, hw5, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
          by simpa using hp2, by simpa using hp3, by simpa using hp4,
          by simp only [SignType.coe_neg_one]; omega,
          by simp only [SignType.coe_neg_one, SignType.coe_zero, add_zero]; omega⟩
      | none =>
        simp only [uTr, hw5, uAct, Action.apply]
        exact ⟨hc.supp0, hc.supp2, hc.supp3, hc.supp4, hc.supp5, by simpa using hp01,
          by simpa using hp2, by simpa using hp3, by simpa using hp4,
          by simp only [SignType.coe_one]; omega,
          by simp only [SignType.coe_one, SignType.coe_zero, add_zero]; omega⟩

private lemma inBounds_runFrom (x : List Bool) (t : ℕ) :
    InBounds (univTM.runFrom (univTM.initCfg x) t) := by
  induction t with
  | zero => exact inBounds_init x
  | succ t ih => rw [MultiTapeTM.runFrom_succ]; exact inBounds_step ih

theorem univTM_spaceBoundedBy : SpaceBoundedBy univTM (fun n => 8 * n + 14) := by
  intro x
  rw [runsInSpace_iff_forall_spaceUsed_le]
  intro t
  set n := x.length
  let w0 : Finset ℤ := Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)
  let w2 : Finset ℤ := Finset.Icc (-1) (n : ℤ)
  have hw0 : w0.card = 2 * n + 3 := by
    simp only [w0, Int.card_Icc]
    have : (n : ℤ) + 1 + 1 - (-(n : ℤ) - 1) = ((2 * n + 3 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hw2 : w2.card = n + 2 := by
    simp only [w2, Int.card_Icc]
    have : (n : ℤ) + 1 - -1 = ((n + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hle : ∀ i : Fin 6, univTM.spaceUsedByTape (univTM.initCfg x) t i ≤
      if i.val < 2 then 2 * n + 3 else n + 2 := by
    intro i
    fin_cases i <;> simp only [Fin.mk_zero, show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
      show ¬ ((2 : ℕ) < 2) by decide, show ¬ ((3 : ℕ) < 2) by decide,
      show ¬ ((4 : ℕ) < 2) by decide, show ¬ ((5 : ℕ) < 2) by decide, ↓reduceIte]
    · rw [← hw0]; refine Finset.card_le_card fun z hz => ?_
      rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      have hb := (inBounds_runFrom x j).pos01
      simp only [w0, Finset.mem_Icc]; exact ⟨hb.1, hb.2.1⟩
    · rw [← hw0]; refine Finset.card_le_card fun z hz => ?_
      rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      have hb := (inBounds_runFrom x j).pos01
      simp only [w0, Finset.mem_Icc]; exact ⟨hb.2.2 ▸ hb.1, hb.2.2 ▸ hb.2.1⟩
    · rw [← hw2]; refine Finset.card_le_card fun z hz => ?_
      rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      have hb := (inBounds_runFrom x j).pos2
      simp only [w2, Finset.mem_Icc]; exact hb
    · rw [← hw2]; refine Finset.card_le_card fun z hz => ?_
      rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      have hb := (inBounds_runFrom x j).pos3
      simp only [w2, Finset.mem_Icc]; exact hb
    · rw [← hw2]; refine Finset.card_le_card fun z hz => ?_
      rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      have hb := (inBounds_runFrom x j).pos4
      simp only [w2, Finset.mem_Icc]; exact hb
    · rw [← hw2]; refine Finset.card_le_card fun z hz => ?_
      rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      have hb := (inBounds_runFrom x j).pos5
      simp only [w2, Finset.mem_Icc]; exact hb
  calc univTM.spaceUsed (univTM.initCfg x) t
      ≤ ∑ i : Fin 6, (if i.val < 2 then 2 * n + 3 else n + 2) :=
        Finset.sum_le_sum fun i _ => hle i
    _ = 8 * n + 14 := by simp [Fin.sum_univ_six]; omega

end Cslib.Complexity.PSPACEL.Internal.UniversalSim
