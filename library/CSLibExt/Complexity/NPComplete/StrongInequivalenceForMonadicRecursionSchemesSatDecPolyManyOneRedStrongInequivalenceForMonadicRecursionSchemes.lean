/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemesDefs
public import CSLibExt.Computability.CookLevin

import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to strong inequivalence for monadic recursion schemes

`satDec_polyManyOneRed_strongInequivalenceForMonadicRecursionSchemes` compiles clauses
into predicate tests with a common success continuation for each clause.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemes

open Cslib.CookLevin Cslib.Complexity.Karp

section Helpers

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open Computability (encodeNat)

private abbrev Bits := List Bool
private abbrev Word := List (Bool × ℕ)
private abbrev Row := ℕ × Word × Word

private def stop (w : Word) : Row := (0, w, w)

private def test (j : ℕ) (b : Bool) (yes no : ℕ) : Row :=
  if b then (j, [(true, yes)], [(true, no)]) else (j, [(true, no)], [(true, yes)])

private def block (k : ℕ) : CNFClause → RecursionScheme
  | [] => [stop []]
  | (j, b) :: c => test j b (k + c.length + 2) (k + 1) :: block (k + 1) c

private def body (k : ℕ) : CNF → RecursionScheme
  | [] => []
  | c :: cs => block k c ++ body (k + c.length + 1) cs

private def width (cs : CNF) := (cs.map fun c => c.length + 1).sum

private theorem width_cons (c : CNFClause) (cs : CNF) :
    width (c :: cs) = c.length + 1 + width cs := by simp [width]

private theorem block_length (k : ℕ) (c : CNFClause) :
    (block k c).length = c.length + 1 := by
  induction c generalizing k with
  | nil => rfl
  | cons l c ih => simp [block, ih]

private theorem body_length (k : ℕ) (cs : CNF) : (body k cs).length = width cs := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih => simp [body, block_length, ih, width_cons]

private def scheme (cs : CNF) (w : Word) := body 0 cs ++ [stop w]

private def instanceOf (cs : CNF) (n : ℕ) :
    StrongInequivalenceForMonadicRecursionSchemesInstance :=
  (1, 2 ^ (n + 1), width cs + 1, 0, scheme cs [(false, 0)], scheme cs [])

variable {D : Type} (F : ℕ → D → D) (P : ℕ → D → Bool) (x y : D)

private theorem unfold_call {s : RecursionScheme} {k j : ℕ} {a b : Word}
    (h : s[k]? = some (j, a, b)) :
    DefinesValue s F P k x y ↔ Computes s F P (if P j x then a else b) x y := by
  constructor
  · intro e
    cases e with
    | defined _ _ _ _ _ _ _ _ hd hn hr =>
      cases hn
      rw [h] at hd
      cases hd
      exact hr
  · exact fun e => .defined _ _ _ _ _ _ _ _ h (.nil _) e

private theorem at_stop {s : RecursionScheme} {k : ℕ} {w : Word}
    (h : s[k]? = some (stop w)) :
    DefinesValue s F P k x y ↔ Computes s F P w x y := by
  rw [unfold_call F P x y h, ite_self]

private theorem empty_value {s : RecursionScheme} :
    Computes s F P [] x y ↔ y = x := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .nil _

private def hit (v : ℕ → Bool) (c : CNFClause) :=
  ∃ j b, (j, b) ∈ c ∧ v j = b

open Classical in
private theorem run_block (pre tail : RecursionScheme) (c : CNFClause) :
    let s := pre ++ (block pre.length c ++ tail)
    DefinesValue s F P pre.length x y ↔
      if hit (fun j => P j x) c then DefinesValue s F P (pre.length + c.length + 1) x y
      else y = x := by
  classical
  induction c generalizing pre with
  | nil =>
    dsimp only
    rw [at_stop F P x y (w := []) (by simp [block]), empty_value]
    simp [hit]
  | cons l c ih =>
    obtain ⟨j, b⟩ := l
    let r := test j b (pre.length + c.length + 2) (pre.length + 1)
    let s := pre ++ (r :: (block (pre.length + 1) c ++ tail))
    have hd : s[pre.length]? = some r := by simp [s]
    have hstep : DefinesValue s F P pre.length x y ↔
        if P j x = b then DefinesValue s F P (pre.length + c.length + 2) x y
        else DefinesValue s F P (pre.length + 1) x y := by
      unfold r test at hd
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hd <;>
        rw [unfold_call F P x y hd] <;> cases hp : P j x <;> simp [DefinesValue]
    have hn := ih (pre ++ [r])
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append] at hn
    have hh : hit (fun j => P j x) ((j, b) :: c) ↔
        P j x = b ∨ hit (fun j => P j x) c := by
      simp [hit, exists_or]
    dsimp only [block, List.cons_append, List.length_cons]
    rw [hstep, hh]
    by_cases he : P j x = b
    · simp [s, r, he, Nat.add_assoc]
    · simp only [he, false_or, ↓reduceIte]
      simpa only [s, r, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hn

private def holds (v : ℕ → Bool) (cs : CNF) := ∀ c ∈ cs, hit v c

open Classical in
private theorem run_body (pre : RecursionScheme) (cs : CNF) (w : Word) :
    let s := pre ++ (body pre.length cs ++ [stop w])
    DefinesValue s F P pre.length x y ↔
      if holds (fun j => P j x) cs then Computes s F P w x y else y = x := by
  induction cs generalizing pre with
  | nil =>
    dsimp only
    rw [at_stop F P x y (w := w) (by simp [body])]
    simp [holds]
  | cons c cs ih =>
    have hn := ih (pre ++ block pre.length c)
    simp only [List.length_append, block_length, List.append_assoc, ← Nat.add_assoc] at hn
    simp only [body, List.append_assoc, run_block, hn]
    have hh : holds (fun j => P j x) (c :: cs) ↔
        hit (fun j => P j x) c ∧ holds (fun j => P j x) cs := by simp [holds]
    rw [hh]
    split <;> simp_all only [false_and, true_and, ↓reduceIte]

open Classical in
private theorem result (cs : CNF) (w : Word) (f : D → D)
    (hw : ∀ s, Computes s F P w x y ↔ y = f x) :
    DefinesValue (scheme cs w) F P 0 x y ↔
      y = (if holds (fun j => P j x) cs then f x else x) := by
  have h := run_body F P x y [] cs w
  simp only [List.nil_append, List.length_nil, hw] at h
  unfold scheme
  rw [h]
  split <;> rfl

open Classical in
private theorem left_result (cs : CNF) :
    DefinesValue (scheme cs [(false, 0)]) F P 0 x y ↔
      y = (if holds (fun j => P j x) cs then F 0 x else x) := by
  apply result F P x y cs _ (F 0)
  intro s
  constructor
  · intro h
    cases h with
    | base _ _ _ _ hn => cases hn; rfl
  · rintro rfl
    exact .base _ _ _ _ (.nil _)

private theorem right_result (cs : CNF) :
    DefinesValue (scheme cs []) F P 0 x y ↔ y = x := by
  simpa using result F P x y cs [] id (fun _ => empty_value F P x y)

private theorem feasible (cs : CNF) (n : ℕ) :
    StrongInequivalenceForMonadicRecursionSchemesFeasible (instanceOf cs n) ↔ CNFSat cs := by
  classical
  simp only [StrongInequivalenceForMonadicRecursionSchemesFeasible, instanceOf,
    left_result, right_result, exists_eq, not_true_eq_false, and_false,
    false_and, or_false]
  constructor
  · rintro ⟨D, F, P, x, h⟩
    by_cases ht : holds (fun j => P j x) cs
    · exact ⟨_, ht⟩
    · simp [ht] at h
  · rintro ⟨v, hv⟩
    exact ⟨Bool, fun _ => Bool.not, fun j _ => v j, false, by
      have hs : holds v cs := hv
      simp [hs]⟩

private def valid (p g : ℕ) (d : Row) :=
  d.1 < p ∧ IsLinearWord 1 g d.2.1 ∧ IsLinearWord 1 g d.2.2

private theorem block_valid (k p g : ℕ) (c : CNFClause) (hp : 0 < p)
    (hc : ∀ l ∈ c, l.1 < p) (hg : k + c.length + 1 < g) :
    ∀ d ∈ block k c, valid p g d := by
  induction c generalizing k with
  | nil => simp [block, stop, valid, IsLinearWord, hp]
  | cons l c ih =>
    obtain ⟨j, b⟩ := l
    have hj : j < p := hc (j, b) (by simp)
    simp only [block, List.mem_cons, forall_eq_or_imp]
    refine ⟨?_, ih (k + 1) (fun a ha => hc a (by simp [ha])) (by simp at hg; omega)⟩
    simp only [List.length_cons] at hg
    cases b <;> simp [valid, test, IsLinearWord, hj] <;> omega

private theorem body_valid (k p g : ℕ) (cs : CNF) (hp : 0 < p)
    (hc : ∀ c ∈ cs, ∀ l ∈ c, l.1 < p) (hg : k + width cs < g) :
    ∀ d ∈ body k cs, valid p g d := by
  induction cs generalizing k with
  | nil => simp [body]
  | cons c cs ih =>
    rw [width_cons] at hg
    intro d hd
    rcases List.mem_append.mp (show d ∈ block k c ++ body (k + c.length + 1) cs from hd)
      with h | h
    · exact block_valid k p g c hp (hc c (by simp)) (by omega) d h
    · exact ih _ (fun a ha => hc a (by simp [ha])) (by omega) d h

private def payload (cs : CNF) := cs.flatMap encodeClause

private theorem payload_cons (c : CNFClause) (cs : CNF) :
    payload (c :: cs) = encodeClause c ++ payload cs := rfl

private theorem clause_bound (c : CNFClause) :
    c.length + 1 ≤ (encodeClause c).length := by rw [encodeClause_length]; omega

private theorem var_bound (c : CNFClause) (l : ℕ × Bool) (hl : l ∈ c) :
    l.1.size ≤ (encodeClause c).length := by
  have h := List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem (f := fun a => (encodeLit a).length) hl)
  rw [encodeLit_length, BinaryNatEncoding.length_encodeNat] at h
  rw [encodeClause_length]
  omega

private theorem well_formed (cs : CNF) :
    WellFormed (instanceOf cs (payload cs).length) := by
  let p := 2 ^ ((payload cs).length + 1)
  have hp : 0 < p := Nat.two_pow_pos _
  have hc : ∀ c ∈ cs, ∀ l ∈ c, l.1 < p := by
    intro c h l hl
    have hle : (encodeClause c).length ≤ (payload cs).length := by
      rw [payload, List.length_flatMap]
      exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map_of_mem (f := fun a => (encodeClause a).length) h)
    exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide)
      (by have := var_bound c l hl; omega))
  have hv := body_valid 0 p (width cs + 1) cs hp hc (by omega)
  have hs (w : Word) (hw : IsLinearWord 1 (width cs + 1) w) :
      IsScheme 1 p (width cs + 1) (scheme cs w) := by
    refine ⟨by simp [scheme, body_length], ?_⟩
    intro d hd
    simp only [scheme, List.mem_append, List.mem_singleton] at hd
    rcases hd with h | rfl
    · exact hv d h
    · exact ⟨hp, hw, hw⟩
  exact ⟨Nat.succ_pos _, hs _ (by simp [IsLinearWord]), hs _ (by simp [IsLinearWord])⟩

private theorem polyId : IsPolyTime (fun x : Bits => x) := by
  have h := polyScan (fun (_ : Unit) b => ((), [b])) (fun _ => []) ()
  convert h using 2 with x
  symm
  induction x with
  | nil => rfl
  | cons b x ih => simp [scan, ih]

private def carry (q b : Bool) : Bool × Bits := (q && b, [xor q b])

private def inc := scan carry (fun q => if q then [true] else []) true

private theorem inc_encode (k : ℕ) : inc (encodeNat k) = encodeNat (k + 1) := by
  have hcopy (bs : Bits) :
      scan carry (fun q => if q then [true] else []) false bs = bs := by
    induction bs <;> simp_all [scan, carry]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k = 0
    · subst k; rfl
    let n := k / 2
    have hn : n < k := by unfold n; omega
    rcases show k = 2 * n ∨ k = 2 * n + 1 by unfold n; omega with he | he
    · rw [he, Emit3.encodeNat_bit0 n (by omega), Emit3.encodeNat_bit1]
      simp [inc, scan, carry, hcopy]
    · have hi := ih n hn
      rw [he, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, Emit3.encodeNat_bit1,
        Emit3.encodeNat_bit0 _ (by omega), ← hi]
      simp [inc, scan, carry]

private def advance : ℕ → Bits → Bits
  | 0, i => i
  | m + 1, i => inc (advance m i)

private theorem advance_encode (m k : ℕ) : advance m (encodeNat k) = encodeNat (k + m) := by
  induction m <;> simp_all [advance, inc_encode, Nat.add_assoc]

private theorem polyAdvance (m : ℕ) : IsPolyTime (advance m) := by
  induction m with
  | zero => exact polyId
  | succ m ih => exact ih.comp (polyScan carry (fun q => if q then [true] else []) true)

private def jump (i : Bits) := delimit (delimit [true] ++ i) ++ []

private def instruction (j : Bits) (b : Bool) (u v : Bits) :=
  delimit (delimit j ++ (delimit (jump (if b then u else v)) ++ jump (if b then v else u)))

private theorem enc_cons (r : Row) (s : RecursionScheme) :
    bitEncode (r :: s) = delimit (bitEncode r) ++ bitEncode s := rfl

private theorem enc_append (s t : RecursionScheme) :
    bitEncode (s ++ t) = bitEncode s ++ bitEncode t := by
  induction s with
  | nil => rfl
  | cons r s ih => rw [List.cons_append, enc_cons, ih, enc_cons, List.append_assoc]

private theorem enc_test (j : ℕ) (b : Bool) (u v : ℕ) :
    instruction (encodeNat j) b (encodeNat u) (encodeNat v) =
      delimit (bitEncode (test j b u v)) := by
  cases b <;> simp only [instruction, test, Bool.false_eq_true, ↓reduceIte] <;>
    simp only [jump] <;> rfl

private def skip : ℕ → Bits → Bits
  | 0, z => z
  | m + 1, z => skip m (afterFrame z).tail

private def emit : ℕ → Bits → Bits → Bits
  | 0, _, _ => bitEncode [stop []]
  | m + 1, i, z =>
    instruction (firstFrame z) ((afterFrame z).headD false) (advance (m + 2) i) (inc i) ++
      emit m (inc i) (afterFrame z).tail

private theorem skip_eq (c : CNFClause) (t : Bits) :
    skip c.length (c.flatMap encodeLit ++ t) = t := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp [skip, encodeLit, encodeNatPrefix, List.append_assoc, ih]

private theorem emit_eq (k : ℕ) (c : CNFClause) (t : Bits) :
    emit c.length (encodeNat k) (c.flatMap encodeLit ++ t) = bitEncode (block k c) := by
  induction c generalizing k with
  | nil => rfl
  | cons l c ih =>
    obtain ⟨j, b⟩ := l
    simp only [List.length_cons, List.flatMap_cons, encodeLit, encodeNatPrefix,
      List.append_assoc, List.cons_append, List.nil_append, emit, firstFrame_delimit,
      afterFrame_delimit,
      List.headD_cons, List.tail_cons, advance_encode, inc_encode, ih, enc_test, block,
      enc_cons, Nat.add_assoc]

private theorem polySkip (m : ℕ) : IsPolyTime (skip m) := by
  induction m with
  | zero => exact polyId
  | succ m ih => exact (polyAfterFrame.comp polyTail).comp ih

private theorem polyEmit (m : ℕ) {i z : Bits → Bits} (hi : IsPolyTime i) (hz : IsPolyTime z) :
    IsPolyTime (fun x => emit m (i x) (z x)) := by
  induction m generalizing i z with
  | zero => exact polyConst _
  | succ m ih =>
    have hj {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (fun x => jump (f x)) :=
      polyAppend ((polyPack (polyConst [true]) hf).comp polyDelimit) (polyConst [])
    have hb := polyHead (hz.comp polyAfterFrame)
    have hu := hi.comp (polyAdvance (m + 2))
    have hv : IsPolyTime (fun x => inc (i x)) := hi.comp (polyScan _ _ _)
    exact polyAppend ((polyPack (hz.comp polyFirstFrame)
      (polyPack (hj (polyIte hb hu hv)) (hj (polyIte hb hv hu)))).comp polyDelimit)
      (ih hv ((hz.comp polyAfterFrame).comp polyTail))

-- The reserve shrinks as the input is consumed. The guard also bounds the step on
-- arbitrary strings which do not represent reachable compiler states.
private def reserve (z : Bits) := List.replicate (1000 * (z.length + 1) ^ 2) false

private theorem polyReserve : IsPolyTime reserve := by
  convert polySize (Polynomial.C 1000 * (Polynomial.X + 1) ^ 2) using 2 with z
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  rfl

private def pack (a z i o : Bits) :=
  delimit a ++ (delimit z ++ (delimit i ++ (delimit (reserve (a ++ z)) ++ o)))

private theorem polyPackState {a z i o : Bits → Bits} (ha : IsPolyTime a) (hz : IsPolyTime z)
    (hi : IsPolyTime i) (ho : IsPolyTime o) :
    IsPolyTime (fun x => pack (a x) (z x) (i x) (o x)) :=
  polyPack ha (polyPack hz (polyPack hi (polyPack ((polyAppend ha hz).comp polyReserve) ho)))

private def parse (a i o : Bits) : ℕ → ℕ → Bits → Bits
  | 0, m, z => pack a (skip m z.tail) (advance (m + 1) i) (o ++ emit m i z.tail)
  | f + 1, m, z =>
    if z.headD false then parse a i o f (m + 1) z.tail else parse a i o 0 m z

private theorem polyParse (f m : ℕ) {a i o z : Bits → Bits} (ha : IsPolyTime a)
    (hi : IsPolyTime i) (ho : IsPolyTime o) (hz : IsPolyTime z) :
    IsPolyTime (fun x => parse (a x) (i x) (o x) f m (z x)) := by
  have base (m : ℕ) {z : Bits → Bits} (h : IsPolyTime z) :
      IsPolyTime (fun x => parse (a x) (i x) (o x) 0 m (z x)) := by
    simp only [parse]
    exact polyPackState ha ((h.comp polyTail).comp (polySkip m)) (hi.comp (polyAdvance _))
      (polyAppend ho (polyEmit m hi (h.comp polyTail)))
  induction f generalizing m z with
  | zero => exact base m hz
  | succ f ih =>
    simpa only [parse, Function.comp_apply] using
       polyIte (polyHead hz) (ih (m + 1) (hz.comp polyTail)) (base m hz)

private def propose (s : Bits) :=
  let z := firstFrame (afterFrame s)
  let u := afterFrame (afterFrame s)
  if z.isEmpty then s else
    parse (firstFrame s) (firstFrame u) (afterFrame (afterFrame u)) 3 0 z

private def step (s : Bits) := if (propose s).length ≤ s.length then propose s else s

private theorem polyStep : IsPolyTime step := by
  have h := polyAfterFrame.comp polyAfterFrame
  have hp : IsPolyTime propose :=
    polyIte ((polyAfterFrame.comp polyFirstFrame).comp polyIsEmpty) polyId
      (polyParse 3 0 polyFirstFrame (h.comp polyFirstFrame) (h.comp polyAfterFrame |>.comp
        polyAfterFrame) (polyAfterFrame.comp polyFirstFrame))
  have hl := (polyPair polyId hp).comp polyLengthLe
  unfold step
  simpa only [Function.comp_def, decide_eq_true_eq] using polyIte hl hp polyId

private theorem parse_eq (a i o z : Bits) (f m n : ℕ) (h : n ≤ f) :
    parse a i o f m (List.replicate n true ++ false :: z) =
      pack a (skip (m + n) z) (advance (m + n + 1) i) (o ++ emit (m + n) i z) := by
  induction n generalizing f m with
  | zero => cases f <;> simp [parse]
  | succ n ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [List.replicate_succ, List.cons_append, parse]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih f (m + 1) (by omega)

private def state (a : Bits) (cs : CNF) (k : ℕ) (o : Bits) :=
  pack a (payload cs) (encodeNat k) o

private theorem propose_eq (a : Bits) (cs : CNF) (k : ℕ) (o : Bits) (c : CNFClause)
    (hc : c.length ≤ 3) :
    propose (state a (c :: cs) k o) =
      state a cs (k + c.length + 1) (o ++ bitEncode (block k c)) := by
  have he : (payload (c :: cs)).isEmpty = false := by
    have := clause_bound c
    rw [payload_cons, List.isEmpty_eq_false_iff]
    intro e
    have := congrArg List.length e
    simp only [List.length_append, List.length_nil] at this
    omega
  simp only [propose, state, pack, firstFrame_delimit, afterFrame_delimit, he,
    Bool.false_eq_true, ↓reduceIte]
  rw [payload_cons, encodeClause, List.append_assoc, List.cons_append, parse_eq _ _ _ _ _ _ _ hc]
  simp only [Nat.zero_add, skip_eq, advance_encode, emit_eq, Nat.add_assoc, pack]

private theorem size_self (k : ℕ) : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self

private theorem block_bound (k n : ℕ) (c : CNFClause) (hk : k + c.length + 1 ≤ n)
    (hv : ∀ l ∈ c, l.1.size ≤ n) :
    (bitEncode (block k c)).length ≤ (c.length + 1) * (100 * (n + 1)) := by
  induction c generalizing k with
  | nil =>
    have h : (bitEncode (block k [])).length ≤ 100 := by rw [block]; decide
    simp only [List.length_nil, zero_add, one_mul]
    omega
  | cons l c ih =>
    obtain ⟨j, b⟩ := l
    have hj : j.size ≤ n := hv (j, b) (by simp)
    simp only [List.length_cons] at hk
    have h := ih (k + 1) (by omega) (fun l hl => hv l (by simp [hl]))
    rw [block, enc_cons, ← enc_test, List.length_append, List.length_cons,
      Nat.succ_mul]
    have := size_self (k + c.length + 2)
    have := size_self (k + 1)
    cases b <;> simp only [instruction, jump, Bool.false_eq_true, ↓reduceIte,
      List.length_append, length_delimit, List.length_cons, List.length_nil,
      BinaryNatEncoding.length_encodeNat] <;> omega

private theorem state_length (a : Bits) (cs : CNF) (k : ℕ) (o : Bits) :
    (state a cs k o).length =
      2 * a.length + 2 * (payload cs).length + 2 * k.size +
      2000 * (a.length + (payload cs).length + 1) ^ 2 + o.length + 4 := by
  simp only [state, pack, reserve, List.length_append, length_delimit, List.length_replicate,
    BinaryNatEncoding.length_encodeNat]
  omega

private theorem step_eq (a : Bits) (cs : CNF) (k : ℕ) (o : Bits) (c : CNFClause)
    (hc : c.length ≤ 3) (hk : k + (payload (c :: cs)).length ≤ a.length) :
    step (state a (c :: cs) k o) =
      state a cs (k + c.length + 1) (o ++ bitEncode (block k c)) := by
  rw [step, propose_eq _ _ _ _ _ hc, ite_eq_left]
  rw [state_length, state_length, List.length_append, payload_cons, List.length_append]
  rw [payload_cons, List.length_append] at hk
  have h := clause_bound c
  have hb := (block_bound k a.length c (by omega)
    (fun l hl => (var_bound c l hl).trans (by omega))).trans
      (Nat.mul_le_mul_right _ (show c.length + 1 ≤ 4 by omega))
  have hs := size_self (k + c.length + 1)
  have hp := Nat.pow_le_pow_left
    (show a.length + (payload cs).length + 1 + 1 ≤
      a.length + ((encodeClause c).length + (payload cs).length) + 1 by omega) 2
  rw [add_sq _ (1 : ℕ), mul_one, one_pow] at hp
  omega

private def small (cs : CNF) := ∀ c ∈ cs, c.length ≤ 3

private theorem loop_eq (a : Bits) (cs : CNF) (k : ℕ) (o : Bits) (m : ℕ)
    (hc : small cs) (hk : k + (payload cs).length ≤ a.length) (hm : cs.length ≤ m) :
    step^[m] (state a cs k o) =
      state a [] (k + width cs) (o ++ bitEncode (body k cs)) := by
  induction cs generalizing k o m with
  | nil =>
    have hf : propose (state a [] k o) = state a [] k o := by
      simp only [propose, state, pack, firstFrame_delimit, afterFrame_delimit]
      rfl
    have h : step (state a [] k o) = state a [] k o := by simp [step, hf]
    rw [Function.iterate_fixed h]
    change _ = state a [] k (o ++ [])
    rw [List.append_nil]
  | cons c cs ih =>
    simp only [List.length_cons] at hm
    cases m with
    | zero => omega
    | succ m =>
      rw [Function.iterate_succ_apply, step_eq a cs k o c (hc c (by simp)) hk]
      rw [payload_cons, List.length_append] at hk
      rw [ih _ _ m (fun d hd => hc d (by simp [hd])) (by have := clause_bound c; omega)
        (by omega), width_cons, body, enc_append, List.append_assoc, ← Nat.add_assoc,
        ← Nat.add_assoc]

private def loop (s : Bits) := step^[(bitEncode s).length + 1] s

private theorem polyLoop : IsPolyTime loop := by
  apply IsPolyTime.iterate polyStep 0
  intro s
  rw [length_bitEncode_bits, length_bitEncode_bits]
  unfold step
  split <;> omega

private def finish (s : Bits) :=
  let a := firstFrame s
  let u := afterFrame (afterFrame s)
  let o := afterFrame (afterFrame u)
  delimit (encodeNat 1) ++
    (delimit (List.replicate (a.length + 1) false ++ [true]) ++
    (delimit (inc (firstFrame u)) ++
    (delimit (encodeNat 0) ++
    (delimit (o ++ bitEncode [stop [(false, 0)]]) ++ (o ++ bitEncode [stop []])))))

private theorem polyFinish : IsPolyTime finish := by
  have hp : IsPolyTime (fun a : Bits => List.replicate (a.length + 1) false) := by
    convert polySize (Polynomial.X + 1) using 2 with a
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have hu := polyAfterFrame.comp polyAfterFrame
  have ho := (hu.comp polyAfterFrame).comp polyAfterFrame
  exact polyPack (polyConst (encodeNat 1))
    (polyPack (polyAppend (polyFirstFrame.comp hp) (polyConst [true]))
    (polyPack ((hu.comp polyFirstFrame).comp (polyScan carry
      (fun q => if q then [true] else []) true))
    (polyPack (polyConst (encodeNat 0))
    (polyPack (polyAppend ho (polyConst _)) (polyAppend ho (polyConst _))))))

private theorem enc_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private theorem finish_eq (cs : CNF) (a : Bits) :
    finish (state a [] (width cs) (bitEncode (body 0 cs))) =
      bitEncode (instanceOf cs a.length) := by
  simp only [finish, state, pack, firstFrame_delimit, afterFrame_delimit, inc_encode,
    ← Emit3.encodeNat_two_pow, ← enc_append]
  simp only [instanceOf, scheme, enc_pair, BinaryNatEncoding.bitEncode_nat]

private def compile (a : Bits) := finish (loop (pack a a [] []))

private theorem polyCompile : IsPolyTime compile :=
  ((polyPackState polyId polyId (polyConst []) (polyConst [])).comp polyLoop).comp polyFinish

private theorem compile_eq (cs : CNF) (hc : small cs) :
    compile (payload cs) = bitEncode (instanceOf cs (payload cs).length) := by
  have hl : cs.length ≤ (payload cs).length := by
    clear hc
    induction cs with
    | nil => exact Nat.zero_le _
    | cons c cs ih =>
      rw [payload_cons, List.length_append, List.length_cons]
      have := clause_bound c
      omega
  let s := state (payload cs) cs 0 []
  have hm : cs.length ≤ (bitEncode s).length + 1 := by
    rw [length_bitEncode_bits]
    unfold s
    rw [state_length]
    omega
  change finish (step^[(bitEncode s).length + 1] (state (payload cs) cs 0 [])) = _
  rw [loop_eq _ _ _ _ _ hc (by omega) hm, Nat.zero_add, List.nil_append, finish_eq]

private def stripStep (q b : Bool) : Bool × Bits := (q && b, if q then [] else [b])

private def strip := scan stripStep (fun _ => []) true

private theorem strip_eq (cs : CNF) : strip (encodeCNF cs) = payload cs := by
  have hcopy (bs : Bits) : scan stripStep (fun _ => []) false bs = bs := by
    induction bs <;> simp_all [scan, stripStep]
  change strip (List.replicate cs.length true ++ false :: payload cs) = _
  generalize cs.length = n
  induction n with
  | zero => simp [strip, scan, stripStep, hcopy]
  | succ n ih => simpa [strip, List.replicate_succ, scan, stripStep] using ih

private def translate (x : Bits) := if x.isEmpty then [] else compile (strip x)

private theorem polyTranslate : IsPolyTime translate :=
  polyIte polyIsEmpty (polyConst []) ((polyScan stripStep (fun _ => []) true).comp polyCompile)

private theorem translate_correct (cs : CNF) (h : small cs) :
    strongInequivalenceForMonadicRecursionSchemesDec (translate (encodeCNF cs)) = true ↔
      CNFSat cs := by
  have he := List.isEmpty_eq_false_iff.mpr (encodeCNF_ne_nil cs)
  simp only [translate, he, Bool.false_eq_true, ↓reduceIte, strip_eq, compile_eq cs h,
    strongInequivalenceForMonadicRecursionSchemesDec, bitDecode_bitEncode, decide_eq_true_eq,
    well_formed, true_and, feasible]

end Helpers

/-- **SAT reduces to STRONG INEQUIVALENCE FOR MONADIC RECURSION SCHEMES.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [PO17]; Constable, Hunt and Sahni
(1980). -/
public theorem satDec_polyManyOneRed_strongInequivalenceForMonadicRecursionSchemes :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec strongInequivalenceForMonadicRecursionSchemesDec
    := by
  refine ⟨translate ∘ reduce3, isPolyTime_reduce3.comp polyTranslate, ?_⟩
  intro x
  rw [Bool.eq_iff_iff, Function.comp_apply, reduce3]
  cases hd : decodeCNF x with
  | none =>
    have hx : x ∉ SATLang := by
      rintro ⟨cs, rfl, _⟩
      simp at hd
    simp only [satDec, hx, ↓reduceIte]
    rfl
  | some cs =>
    simp only [to3]
    rw [translate_correct _ (length_le_three_of_mem_to3Aux (φ := cs))]
    change satDec x = true ↔ CNFSat (to3 cs)
    rw [cnfSat_to3_iff]
    rw [decodeCNF_eq_some_iff] at hd
    subst x
    have key : encodeCNF cs ∈ SATLang ↔ CNFSat cs :=
      ⟨fun ⟨φ, hφ, hs⟩ => by rwa [← encodeCNF_injective hφ], fun h => ⟨cs, rfl, h⟩⟩
    by_cases h : CNFSat cs <;> simp [satDec, key, h]

end MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceForMonadicRecursionSchemes
