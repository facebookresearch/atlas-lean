/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PathPuzzleDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.CookLevin
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Fintype.Prod

/-!
# A path certificate for PATH PUZZLE

The certificate lists the visited cells in order, including both door cells. At each cell the
verifier checks bounds, absence from the remaining suffix and either adjacency to the next cell
or agreement with the exit. For each clue it counts the matching cells by binary increments.
A single loop serves both to count successes and to check every position: if the final count
is the list length, the count before each test was its zero-based index.

The grid area enters only the proof of the certificate bound, not the verifier. In particular
no loop runs for a number of steps given by a binary clue.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathPuzzle

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp.SSVerify (incB incB_encodeNat length_incB)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Point := ℕ × ℕ

/-! ### A counter over successive suffixes -/

private theorem polyInc : IsPolyTime (incB true) := by
  let step (c b : Bool) := (b && c, [b ^^ c])
  let finish (c : Bool) := if c then [true] else []
  have h (c : Bool) (x : Bits) : scan step finish c x = incB c x := by
    induction x generalizing c with
    | nil => rfl
    | cons b x ih => simp [scan, step, incB, ih]
  rw [← funext (h true)]
  exact polyScan step finish true

-- The four arguments are the fixed context, counter, current payload and remaining frames.
private abbrev Test := Bits → Bits → Bits → Bits → Bool

private def Fast (P : Test) : Prop :=
  ∀ {c n a t : Bits → Bits}, IsPolyTime c → IsPolyTime n → IsPolyTime a → IsPolyTime t →
    IsPolyTime fun s => P (c s) (n s) (a s) (t s)

private def state (c n x : Bits) := delimit c ++ (delimit n ++ x)

private def step (P : Test) (s : Bits) : Bits :=
  let c := firstFrame s
  let n := firstFrame (afterFrame s)
  let x := afterFrame (afterFrame s)
  if x.isEmpty then s else
    state c (if P c n (firstFrame x) (afterFrame x) then incB true n else n) (afterFrame x)

private def tally (P : Test) (c x : Bits) : Bits :=
  let s := state c [] x
  firstFrame (afterFrame ((step P)^[(bitEncode s).length + 1] s))

private def every (P : Test) (c x : Bits) := frameCountEq (tally P c x) x

private theorem polyTally {P : Test} (hp : Fast P) {c x : Bits → Bits}
    (hc : IsPolyTime c) (hx : IsPolyTime x) : IsPolyTime fun s => tally P (c s) (x s) := by
  have hn := polyAfterFrame.comp polyFirstFrame
  have ht := polyAfterFrame.comp polyAfterFrame
  have hs : IsPolyTime (step P) := by
    have hid : IsPolyTime (fun s : Bits => s) :=
      KeyTheorems.PHCollapse.polyDecode KeyTheorems.PHCollapse.polyEncode
    exact polyIte (ht.comp polyIsEmpty) hid (polyPack polyFirstFrame (polyPack
      (polyIte (hp polyFirstFrame hn (ht.comp polyFirstFrame) (ht.comp polyAfterFrame))
        (hn.comp polyInc) hn) (ht.comp polyAfterFrame)))
  have hi := IsPolyTime.iterate hs 12 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    have := length_frames (afterFrame s)
    have := length_afterFrame_le (afterFrame (afterFrame s))
    have := length_incB true (firstFrame (afterFrame s))
    simp only [step, state]
    split
    · omega
    · split <;> simp only [List.length_append, length_delimit] <;> omega)
  exact ((polyPack hc (polyPack (polyConst []) hx)).comp hi).comp hn

private theorem polyEvery {P : Test} (hp : Fast P) {c x : Bits → Bits}
    (hc : IsPolyTime c) (hx : IsPolyTime x) : IsPolyTime fun s => every P (c s) (x s) :=
  polyFrameCountEq (polyTally hp hc hx) hx

private theorem splitList {α : Type} [BitstringEncoding α] {x : Bits} {l : List α}
    (h : bitDecode x = some l) (hx : x ≠ []) :
    ∃ b r a t, x = delimit b ++ r ∧ l = a :: t ∧ bitDecode b = some a ∧ bitDecode r = some t := by
  cases hu : undelimit x with
  | none => rw [decode_list_none_of_undelimit_none hx hu] at h; contradiction
  | some p =>
    obtain ⟨b, r⟩ := p
    have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    rw [he, decode_list_delimit] at h
    obtain ⟨a, ha, hm⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hm
    exact ⟨b, r, a, t, he, rfl, ha, ht⟩

private theorem empty_iff {α : Type} [BitstringEncoding α] {x : Bits} {l : List α}
    (h : bitDecode x = some l) : x = [] ↔ l = [] := by
  constructor
  · rintro rfl
    exact (Option.some.inj (show some ([] : List α) = some l from h)).symm
  · intro hl
    by_contra hx
    obtain ⟨_, _, _, _, _, rfl, _⟩ := splitList h hx
    contradiction

variable {α : Type}

private def score (Q : ℕ → α → List α → Bool) (n : ℕ) : List α → ℕ
  | [] => n
  | a :: t => score Q (if Q n a t then n + 1 else n) t

private def passes (Q : ℕ → α → List α → Bool) (n : ℕ) : List α → Prop
  | [] => True
  | a :: t => Q n a t = true ∧ passes Q (n + 1) t

private theorem score_spec (Q : ℕ → α → List α → Bool) (n : ℕ) (l : List α) :
    score Q n l ≤ n + l.length ∧ (score Q n l = n + l.length ↔ passes Q n l) := by
  induction l generalizing n with
  | nil => simp [score, passes]
  | cons a t ih =>
    cases h : Q n a t
    · have := (ih n).1
      simp only [score, h, Bool.false_eq_true, ite_false, List.length_cons, passes, false_and,
        iff_false]
      omega
    · simpa [score, passes, h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (n + 1)

private def Reads [BitstringEncoding α] (P : Test) (c : Bits) (Q : ℕ → α → List α → Bool) :=
  ∀ n b r a t, bitDecode b = some a → bitDecode r = some t → P c (encodeNat n) b r = Q n a t

private theorem tally_eq [BitstringEncoding α] {P : Test} {c x : Bits} {l : List α}
    {Q : ℕ → α → List α → Bool} (h : bitDecode x = some l) (hp : Reads P c Q) :
    tally P c x = encodeNat (score Q 0 l) := by
  have loop (k n : ℕ) (y : Bits) (u : List α) (hy : bitDecode y = some u) (hk : u.length ≤ k) :
      (step P)^[k] (state c (encodeNat n) y) = state c (encodeNat (score Q n u)) [] := by
    induction u generalizing k n y with
    | nil =>
      obtain rfl := (empty_iff hy).mpr rfl
      exact Function.iterate_fixed (show step P (state c (encodeNat n) []) = _ by
        simp only [step, state, afterFrame_delimit, List.isEmpty_nil, ite_true]) _
    | cons a t ih =>
      obtain ⟨b, r, a', t', rfl, he, hb, hr⟩ := splitList hy (by simp [empty_iff hy])
      cases he
      cases k with
      | zero => simp at hk
      | succ k =>
        have hne : (delimit b ++ r).isEmpty = false := by cases b <;> rfl
        rw [Function.iterate_succ_apply]
        have hs : step P (state c (encodeNat n) (delimit b ++ r)) =
            state c (encodeNat (if Q n a t then n + 1 else n)) r := by
          simp only [step, state, firstFrame_delimit, afterFrame_delimit, hne, Bool.false_eq_true,
            ite_false, hp n b r a t hb hr, incB_encodeNat, Bool.toNat_true]
          split <;> rfl
        rw [hs, score]
        exact ih k _ r hr (by simpa using hk)
  have hk : l.length ≤ (bitEncode (state c [] x)).length + 1 := by
    have := decoded_list_length_le h
    simp only [length_bitEncode_bits, state, List.length_append]
    omega
  have he := loop _ 0 x l h hk
  change (step P)^[_] (state c [] x) = _ at he
  simp only [tally, he]
  simp only [state, firstFrame_delimit, afterFrame_delimit]

private theorem every_iff [BitstringEncoding α] {P : Test} {c x : Bits} {l : List α}
    {Q : ℕ → α → List α → Bool} (h : bitDecode x = some l) (hp : Reads P c Q) :
    every P c x = true ↔ passes Q 0 l := by
  rw [every, frameCountEq_decode h, tally_eq h hp, decode_encodeNat, decide_eq_true_eq, eq_comm]
  simpa using (score_spec Q 0 l).2

/-! ### Counting the cells on each line -/

private def point (b : Bits) : Point := (decodeNat (firstFrame b), decodeNat (afterFrame b))

private theorem nat_eq {b : Bits} {n : ℕ} (h : bitDecode b = some n) : decodeNat b = n :=
  Option.some.inj h

private theorem point_eq {b : Bits} {p : Point} (h : bitDecode b = some p) : point b = p :=
  Prod.ext (nat_eq (decode_pair_fields h).1) (nat_eq (decode_pair_fields h).2)

private def coord (row : Bool) (p : Point) := if row then p.1 else p.2

private def onLine (row : Bool) : Test := fun j _ b _ =>
  decide (coord row (point b) = decodeNat j)

private def clue (row : Bool) : Test := fun w j b _ =>
  decide (decodeNat (tally (onLine row) j w) = decodeNat b)

private theorem fastClue (row : Bool) : Fast (clue row) := by
  have hp : Fast (onLine row) := by
    intro c n a t hc _ ha _
    cases row
    · exact polyNatEq (ha.comp polyAfterFrame) hc
    · exact polyNatEq (ha.comp polyFirstFrame) hc
  intro w j b t hw hj hb _
  exact polyNatEq (polyTally hp hj hw) hb

private theorem score_count (f : α → Bool) (l : List α) (n : ℕ) :
    score (fun _ a _ => f a) n l = n + l.countP f := by
  induction l generalizing n with
  | nil => simp [score]
  | cons a t ih =>
    cases h : f a <;> simp [score, ih, h]
    omega

private def hits (row : Bool) (l : List Point) (j : ℕ) :=
  l.countP fun p => coord row p = j

private theorem clues_iff (row : Bool) {w x : Bits} {l : List Point} {ns : List ℕ}
    (hw : bitDecode w = some l) (hx : bitDecode x = some ns) :
    every (clue row) w x = true ↔ ∀ j : Fin ns.length, hits row l j = ns[j] := by
  let Q (j b : ℕ) (_ : List ℕ) := decide (hits row l j = b)
  have hq : Reads (clue row) w Q := by
    intro j b r a t hb _
    let f (p : Point) := decide (coord row p = j)
    have h : Reads (onLine row) (encodeNat j) (fun _ p _ => f p) := by
      intro n z y p u hz _
      simp only [onLine, point_eq hz, decode_encodeNat, f]
    simp only [clue, tally_eq hw h, score_count, decode_encodeNat, Nat.zero_add, nat_eq hb]
    rfl
  have aux (u : List ℕ) (n : ℕ) : passes Q n u ↔
      ∀ j : Fin u.length, hits row l (n + j.val) = u[j] := by
    induction u generalizing n with
    | nil => simp [passes]
    | cons a t ih =>
      change _ ↔ ∀ j : Fin (t.length + 1), hits row l (n + j.val) = (a :: t)[j.val]
      rw [passes, ih, Fin.forall_fin_succ]
      simp [Q, Nat.add_comm, Nat.add_left_comm]
  rw [every_iff hx hq, aux]
  simp

/-! ### Binary coordinates and doors -/

-- Inputs need not be canonical binary strings, even when they decode successfully.
private def next (x : Bits) := incB true (normalizeNat x)

private theorem decode_next (x : Bits) : decodeNat (next x) = decodeNat x + 1 := by
  rw [next, normalizeNat_eq_encode_decode, incB_encodeNat, decode_encodeNat]
  rfl

private theorem polyNext : IsPolyTime next :=
  Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat.comp polyInc

private def same (a b : Bits) :=
  decide ((point a).1 = (point b).1) && decide ((point a).2 = (point b).2)

private theorem same_iff (a b : Bits) : same a b = true ↔ point a = point b := by
  simp [same, Prod.ext_iff]

private theorem polySame {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => same (a s) (b s) :=
  combine Bool.and (polyNatEq (ha.comp polyFirstFrame) (hb.comp polyFirstFrame))
    (polyNatEq (ha.comp polyAfterFrame) (hb.comp polyAfterFrame))

private def inside (x a : Bits) :=
  frameLt (firstFrame a) (firstFrame x) && frameLt (afterFrame a) (firstFrame (afterFrame x))

private theorem polyInside {x a : Bits → Bits} (hx : IsPolyTime x) (ha : IsPolyTime a) :
    IsPolyTime fun s => inside (x s) (a s) :=
  combine Bool.and (polyFrameLt (ha.comp polyFirstFrame) (hx.comp polyFirstFrame))
    (polyFrameLt (ha.comp polyAfterFrame) ((hx.comp polyAfterFrame).comp polyFirstFrame))

private def atDoor (x d : Bits) : Bool :=
  let a := firstFrame d
  let k := decodeNat (afterFrame d)
  inside x a &&
    ((decide (k = 0) && decide ((point a).1 = 0)) ||
      (decide (k = 1) && frameCountEq (next (firstFrame a)) (firstFrame x)) ||
      (decide (k = 2) && decide ((point a).2 = 0)) ||
      (decide (k = 3) && frameCountEq (next (afterFrame a)) (firstFrame (afterFrame x))))

private theorem polyDoor {x d : Bits → Bits} (hx : IsPolyTime x) (hd : IsPolyTime d) :
    IsPolyTime fun s => atDoor (x s) (d s) := by
  have ha := hd.comp polyFirstFrame
  have hk := hd.comp polyAfterFrame
  have hr := ha.comp polyFirstFrame
  have hc := ha.comp polyAfterFrame
  have eqN {f : Bits → Bits} (hf : IsPolyTime f) (n : ℕ) :
      IsPolyTime fun s => decide (decodeNat (f s) = n) := by
    simpa only [decode_encodeNat] using polyNatEq hf (polyConst (encodeNat n))
  exact combine Bool.and (polyInside hx ha) (combine Bool.or (combine Bool.or (combine Bool.or
    (combine Bool.and (eqN hk 0) (eqN hr 0))
    (combine Bool.and (eqN hk 1) (polyFrameCountEq (hr.comp polyNext) (hx.comp polyFirstFrame))))
    (combine Bool.and (eqN hk 2) (eqN hc 0)))
    (combine Bool.and (eqN hk 3) (polyFrameCountEq (hc.comp polyNext)
      ((hx.comp polyAfterFrame).comp polyFirstFrame))))

private def doors (x : Bits) := afterFrame (afterFrame x)

private def doorsOK (x : Bits) :=
  let d := firstFrame (doors x)
  let e := afterFrame (doors x)
  atDoor x d && atDoor x e && !(same (firstFrame d) (firstFrame e) &&
    decide (decodeNat (afterFrame d) = decodeNat (afterFrame e)))

private theorem polyDoors {x : Bits → Bits} (hx : IsPolyTime x) :
    IsPolyTime fun s => doorsOK (x s) := by
  have h := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hd := h.comp polyFirstFrame
  have he := h.comp polyAfterFrame
  exact combine Bool.and (combine Bool.and (polyDoor hx hd) (polyDoor hx he))
    (polyNotB (combine Bool.and (polySame (hd.comp polyFirstFrame) (he.comp polyFirstFrame))
      (polyNatEq (hd.comp polyAfterFrame) (he.comp polyAfterFrame))))

variable {i : PathPuzzleInstance} {x w : Bits}

private theorem inside_iff (hx : bitDecode x = some i) (a : Bits) :
    inside x a = true ↔ (point a).1 < i.1.length ∧ (point a).2 < i.2.1.length := by
  rw [inside, frameLt_decode (decode_pair_fields hx).1,
    frameLt_decode (decode_pair_fields (decode_pair_fields hx).2).1]
  simp [point]

private theorem door_iff (hx : bitDecode x = some i) {d : Door} {y : Bits}
    (hd : bitDecode y = some d) : atDoor x y = true ↔ IsDoor i.1.length i.2.1.length d := by
  have hp := point_eq (decode_pair_fields hd).1
  have hr := congrArg Prod.fst hp
  have hc := congrArg Prod.snd hp
  simp only [point] at hr hc
  simp only [atDoor, Bool.and_eq_true, inside_iff hx, hp, Bool.or_eq_true, decide_eq_true_eq,
    nat_eq (decode_pair_fields hd).2, frameCountEq_decode (decode_pair_fields hx).1,
    frameCountEq_decode (decode_pair_fields (decode_pair_fields hx).2).1, decode_next, hr, hc,
    IsDoor, and_assoc, or_assoc, eq_comm (a := i.1.length), eq_comm (a := i.2.1.length)]

private theorem doors_iff (hx : bitDecode x = some i) : doorsOK x = true ↔ WellFormed i := by
  have h := decode_pair_fields (decode_pair_fields (decode_pair_fields hx).2).2
  simp only [doorsOK, doors, Bool.and_eq_true, door_iff hx h.1, door_iff hx h.2,
    Bool.not_eq_true', Bool.eq_false_iff, same_iff, point_eq (decode_pair_fields h.1).1,
    point_eq (decode_pair_fields h.2).1, nat_eq (decode_pair_fields h.1).2,
    nat_eq (decode_pair_fields h.2).2, decide_eq_true_eq, WellFormed, ne_eq, and_assoc,
    Prod.ext_iff]

/-! ### A simple walk between the door cells -/

private def linked (p q : Point) :=
  ((decide (p.1 + 1 = q.1) || decide (q.1 + 1 = p.1)) && decide (p.2 = q.2)) ||
  ((decide (p.2 + 1 = q.2) || decide (q.2 + 1 = p.2)) && decide (p.1 = q.1))

private theorem polyLinked {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => linked (point (a s)) (point (b s)) := by
  have unitStep {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
      IsPolyTime fun s => decide (decodeNat (u s) + 1 = decodeNat (v s)) := by
    simpa only [Function.comp_def, decode_next] using polyNatEq (hu.comp polyNext) hv
  have ar := ha.comp polyFirstFrame
  have ac := ha.comp polyAfterFrame
  have br := hb.comp polyFirstFrame
  have bc := hb.comp polyAfterFrame
  exact combine Bool.or
    (combine Bool.and (combine Bool.or (unitStep ar br) (unitStep br ar)) (polyNatEq ac bc))
    (combine Bool.and (combine Bool.or (unitStep ac bc) (unitStep bc ac)) (polyNatEq ar br))

private def visit : Test := fun x _ a t =>
  inside x a && !anyF same a t &&
    (if t.isEmpty then same a (firstFrame (afterFrame (doors x)))
     else linked (point a) (point (firstFrame t)))

private theorem fastVisit : Fast visit := by
  intro x n a t hx _ ha ht
  have he := ((hx.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  exact combine Bool.and (combine Bool.and (polyInside hx ha)
    (polyNotB (polyAnyF (P := same) (polySame polyFirstFrame polyAfterFrame) ha ht)))
    (polyIteB (ht.comp polyIsEmpty) (polySame ha (he.comp polyFirstFrame))
      (polyLinked ha (ht.comp polyFirstFrame)))

private def visitAt (i : PathPuzzleInstance) (_ : ℕ) (p : Point) (t : List Point) : Bool :=
  decide (p.1 < i.1.length ∧ p.2 < i.2.1.length) && decide (p ∉ t) &&
    match t.head? with
    | none => decide (p = i.2.2.2.1)
    | some q => linked p q

private theorem first_point {p : Point} {t : List Point} (h : bitDecode w = some (p :: t)) :
    point (firstFrame w) = p := by
  obtain ⟨a, r, p', t', rfl, he, ha, _⟩ := splitList h (by simp [empty_iff h])
  cases he
  rw [firstFrame_delimit, point_eq ha]

private theorem visit_reads (hx : bitDecode x = some i) : Reads visit x (visitAt i) := by
  intro n b r p t hb hr
  have he := decode_pair_fields (decode_pair_fields (decode_pair_fields hx).2).2
  have hn : anyF same b r = t.any (fun q => decide (p = q)) := by
    apply anyF_decode hr
    intro y q hy
    rw [Bool.eq_iff_iff, same_iff, point_eq hb, point_eq hy, decide_eq_true_eq]
  have hm : (!anyF same b r) = true ↔ p ∉ t := by
    have ht : anyF same b r = true ↔ p ∈ t := by
      simp only [hn, List.any_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨q, hq, he⟩ => he.symm ▸ hq, fun h => ⟨p, h, rfl⟩⟩
    rw [← ht]
    cases anyF same b r <;> decide
  apply Bool.eq_iff_iff.mpr
  simp only [visit, visitAt, Bool.and_eq_true, inside_iff hx, point_eq hb, hm,
    decide_eq_true_eq, List.isEmpty_iff, empty_iff hr]
  cases t with
  | nil => simp [same_iff, point_eq hb, doors, point_eq (decode_pair_fields he.2).1]
  | cons q t => simp [first_point hr]

private def xy (a : Cell i) : Point := (a.1.val, a.2.val)

private theorem linked_iff (a b : Cell i) :
    linked (xy a) (xy b) = true ↔ (gridGraph i).Adj a b := by
  simp only [linked, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  simp [xy, gridGraph, SimpleGraph.pathGraph_adj, Fin.ext_iff]

private theorem path_sound {p : Point} {t : List Point} {n : ℕ}
    (h : passes (visitAt i) n (p :: t)) :
    ∃ a b : Cell i, xy a = p ∧ xy b = i.2.2.2.1 ∧
      ∃ W : (gridGraph i).Walk a b, W.IsPath ∧ W.support.map xy = p :: t := by
  induction t generalizing n p
  all_goals
    rw [passes] at h
    obtain ⟨h, ht⟩ := h
    simp only [visitAt, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hr, hc⟩, hn⟩, hf⟩ := h
    let a : Cell i := (⟨p.1, hr⟩, ⟨p.2, hc⟩)
  case nil =>
    exact ⟨a, a, rfl, of_decide_eq_true hf, .nil, .nil, rfl⟩
  case cons q t ih =>
    obtain ⟨b, d, hb, hd, W, hW, hw⟩ := ih ht
    have hadj : (gridGraph i).Adj a b := (linked_iff a b).mp (by rw [hb]; exact hf)
    refine ⟨a, d, rfl, hd, .cons hadj W, hW.cons ?_, ?_⟩
    · intro ha
      apply hn
      rw [← hw]
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
    · rw [SimpleGraph.Walk.support_cons, List.map_cons, hw]
      rfl

private theorem path_complete {a b : Cell i} (W : (gridGraph i).Walk a b) (hp : W.IsPath)
    (hb : xy b = i.2.2.2.1) (n : ℕ) : passes (visitAt i) n (W.support.map xy) := by
  induction W generalizing n with
  | @nil a =>
    simp [passes, visitAt, ← hb, xy]
  | @cons a b d h W ih =>
    obtain ⟨hw, hn⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp
    rw [SimpleGraph.Walk.support_cons, List.map_cons, passes]
    refine ⟨?_, ih hw hb _⟩
    have hh : W.support.head? = some b := by rw [List.head?_eq_some_head W.support_ne_nil]; simp
    have hm : xy a ∉ W.support.map xy := by
      intro ha
      obtain ⟨z, hz, he⟩ := List.mem_map.mp ha
      have : z = a := by simpa [xy, Prod.ext_iff, Fin.ext_iff] using he
      exact hn (this ▸ hz)
    simp only [visitAt, Bool.and_eq_true, decide_eq_true_eq, List.head?_map, hh, Option.map_some]
    exact ⟨⟨⟨a.1.isLt, a.2.isLt⟩, hm⟩, (linked_iff a b).mpr h⟩

/-! ### The verifier on raw input and certificate strings -/

private def check (x w : Bits) :=
  doorsOK x && !w.isEmpty && same (firstFrame w) (firstFrame (firstFrame (doors x))) &&
    every visit x w && every (clue true) w (firstFrame x) &&
    every (clue false) w (firstFrame (afterFrame x))

private def verify (q : Bits × Bits) :=
  (bitDecode (α := PathPuzzleInstance) q.1).isSome &&
    (bitDecode (α := List Point) q.2).isSome && check q.1 q.2

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hd : PolyDecodable Door :=
    polyDecodable_prod (polyDecodable_prod polyDecodable_nat polyDecodable_nat) polyDecodable_nat
  have hl := polyDecodable_list polyDecodable_nat
  have hi : PolyDecodable PathPuzzleInstance :=
    polyDecodable_prod hl (polyDecodable_prod hl (polyDecodable_prod hd hd))
  have hc := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have ha := (((hx.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame).comp
    polyFirstFrame
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyDoors hx) (polyNotB (hw.comp polyIsEmpty))) (polySame (hw.comp polyFirstFrame) ha))
      (polyEvery fastVisit hx hw)) (polyEvery (fastClue true) hw (hx.comp polyFirstFrame)))
      (polyEvery (fastClue false) hw ((hx.comp polyAfterFrame).comp polyFirstFrame)))
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

private theorem row_hits (l : List (Cell i)) (r : Fin i.1.length) :
    hits true (l.map xy) r.val = l.countP (fun a => a.1 = r) := by
  rw [hits, List.countP_map]
  apply congrArg (fun f => l.countP f)
  funext a
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, decide_eq_true_eq, Fin.ext_iff]
  rfl

private theorem col_hits (l : List (Cell i)) (c : Fin i.2.1.length) :
    hits false (l.map xy) c.val = l.countP (fun a => a.2 = c) := by
  rw [hits, List.countP_map]
  apply congrArg (fun f => l.countP f)
  funext a
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, decide_eq_true_eq, Fin.ext_iff]
  rfl

private theorem check_iff (hx : bitDecode x = some i) {l : List Point} (hw : bitDecode w = some l) :
    check x w = true ↔ WellFormed i ∧
      l.head? = some i.2.2.1.1 ∧ passes (visitAt i) 0 l ∧
      (∀ r : Fin i.1.length, hits true l r.val = i.1[r]) ∧
      ∀ c : Fin i.2.1.length, hits false l c.val = i.2.1[c] := by
  have h := decode_pair_fields hx
  have hc := decode_pair_fields h.2
  have hd := (decode_pair_fields (decode_pair_fields hc.2).1).1
  simp only [check, Bool.and_eq_true, doors_iff hx, Bool.not_eq_true', Bool.eq_false_iff,
    same_iff, doors, point_eq hd, every_iff hw (visit_reads hx),
    clues_iff true hw h.1, clues_iff false hw hc.1, and_assoc]
  cases l with
  | nil => simp [empty_iff hw]
  | cons p t => simp [first_point hw, empty_iff hw]

private theorem sound (hx : bitDecode x = some i) (hv : verify (x, w) = true) :
    WellFormed i ∧ PathPuzzleFeasible i := by
  simp only [verify, Bool.and_eq_true, Option.isSome_iff_exists] at hv
  obtain ⟨⟨-, l, hl⟩, h⟩ := hv
  obtain ⟨hi, ha, hp, hr, hc⟩ := (check_iff hx hl).mp h
  cases l with
  | nil => contradiction
  | cons p t =>
    obtain ⟨a, b, h₁, h₂, W, hW, he⟩ := path_sound hp
    refine ⟨hi, a, b, h₁.trans (Option.some.inj ha), h₂, W, hW, ?_, ?_⟩
    · intro r
      rw [← row_hits, he, hr]
    · intro c
      rw [← col_hits, he, hc]

private theorem complete (hx : bitDecode x = some i) (hi : WellFormed i) {a b : Cell i}
    (ha : xy a = i.2.2.1.1) (hb : xy b = i.2.2.2.1) (W : (gridGraph i).Walk a b) (hp : W.IsPath)
    (hr : ∀ r : Fin i.1.length, W.support.countP (fun v => v.1 = r) = i.1[r])
    (hc : ∀ c : Fin i.2.1.length, W.support.countP (fun v => v.2 = c) = i.2.1[c]) :
    verify (x, bitEncode (W.support.map xy)) = true := by
  simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
  apply (check_iff hx (bitDecode_bitEncode _)).mpr
  refine ⟨hi, ?_, path_complete W hp hb 0, ?_, ?_⟩
  · rw [List.head?_map, List.head?_eq_some_head W.support_ne_nil, W.head_support,
      Option.map_some, ha]
  · intro r
    rw [row_hits, hr]
  · intro c
    rw [col_hits, hc]

/-! ### A simple path has at most one entry per grid cell -/

private theorem certificate_length (hx : bitDecode x = some i) {a b : Cell i}
    {W : (gridGraph i).Walk a b} (hp : W.IsPath) :
    (bitEncode (W.support.map xy)).length ≤ x.length * x.length * (6 * x.length + 3) := by
  have hr := decoded_fst_list_length_le hx
  have hc := decoded_middle_list_length_le hx
  have len (l : List (Cell i)) :
      (bitEncode (l.map xy)).length ≤ l.length * (6 * x.length + 3) := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons a l ih =>
      have h₁ : (xy a).1.size ≤ x.length := Nat.size_le.mpr
        (lt_of_le_of_lt (a.1.isLt.le.trans hr) Nat.lt_two_pow_self)
      have h₂ : (xy a).2.size ≤ x.length := Nat.size_le.mpr
        (lt_of_le_of_lt (a.2.isLt.le.trans hc) Nat.lt_two_pow_self)
      change (delimit (bitEncode (xy a)) ++ bitEncode (l.map xy)).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
        List.length_cons, Nat.succ_mul l.length]
      omega
  have hcard : W.support.length ≤ i.1.length * i.2.1.length := by
    rw [SimpleGraph.Walk.length_support]
    simpa [Cell, Fintype.card_prod] using hp.length_lt
  exact (len W.support).trans (Nat.mul_le_mul_right _ (hcard.trans (Nat.mul_le_mul hr hc)))

/-- **PATH PUZZLE with complete row and column information belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem pathPuzzle_mem_NP :
    pathPuzzleDec ∈ Cslib.Complexity.NP := by
  classical
  open Polynomial in
    refine ⟨X * X * (C 6 * X + C 3), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PathPuzzleInstance) x with
  | none => simp [pathPuzzleDec, hx, verify]
  | some i =>
    simp only [pathPuzzleDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, a, b, ha, hb, W, hp, hr, hc⟩
      exact ⟨bitEncode (W.support.map xy), by simpa using certificate_length hx hp,
        complete hx hi ha hb W hp hr hc⟩
    · rintro ⟨w, -, hw⟩
      exact sound hx hw

end MetaMathlibExt.Complexity.NPComplete.PathPuzzle
