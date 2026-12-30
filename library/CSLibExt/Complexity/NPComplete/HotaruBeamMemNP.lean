/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HotaruBeamDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# HOTARU BEAM belongs to NP

Each certificate row gives one firefly's target index, rank and beam. Every firefly but the
first must have a neighbour of smaller rank, so all reach the first. Conversely, distances to
the first give suitable ranks. The interior positions of a beam inject into the grid, whose
unary dimensions bound the length of the beam by a quadratic in the input length.

An indexed counting loop over frames implements both bounded quantification and bend counting.
Its bound is a list length, never the value of a binary clue. The verifier rejects decoding
failures and compares decoded numbers, so it also handles noncanonical binary payloads.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HotaruBeam

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyDecode polyEncode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Point := ℕ × ℕ
private abbrev Cert := List (Point × List Point)

/-! ### Counting positions satisfying a test

A state holds the original context, the current index, the running count and the unconsumed
frames. Stop with `k` frames left: for bends we omit the last two positions. -/

private theorem polyInput : IsPolyTime (id : Bits → Bits) := polyDecode polyEncode

private def inc (x : Bits) := encodeNat (decodeNat x + 1)

private theorem polyInc {f : Bits → Bits} (h : IsPolyTime f) : IsPolyTime fun s => inc (f s) := by
  simpa only [decode_encodeNat, inc] using polyEncodeAdd h (polyConst (encodeNat 1))

private theorem inc_bound (x : Bits) : (inc x).length ≤ x.length + 2 := by
  have h := length_normalizeNat_le x
  rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at h
  rw [inc, BinaryNatEncoding.length_encodeNat, Nat.size_le, pow_succ]
  have := Nat.size_le.mp h
  omega

private def tick (k : ℕ) (p : Bits → Bool) (s : Bits) : Bits :=
  let c := firstFrame s
  let j := firstFrame (afterFrame s)
  let a := firstFrame (afterFrame (afterFrame s))
  let r := afterFrame (afterFrame (afterFrame s))
  if frameLt (encodeNat k) r then
    delimit c ++ (delimit (inc j) ++
      (delimit (if p (delimit c ++ j) then inc a else a) ++ afterFrame r))
  else s

private theorem polyTick (k : ℕ) {p : Bits → Bool} (hp : IsPolyTime p) :
    IsPolyTime (tick k p) := by
  have j := polyAfterFrame.comp polyFirstFrame
  have a := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have r := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  exact polyIte (polyFrameLt (polyConst (encodeNat k)) r)
    (polyPack polyFirstFrame (polyPack (polyInc j)
      (polyPack (polyIte ((polyPack polyFirstFrame j).comp hp) (polyInc a) a)
        (r.comp polyAfterFrame)))) polyInput

private theorem tick_bound (k : ℕ) (p : Bits → Bool) (s : Bits) :
    (bitEncode (tick k p s)).length ≤ (bitEncode s).length + 33 := by
  rw [length_bitEncode_bits, length_bitEncode_bits]
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (afterFrame (afterFrame s))
  have := length_afterFrame_le (afterFrame (afterFrame (afterFrame s)))
  have := inc_bound (firstFrame (afterFrame s))
  have := inc_bound (firstFrame (afterFrame (afterFrame s)))
  simp only [tick]
  split
  · simp only [List.length_append, length_delimit]
    split <;> omega
  · omega

private def tally (p : Bits → Bool) (c : Bits) (n : ℕ) : ℕ :=
  ((List.range n).filter fun j => p (delimit c ++ encodeNat j)).length

private def state (p : Bits → Bool) (c : Bits) (j : ℕ) (r : Bits) :=
  delimit c ++ (delimit (encodeNat j) ++ (delimit (encodeNat (tally p c j)) ++ r))

private theorem run (k : ℕ) (p : Bits → Bool) (c : Bits) (j t : ℕ) {r : Bits}
    {bs : List Bits} (hr : undelimitBlocks r = some bs) (ht : bs.length - k ≤ t) :
    firstFrame (afterFrame (afterFrame ((tick k p)^[t] (state p c j r)))) =
      encodeNat (tally p c (j + (bs.length - k))) := by
  by_cases h : k < bs.length
  · cases t with
    | zero => omega
    | succ t =>
      cases bs with
      | nil => simp at h
      | cons b bs =>
        obtain rfl := blocks_decode_sound hr
        let r' := (bs.map delimit).flatten
        have step : tick k p (state p c j (delimit b ++ r')) = state p c (j + 1) r' := by
          change undelimitBlocks (delimit b ++ r') = _ at hr
          simp only [tick, state, firstFrame_delimit, afterFrame_delimit, frameLt, hr,
            decode_encodeNat, decide_eq_true h, ↓reduceIte, inc, tally, List.range_succ,
            List.filter_append, List.length_append]
          cases e : p (delimit c ++ encodeNat j) <;> simp [e]
        change firstFrame (afterFrame (afterFrame ((tick k p)^[t + 1]
          (state p c j (delimit b ++ r'))))) = _
        simp only [List.length_cons] at ht h ⊢
        rw [Function.iterate_succ_apply, step, run k p c (j + 1) t
          (undelimitBlocks_flatten_delimit bs) (by omega)]
        congr 2
        omega
  · have hs : tick k p (state p c j r) = state p c j r := by simp [tick, state, frameLt, hr, h]
    rw [Function.iterate_fixed hs, Nat.sub_eq_zero_of_le (not_lt.mp h), Nat.add_zero]
    simp [state]
termination_by t

/-! ### Polynomial-time readers in a context

`src` presents a semantic environment by a raw string. It need not be a canonical encoding:
when a position is bound we simply frame the previous environment and append the index. -/

variable {S A B : Type} {src : S → Bits} [BitstringEncoding A] [BitstringEncoding B]

private structure Reader (src : S → Bits) (v : S → A) where
  raw : Bits → Bits
  poly : IsPolyTime raw
  spec : ∀ s, bitDecode (raw (src s)) = some (v s)

private structure Test (src : S → Bits) (P : S → Prop) where
  raw : Bits → Bool
  poly : IsPolyTime raw
  spec : ∀ s, raw (src s) = true ↔ P s

private def extend (src : S → Bits) (z : S × ℕ) := delimit (src z.1) ++ encodeNat z.2

private def Reader.up {v : S → A} (a : Reader src v) : Reader (extend src) fun z => v z.1 :=
  ⟨_, polyFirstFrame.comp a.poly, fun z => by simp [extend, a.spec]⟩

private def index (src : S → Bits) : Reader (extend src) Prod.snd :=
  ⟨_, polyAfterFrame, fun z => by rw [extend, afterFrame_delimit]; exact bitDecode_bitEncode _⟩

private def Reader.count {v : S → List A} (a : Reader src v) (k : ℕ)
    {p : Bits → Bool} (hp : IsPolyTime p) :
    Reader src fun s => tally p (src s) ((v s).length - k) := by
  have init : IsPolyTime fun s => state p s 0 (a.raw s) :=
    polyPack polyInput (polyPack (polyConst _) (polyPack (polyConst _) a.poly))
  have loop := (polyTick k hp).iterate 33 (tick_bound k p)
  refine ⟨_, (((init.comp loop).comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame,
    fun s => ?_⟩
  have h := a.spec s
  change (undelimitBlocks _).bind (List.mapM bitDecode) = some (v s) at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hl := blocks_length_le hb
  have ht : bs.length - k ≤ (bitEncode (state p (src s) 0 (a.raw (src s)))).length + 1 := by
    rw [length_bitEncode_bits]
    simp only [state, List.length_append]
    omega
  simp only [Function.comp_apply, run k p _ 0 _ hb ht, Nat.zero_add,
    length_eq_of_mapM_eq_some bitDecode hm]
  exact bitDecode_bitEncode _

private def Test.congr {P Q : S → Prop} (a : Test src P) (e : ∀ s, P s ↔ Q s) : Test src Q :=
  ⟨_, a.poly, fun s => (a.spec s).trans (e s)⟩

private def Test.and {P Q : S → Prop} (a : Test src P) (b : Test src Q) :
    Test src fun s => P s ∧ Q s :=
  ⟨_, combine Bool.and a.poly b.poly, fun s => by rw [Bool.and_eq_true, a.spec, b.spec]⟩

private def Test.or {P Q : S → Prop} (a : Test src P) (b : Test src Q) :
    Test src fun s => P s ∨ Q s :=
  ⟨_, combine Bool.or a.poly b.poly, fun s => by rw [Bool.or_eq_true, a.spec, b.spec]⟩

private def Test.neg {P : S → Prop} (a : Test src P) : Test src fun s => ¬P s :=
  ⟨_, polyNotB a.poly, fun s => by simp [← a.spec s]⟩

private def Test.imp {P Q : S → Prop} (a : Test src P) (b : Test src Q) :
    Test src fun s => P s → Q s := (a.neg.or b).congr fun _ => imp_iff_not_or.symm

private def Reader.fst {v : S → A × B} (a : Reader src v) : Reader src fun s => (v s).1 :=
  ⟨_, a.poly.comp polyFirstFrame, fun s => (decode_pair_fields (a.spec s)).1⟩

private def Reader.snd {v : S → A × B} (a : Reader src v) : Reader src fun s => (v s).2 :=
  ⟨_, a.poly.comp polyAfterFrame, fun s => (decode_pair_fields (a.spec s)).2⟩

private def Reader.cons {v : S → A} {l : S → List A} (a : Reader src v) (b : Reader src l) :
    Reader src fun s => v s :: l s :=
  ⟨_, polyPack a.poly b.poly, fun s => by rw [decode_list_delimit, a.spec, b.spec]; rfl⟩

private def Reader.bit {v : S → Bool} (a : Reader src v) : Test src fun s => v s = true :=
  ⟨_, polyHead a.poly, fun s => by rw [bool_eq_of_decode (a.spec s)]; rfl⟩

private def num (n : ℕ) : Reader src fun _ => n :=
  ⟨_, polyConst (bitEncode n), fun _ => bitDecode_bitEncode _⟩

private theorem Reader.nat {v : S → ℕ} (a : Reader src v) (s : S) :
    decodeNat (a.raw (src s)) = v s := Option.some.inj (a.spec s)

private def Reader.eq {u v : S → ℕ} (a : Reader src u) (b : Reader src v) :
    Test src fun s => u s = v s :=
  ⟨_, polyNatEq a.poly b.poly, fun s => by rw [decide_eq_true_eq, a.nat, b.nat]⟩

private def Reader.lt {u v : S → ℕ} (a : Reader src u) (b : Reader src v) :
    Test src fun s => u s < v s :=
  ⟨_, polyNatLt a.poly b.poly, fun s => by rw [decide_eq_true_eq, a.nat, b.nat]⟩

private def Reader.add {u v : S → ℕ} (a : Reader src u) (b : Reader src v) :
    Reader src fun s => u s + v s :=
  ⟨_, polyEncodeAdd a.poly b.poly, fun s => by rw [a.nat, b.nat]; exact bitDecode_bitEncode _⟩

private def Reader.get {l : S → List A} {j : S → ℕ} (a : Reader src l) (i : Reader src j)
    (d : A) : Reader src fun s => (l s).getD (j s) d := by
  refine ⟨_, polyIte (polyFrameLt i.poly a.poly) (polyFrameAt i.poly a.poly)
    (polyConst (bitEncode d)), fun s => ?_⟩
  rw [frameLt_decode (a.spec s), ← i.nat s]
  by_cases h : decodeNat (i.raw (src s)) < (l s).length
  · rw [ite_eq_left (decide_eq_true h), List.getD_eq_getElem _ _ h]
    exact frameAt_decode (a.spec s) h
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (not_lt.mp h), Option.getD_none, bitDecode_bitEncode]

private def Reader.len {l : S → List A} (a : Reader src l) (k : ℕ) :
    Reader src fun s => (l s).length - k := by
  have ht : IsPolyTime fun _ : Bits => true := polyHead (polyConst [true])
  have r := a.count k ht
  exact ⟨_, r.poly, fun s => by simpa [tally] using r.spec s⟩

private def Reader.all {l : S → List A} (a : Reader src l) (k : ℕ) {P : S × ℕ → Prop}
    (b : Test (extend src) P) : Test src fun s => ∀ j < (l s).length - k, P (s, j) := by
  refine ((a.count k b.neg.poly).eq (num 0)).congr fun s => ?_
  simp only [tally, List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_range]
  exact forall_congr' fun j => forall_congr' fun _ => by
    change b.neg.raw (extend src (s, j)) ≠ true ↔ _
    rw [Ne, b.neg.spec, not_not]

private def Reader.each {l : S → List A} (a : Reader src l) (d : A) {P : S → A → Prop}
    (b : Test (extend src) fun z => P z.1 ((l z.1).getD z.2 d)) :
    Test src fun s => ∀ x ∈ l s, P s x := by
  refine (a.all 0 b).congr fun s => ?_
  rw [Nat.sub_zero, List.forall_mem_iff_getElem]
  exact forall_congr' fun j => forall_congr' fun hj => by rw [List.getD_eq_getElem _ _ hj]

private def Reader.someIndex {l : S → List A} (a : Reader src l) {P : S × ℕ → Prop}
    (b : Test (extend src) P) : Test src fun s => ∃ j < (l s).length, P (s, j) :=
  (a.all 0 b.neg).neg.congr fun _ => by simp only [Nat.sub_zero, not_forall, not_not, exists_prop]

/-! ### Local checks -/

private def same {u v : S → Point} (a : Reader src u) (b : Reader src v) :
    Test src fun s => u s = v s :=
  ((a.fst.eq b.fst).and (a.snd.eq b.snd)).congr fun _ => Prod.ext_iff.symm

private def stepTest {u v : S → Point} {d : S → ℕ} (a : Reader src u) (b : Reader src v)
    (c : Reader src d) : Test src fun s => IsStep (u s) (v s) (d s) := by
  let right := (b.fst.eq (a.fst.add (num 1))).and (b.snd.eq a.snd)
  let up := (b.fst.eq a.fst).and (b.snd.eq (a.snd.add (num 1)))
  let left := ((b.fst.add (num 1)).eq a.fst).and (b.snd.eq a.snd)
  let down := (b.fst.eq a.fst).and ((b.snd.add (num 1)).eq a.snd)
  refine (((c.eq (num 0)).and right).or (((c.eq (num 1)).and up).or
    (((c.eq (num 2)).and left).or ((c.eq (num 3)).and down)))).congr fun s => ?_
  simp only [IsStep, Prod.ext_iff]

private def adjacentTest {u v : S → Point} (a : Reader src u) (b : Reader src v) :
    Test src fun s => Adjacent (u s) (v s) := by
  refine ((stepTest a b (num 0)).or ((stepTest a b (num 1)).or
    ((stepTest a b (num 2)).or (stepTest a b (num 3))))).congr fun s => ?_
  simp only [Adjacent, Nat.exists_lt_succ_right, Nat.not_lt_zero, false_and, exists_false,
    false_or, or_assoc]

private def chainTest {l : S → List Point} (a : Reader src l) :
    Test src fun s => List.IsChain Adjacent (l s) := by
  let j := index src
  refine (a.all 1 (adjacentTest (a.up.get j (0, 0))
    (a.up.get (j.add (num 1)) (0, 0)))).congr fun s => ?_
  rw [List.isChain_iff_getElem]
  refine forall_congr' fun i => ?_
  dsimp only
  rw [Nat.lt_sub_iff_add_lt]
  exact forall_congr' fun h => by
    rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ (show i < (l s).length by omega)]

private def bendCount {l : S → List Point} (a : Reader src l) :
    Reader src fun s => bends (l s) := by
  let j := index src
  let x := a.up.get j (0, 0)
  let y := a.up.get (j.add (num 1)) (0, 0)
  let z := a.up.get (j.add (num 2)) (0, 0)
  let turn := (((x.fst.add z.fst).eq (y.fst.add y.fst)).neg).or
    (((x.snd.add z.snd).eq (y.snd.add y.snd)).neg)
  let result := a.count 2 turn.poly
  refine ⟨_, result.poly, fun s => (result.spec s).trans (congrArg some ?_)⟩
  unfold tally bends
  refine congrArg List.length (List.filter_congr fun i _ => Bool.eq_iff_iff.mpr ?_)
  rw [decide_eq_true_eq, two_mul, two_mul]
  exact turn.spec (s, i)

private def inGrid {i : S → HotaruBeamInstance} {q : S → Point}
    (a : Reader src i) (b : Reader src q) :
    Test src fun s => (q s).1 < (i s).1.length ∧ (q s).2 < (i s).2.1.length :=
  (b.fst.lt (a.fst.len 0)).and (b.snd.lt (a.snd.fst.len 0))

private def beamTest {i : S → HotaruBeamInstance} {f g : S → Firefly} {l : S → List Point}
    (a : Reader src i) (b : Reader src f) (c : Reader src g) (d : Reader src l) :
    Test src fun s => BeamOK (i s) (f s) (g s) (l s) := by
  let path := b.fst.cons d
  let last := d.len 1
  let grid := d.each (0, 0) (P := fun s q => q.1 < (i s).1.length ∧ q.2 < (i s).2.1.length)
    (inGrid a.up (d.up.get (index src) (0, 0)))
  let flies := a.snd.snd
  let clear := d.all 1 (flies.up.each default
    (P := fun z h => (l z.1).getD z.2 (0, 0) ≠ h.1)
    (same (d.up.get (index src) (0, 0)).up (flies.up.up.get (index _) default).fst).neg)
  let nonempty := ((d.len 0).eq (num 0)).neg.congr (Q := fun s => l s ≠ [])
    fun _ => by simp only [Nat.sub_zero, List.length_eq_zero_iff, ne_eq]
  exact nonempty.and ((stepTest b.fst (d.get (num 0) (0, 0)) b.snd.fst).and
    ((chainTest path).and (grid.and (clear.and ((same (d.get last (0, 0)) c.fst).and
      ((stepTest c.fst (path.get last (0, 0)) c.snd.fst).neg.and
        (b.snd.snd.fst.bit.imp ((bendCount path).eq b.snd.snd.snd))))))))

private def distinctTest {l : S → List Firefly} (a : Reader src l) :
    Test src fun s => ((l s).map fun f => f.1).Nodup := by
  let i := index src
  let j := index (extend src)
  let eq := same (a.up.get i default).fst.up (a.up.up.get j default).fst
  refine (a.all 0 (a.up.all 0 (eq.imp (i.up.eq j)))).congr fun s => ?_
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h u v e
    simp only [List.getElem_map] at e
    have hu : u.val < (l s).length := by simpa using u.isLt
    have hv : v.val < (l s).length := by simpa using v.isLt
    apply Fin.ext
    apply h u hu v hv
    dsimp only
    rwa [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv]
  · intro h u hu v hv e
    have hh := @h ⟨u, by simpa using hu⟩ ⟨v, by simpa using hv⟩
    apply congrArg Fin.val ∘ hh
    simp only [Nat.sub_zero] at hu hv
    simpa only [List.getElem_map, List.getD_eq_getElem _ _ hu,
      List.getD_eq_getElem _ _ hv] using e

private def formedTest {i : S → HotaruBeamInstance} (a : Reader src i) :
    Test src fun s => WellFormed (i s) := by
  let flies := a.snd.snd
  let f := flies.up.get (index src) default
  let unnumbered := f.snd.snd.fst.bit.neg.congr (Q := fun z =>
    ((i z.1).2.2.getD z.2 default).2.2.1 = false) fun _ => by simp
  refine Test.and (a.fst.each false ?_) (Test.and (a.snd.fst.each false ?_)
    (Test.and (flies.each default ?_) (distinctTest flies)))
  · exact (a.fst.up.get (index src) false).bit
  · exact (a.snd.fst.up.get (index src) false).bit
  · exact ((inGrid a.up f.fst).and ((f.snd.fst.lt (num 4)).and
      (unnumbered.imp (f.snd.snd.snd.eq (num 0))))).congr fun _ => and_assoc

/-! ### The certificate predicate -/

private def row (c : Cert) (f : ℕ) := c.getD f ((0, 0), [])

private def Pass (i : HotaruBeamInstance) (c : Cert) : Prop :=
  WellFormed i ∧ 0 < i.2.2.length ∧
  (∀ f < i.2.2.length, (row c f).1.1 < i.2.2.length ∧
    BeamOK i (i.2.2.getD f default) (i.2.2.getD (row c f).1.1 default) (row c f).2) ∧
  (∀ f < i.2.2.length, ∀ g < i.2.2.length,
    ∀ j < (row c f).2.length - 1, ∀ k < (row c g).2.length - 1,
      (row c f).2.getD j (0, 0) = (row c g).2.getD k (0, 0) → f = g ∧ j = k) ∧
  (∀ f < i.2.2.length, f = 0 ∨ ∃ g < i.2.2.length,
    (row c g).1.2 < (row c f).1.2 ∧ ((row c f).1.1 = g ∨ (row c g).1.1 = f))

private def passTest {i : S → HotaruBeamInstance} {c : S → Cert}
    (a : Reader src i) (b : Reader src c) : Test src fun s => Pass (i s) (c s) := by
  let flies := a.snd.snd
  let f := index src
  let g := index (extend src)
  let j := index (extend (extend src))
  let k := index (extend (extend (extend src)))
  let x := b.up.get f ((0, 0), [])
  let y := b.up.up.get g ((0, 0), [])
  let beams := flies.all 0 ((x.fst.fst.lt (flies.up.len 0)).and
    (beamTest a.up (flies.up.get f default) (flies.up.get x.fst.fst default) x.snd))
  let separate := flies.all 0 (flies.up.all 0 (x.snd.up.all 1 (y.snd.up.all 1
    ((same (x.snd.up.up.up.get j.up (0, 0)) (y.snd.up.up.get k (0, 0))).imp
      ((f.up.up.up.eq g.up.up).and (j.up.eq k))))))
  let ranks := flies.all 0 ((f.eq (num 0)).or (flies.up.someIndex
    ((y.fst.snd.lt x.fst.snd.up).and ((x.fst.fst.up.eq g).or (y.fst.fst.eq f.up)))))
  exact (formedTest a).and (((num 0).lt (flies.len 0)).and (beams.and (separate.and ranks)))

private theorem sound {i : HotaruBeamInstance} {c : Cert} (h : Pass i c) :
    WellFormed i ∧ HotaruBeamFeasible i := by
  obtain ⟨hw, hn, hb, hs, hr⟩ := h
  let t (f : Fin i.2.2.length) : Fin i.2.2.length := ⟨(row c f).1.1, (hb f f.isLt).1⟩
  refine ⟨hw, fun f => (row c f).2, t, fun f => ?_, fun f g j hj k hk e => ?_, ?_⟩
  · have ok := (hb f f.isLt).2
    rw [List.getD_eq_getElem _ _ f.isLt, List.getD_eq_getElem _ _ (hb f f.isLt).1] at ok
    exact ok
  · obtain ⟨e₁, e₂⟩ := hs f f.isLt g g.isLt j hj k hk e
    exact ⟨Fin.ext e₁, e₂⟩
  · let G := SimpleGraph.fromRel fun f g => t f = g
    let root : Fin i.2.2.length := ⟨0, hn⟩
    have reach (f : Fin i.2.2.length) : G.Reachable f root := by
      induction f using (measure fun u : Fin i.2.2.length => (row c u).1.2).wf.induction with
      | h f ih =>
        rcases hr f f.isLt with e | ⟨g, hg, lt, edge⟩
        · exact (Fin.ext e : f = root) ▸ SimpleGraph.Reachable.refl _
        · let v : Fin i.2.2.length := ⟨g, hg⟩
          have adj : G.Adj f v := by
            refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨?_, edge.imp Fin.ext Fin.ext⟩
            intro e
            exact (ne_of_lt lt) (congrArg (fun u : Fin i.2.2.length => (row c u).1.2) e.symm)
          exact adj.reachable.trans (ih v lt)
    let _ : Nonempty (Fin i.2.2.length) := ⟨root⟩
    exact ⟨fun f g => (reach f).trans (reach g).symm⟩

/-! ### A short certificate for every solution -/

private def rowBound (n : ℕ) := 12 * n + 7 + 2 * ((n * n + 1) * (6 * n + 3))

private theorem short (c : Cert) (n : ℕ)
    (h : ∀ r ∈ c, r.1.1 < n ∧ r.1.2 < n ∧ r.2.length ≤ n * n + 1 ∧
      ∀ q ∈ r.2, q.1 < n ∧ q.2 < n) :
    (bitEncode c).length ≤ c.length * rowBound n := by
  induction c with
  | nil => exact Nat.zero_le _
  | cons r c ih =>
    obtain ⟨ht, hr, hl, hq⟩ := h r List.mem_cons_self
    have hp := (GraphColoring.Verification.witness_length_le r.2 n hq).trans
      (Nat.mul_le_mul_right _ hl)
    have ht' := Nat.size_le.mpr (ht.trans Nat.lt_two_pow_self)
    have hr' := Nat.size_le.mpr (hr.trans Nat.lt_two_pow_self)
    have hc := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    change (delimit (delimit (bitEncode r.1) ++ bitEncode r.2) ++ bitEncode c).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.succ_mul]
    unfold rowBound at hc ⊢
    omega

private theorem beam_bound (n : ℕ) (l : List Point) (hq : ∀ q ∈ l, q.1 < n ∧ q.2 < n)
    (h : ∀ j < l.length - 1, ∀ k < l.length - 1, l.getD j (0, 0) = l.getD k (0, 0) → j = k) :
    l.length ≤ n * n + 1 := by
  let q (j : Fin (l.length - 1)) := l.getD j (0, 0)
  have bounds (j : Fin (l.length - 1)) : (q j).1 < n ∧ (q j).2 < n := by
    apply hq
    unfold q
    rw [List.getD_eq_getElem _ _ (show j.val < l.length by omega)]
    exact List.getElem_mem _
  let pos (j : Fin (l.length - 1)) : Fin n × Fin n :=
    (⟨_, (bounds j).1⟩, ⟨_, (bounds j).2⟩)
  have hinj : Function.Injective pos := by
    intro j k e
    apply Fin.ext
    apply h j j.isLt k k.isLt
    exact congrArg (fun p : Fin n × Fin n => (p.1.val, p.2.val)) e
  have := Fintype.card_le_of_injective pos hinj
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  omega

private theorem complete {x : Bits} {i : HotaruBeamInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : HotaruBeamFeasible i) :
    ∃ c, Pass i c ∧ (bitEncode c).length ≤ x.length * rowBound x.length := by
  obtain ⟨beam, t, hb, hs, hc⟩ := hf
  let G := SimpleGraph.fromRel fun f g => t f = g
  obtain ⟨v⟩ := hc.nonempty
  have hn := Nat.zero_lt_of_lt v.isLt
  let root : Fin i.2.2.length := ⟨0, hn⟩
  let entry (f : Fin i.2.2.length) := (((t f).val, G.dist f root), beam f)
  let c := List.ofFn entry
  have row_eq (j : ℕ) (hj : j < i.2.2.length) : row c j = entry ⟨j, hj⟩ := by
    rw [row, List.getD_eq_getElem _ _ (show j < c.length by simpa [c] using hj)]
    exact List.getElem_ofFn _
  refine ⟨c, ⟨hw, hn, ?_, ?_, ?_⟩, ?_⟩
  · intro j hj
    let f : Fin i.2.2.length := ⟨j, hj⟩
    rw [row_eq j hj, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (t f).isLt]
    exact ⟨(t f).isLt, hb f⟩
  · intro j hj k hk
    rw [row_eq j hj, row_eq k hk]
    intro a ha b hb e
    obtain ⟨eq, rfl⟩ := hs ⟨j, hj⟩ ⟨k, hk⟩ a ha b hb e
    exact ⟨congrArg Fin.val eq, rfl⟩
  · intro j hj
    by_cases he : j = 0
    · exact .inl he
    let f : Fin i.2.2.length := ⟨j, hj⟩
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist f root
    have pos : 0 < p.length := hp.symm ▸ hc.pos_dist_of_ne (fun e => he (congrArg Fin.val e))
    have adj := p.adj_snd (SimpleGraph.Walk.not_nil_iff_lt_length.mpr pos)
    refine .inr ⟨p.snd, p.snd.isLt, ?_⟩
    rw [row_eq j hj, row_eq p.snd p.snd.isLt]
    refine ⟨?_, ((SimpleGraph.fromRel_adj _ _ _).mp adj).2.imp
      (congrArg Fin.val) (congrArg Fin.val)⟩
    change G.dist p.snd root < G.dist f root
    apply lt_of_le_of_lt (G.dist_le p.tail)
    rw [SimpleGraph.Walk.length_tail, ← hp]
    omega
  · have hn' : i.2.2.length ≤ x.length := by
      obtain ⟨p, r, rfl, _, hr⟩ := decoded_pair_parts hx
      exact (decoded_snd_list_length_le hr).trans (by simp)
    apply le_trans (short c x.length ?_) (Nat.mul_le_mul_right _ (by simpa [c] using hn'))
    intro r hr
    obtain ⟨f, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist f root
    have hd : G.dist f root < i.2.2.length := by
      simpa only [Fintype.card_fin, hp] using (p.isPath_of_length_eq_dist hp).length_lt
    have grid (q : Point) (hq : q ∈ beam f) : q.1 < x.length ∧ q.2 < x.length := by
      obtain ⟨h₁, h₂⟩ := (hb f).2.2.2.1 q hq
      exact ⟨h₁.trans_le (decoded_fst_list_length_le hx),
        h₂.trans_le (decoded_middle_list_length_le hx)⟩
    exact ⟨(t f).isLt.trans_le hn', hd.trans_le hn',
      beam_bound _ _ grid (fun j hj k hk e => (hs f f j hj k hk e).2), grid⟩

/-! ### The verifier on bit strings -/

private structure Input where
  x : Bits
  w : Bits
  i : HotaruBeamInstance
  c : Cert
  hx : bitDecode x = some i
  hw : bitDecode w = some c

private def check : Test (fun z : Input => delimit z.x ++ z.w) fun z => Pass z.i z.c :=
  passTest (i := Input.i) (c := Input.c)
    ⟨_, polyFirstFrame, fun z => by rw [firstFrame_delimit]; exact z.hx⟩
    ⟨_, polyAfterFrame, fun z => by rw [afterFrame_delimit]; exact z.hw⟩

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := HotaruBeamInstance) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    check.raw (delimit q.1 ++ q.2)

private theorem verify_iff {x w : Bits} {i : HotaruBeamInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = true ↔ Pass i c := by
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and]
  exact check.spec ⟨x, w, i, c, hx, hw⟩

private theorem polyVerify : IsPolyTime verify := by
  have point := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have fly := polyDecodable_prod point (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_bool polyDecodable_nat))
  have bits := polyDecodable_list polyDecodable_bool
  have inst := polyDecodable_prod bits (polyDecodable_prod bits (polyDecodable_list fly))
  have cert := polyDecodable_list (polyDecodable_prod point (polyDecodable_list point))
  have un : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp un
  have w := polyAfterFrame.comp un
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (cert _ w))
    ((polyPack x w).comp check.poly)) fun ⟨a, b⟩ => ?_
  have pair : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [Function.comp_apply, pair, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

open Polynomial in
/-- **HOTARU BEAM belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem hotaruBeam_mem_NP :
    hotaruBeamDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨X * (C 12 * X + C 7 + C 2 * ((X * X + 1) * (C 6 * X + C 3))),
    verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HotaruBeamInstance) x with
  | none => simp [hotaruBeamDec, hx, verify]
  | some i =>
    simp only [hotaruBeamDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa [rowBound] using hl,
        (verify_iff hx (bitDecode_bitEncode c)).mpr hc⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c => exact sound ((verify_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.HotaruBeam
