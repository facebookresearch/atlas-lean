/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TensorRankPrimeFieldDefs
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Data.Nat.Prime.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# TENSOR RANK over a prime field belongs to NP

With the prime fixed, a coefficient can be given by the length of a bit string.
The verifier tabulates unary products, concatenates them and counts modulo the prime
with a finite-state scan. Every string describes a decomposition: missing coordinates
have length zero. For completeness we use the least nonnegative representatives and
at most one term per pair of indices in the first two directions.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TensorRankPrimeField

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open Cslib.Complexity.Algebraic.MatrixMultiplicationExponent

private abbrev Instance := TensorRankPrimeFieldInstance
private abbrev Term (p : ℕ) (i : Instance) :=
  RankOneTrilinearTerm (ZMod p) (Fin (dim₁ i)) (Fin (dim₂ i)) (Fin (dim₃ i))

/-! ### Counting and indexing frames -/

private def count (x : Bits) := (frameMarks x).length
private def frames (xs : List Bits) := (xs.map delimit).flatten
private def indices (x : Bits) := frames ((List.range (count x)).map encodeNat)

private theorem count_decode {α : Type} [BitstringEncoding α] {x : Bits} {xs : List α}
    (h : bitDecode x = some xs) : count x = xs.length := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some xs at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [count, blocks_decode_sound hb, frameMarks_frames, List.length_replicate]
  exact (List.mapM_eq_some_iff_forall₂.mp hm).length_eq

private theorem at_decode {α : Type} [BitstringEncoding α] {x : Bits} {xs : List α}
    (h : bitDecode x = some xs) (j : Bits) {d : α} (hd : bitDecode [] = some d) :
    bitDecode (frameAt j x) = some (xs.getD (decodeNat j) d) := by
  by_cases hj : decodeNat j < xs.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact frameAt_decode h hj
  rw [List.getD_eq_default _ _ (not_lt.mp hj)]
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some xs at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have he := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
  simp only [frameAt, hb, List.getD_eq_default _ _ (he.trans_le (not_lt.mp hj)), hd]

private theorem first_decode {α : Type} [BitstringEncoding α] {x : Bits} {xs : List (List α)}
    (h : bitDecode x = some xs) : bitDecode (frameAt [] x) = some (xs.headD []) := by
  rw [at_decode h [] (d := []) rfl]
  cases xs <;> rfl

private theorem all_indices (P : Bits → Bits → Bool) (ctx x : Bits) {n : ℕ}
    (h : count x = n) :
    allF P ctx (indices x) = true ↔ ∀ j : Fin n, P ctx (encodeNat j) = true := by
  simp only [indices, frames, allF, undelimitBlocks_flatten_delimit, List.all_eq_true,
    List.forall_mem_map, List.mem_range, h, Fin.forall_iff]

private theorem polyLen : IsPolyTime fun x : Bits => encodeNat x.length := by
  convert CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame using 2 with x
  exact (firstFrame_delimit (encodeNat x.length) []).symm.trans (by simp)

private theorem polyMarks : IsPolyTime frameMarks := polyScan _ _ _

private theorem polyIndices {x : Bits → Bits} (hx : IsPolyTime x) :
    IsPolyTime fun s => indices (x s) := by
  have h := polyTabulate (f := fun j _ => delimit (encodeNat j.length)) (hx.comp polyMarks)
    (polyConst []) (polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength)
  simpa only [indices, count, frames, List.flatMap_def, List.map_map, Function.comp_def,
    List.length_replicate] using h

/-! ### Checking the shape and the entries -/

private def rowOK (p : ℕ) (d row : Bits) :=
  frameCountEq d row && allF (fun _ b => decide (decodeNat b < p)) [] row

private def sliceOK (p : ℕ) (ctx s : Bits) :=
  frameCountEq (firstFrame ctx) s && allF (rowOK p) (afterFrame ctx) s

private def shape (p : ℕ) (m : Bits) :=
  let s := frameAt [] m
  allF (sliceOK p) (delimit (encodeNat (count s)) ++ encodeNat (count (frameAt [] s))) m

private theorem shape_iff (p : ℕ) {m : Bits} {i : Instance} (hm : bitDecode m = some i.1) :
    shape p m = true ↔ WellFormed p i := by
  let test (row : List ℕ) := decide (row.length = dim₃ i) && row.all (fun x => decide (x < p))
  let check (s : List (List ℕ)) := decide (s.length = dim₂ i) && s.all test
  have he : shape p m = i.1.all check := by
    unfold shape
    apply allF_decode hm
    intro b s hs
    simp only [sliceOK, firstFrame_delimit, afterFrame_delimit, frameCountEq_decode hs,
      decode_encodeNat, count_decode (first_decode hm),
      count_decode (first_decode (first_decode hm)), check, dim₂_eq]
    congr 1
    apply allF_decode hs
    intro r row hr
    simp only [rowOK, test, dim₃_eq, frameCountEq_decode hr, decode_encodeNat]
    congr 1
    apply allF_decode hr
    intro a n hn
    rw [Option.some.inj hn]
  simp only [he, check, test, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, wellFormed_iff]

private theorem polyShape (p : ℕ) {m : Bits → Bits} (hm : IsPolyTime m) :
    IsPolyTime fun s => shape p (m s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hlt : IsPolyTime fun s => decide (decodeNat (afterFrame s) < p) := by
    simpa only [decode_encodeNat] using polyNatLt a (polyConst (encodeNat p))
  have hr : IsPolyTime fun s => rowOK p (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameCountEq f a)
      (polyAllF (P := fun _ b => decide (decodeNat b < p)) hlt (polyConst []) a)
  have hs : IsPolyTime fun s => sliceOK p (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameCountEq (f.comp f) a) (polyAllF hr (f.comp a) a)
  have h := polyFrameAt (polyConst []) hm
  exact polyAllF hs (polyPack ((h.comp polyMarks).comp polyLen)
    (((polyFrameAt (polyConst []) h).comp polyMarks).comp polyLen)) hm

/-! ### Evaluation of the certificate -/

private def readTerm (p : ℕ) (i : Instance) (t : Bits) : Term p i where
  left a := (frameAt (encodeNat a) (firstFrame t)).length
  middle b := (frameAt (encodeNat b) (firstFrame (afterFrame t))).length
  right c := (frameAt (encodeNat c) (afterFrame (afterFrame t))).length

private def terms (p : ℕ) (i : Instance) (w : Bits) :=
  (List.range (count w)).map fun j => readTerm p i (frameAt (encodeNat j) w)

private def product (a b c t : Bits) : ℕ :=
  (frameAt a (firstFrame t)).length * (frameAt b (firstFrame (afterFrame t))).length *
    (frameAt c (afterFrame (afterFrame t))).length

private def total (a b c w : Bits) : ℕ :=
  ((List.range (count w)).map fun j => product a b c (frameAt (encodeNat j) w)).sum

private theorem total_eq (p : ℕ) (i : Instance) (w : Bits) (a : Fin (dim₁ i))
    (b : Fin (dim₂ i)) (c : Fin (dim₃ i)) :
    (total (encodeNat a) (encodeNat b) (encodeNat c) w : ZMod p) =
      ((terms p i w).map fun t => t.eval a b c).sum := by
  simp only [total, terms, RankOneTrilinearTerm.eval, Nat.cast_list_sum, List.map_map,
    Function.comp_def, readTerm, product, Nat.cast_mul]

-- Multiplication of unary counts amounts to repeating one word for each bit of another.
private def repeatWord (x y : Bits) := (List.range x.length).flatMap fun _ => y

private theorem polyRepeat {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => repeatWord (x s) (y s) :=
  polyTabulate (f := fun _ z => z) hx hy polyAfterFrame

private theorem repeat_length (x y : Bits) : (repeatWord x y).length = x.length * y.length := by
  simp [repeatWord, List.length_flatMap, List.map_const', List.sum_replicate]

private theorem polyTotal {a b c w : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) (hw : IsPolyTime w) :
    ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s, (g s).length = total (a s) (b s) (c s) (w s) := by
  let body (j u : Bits) :=
    let v := afterFrame u
    let z := afterFrame v
    let t := frameAt (encodeNat j.length) (afterFrame z)
    repeatWord (repeatWord (frameAt (firstFrame u) (firstFrame t))
      (frameAt (firstFrame v) (firstFrame (afterFrame t))))
      (frameAt (firstFrame z) (afterFrame (afterFrame t)))
  have hbody : IsPolyTime fun s => body (firstFrame s) (afterFrame s) := by
    have f := polyFirstFrame
    have r := polyAfterFrame
    have v := r.comp r
    have z := v.comp r
    have t := polyFrameAt (f.comp polyLen) (z.comp r)
    exact polyRepeat (polyRepeat (polyFrameAt (r.comp f) (t.comp f))
      (polyFrameAt (v.comp f) ((t.comp r).comp f))) (polyFrameAt (z.comp f) ((t.comp r).comp r))
  refine ⟨_, polyTabulate (f := body) (hw.comp polyMarks)
    (polyPack ha (polyPack hb (polyPack hc hw))) hbody, fun s => ?_⟩
  simp only [List.length_flatMap, body, repeat_length, firstFrame_delimit, afterFrame_delimit,
    List.length_replicate, Function.comp_apply, total, product, count]

private theorem polyResidue (p : ℕ) [NeZero p] :
    IsPolyTime fun x : Bits => encodeNat (x.length : ZMod p).val := by
  let step (q : ZMod p) (_ : Bool) := (q + 1, ([] : Bits))
  let out (q : ZMod p) := encodeNat q.val
  have he (x : Bits) (q : ZMod p) : scan step out q x = out (q + x.length) := by
    induction x generalizing q with
    | nil => simp [scan]
    | cons b x ih => simp [scan, step, ih, add_comm, add_left_comm]
  convert polyScan step out (0 : ZMod p) using 2 with x
  rw [he, zero_add]

/-! ### Traversing all cells -/

-- At the innermost loop the context holds b, a, the tensor and the certificate.
private def cell (p : ℕ) (ctx c : Bits) : Bool :=
  let b := firstFrame ctx
  let a := firstFrame (afterFrame ctx)
  let rest := afterFrame (afterFrame ctx)
  let x := frameAt c (frameAt b (frameAt a (firstFrame rest)))
  decide (decodeNat x = (total a b c (afterFrame rest) : ZMod p).val)

private def row (p : ℕ) (ctx b : Bits) :=
  let m := firstFrame (afterFrame ctx)
  allF (cell p) (delimit b ++ ctx) (indices (frameAt [] (frameAt [] m)))

private def slice (p : ℕ) (ctx a : Bits) :=
  allF (row p) (delimit a ++ ctx) (indices (frameAt [] (firstFrame ctx)))

/-! ### The verifier

The input consists of an instance and a certificate of framed triples of vectors.
Each vector is a list of frames whose payload lengths give the coefficients modulo `p`.
The term count is the number of closing markers in the certificate; failed lookups
return empty payloads. The tests use `verify` directly on raw certificates.
-/

public def verify (p : ℕ) (q : List Bool × List Bool) : Bool :=
  let m := firstFrame q.1
  (bitDecode (α := TensorRankPrimeFieldInstance) q.1).isSome && shape p m &&
    !decide (decodeNat (afterFrame q.1) < count q.2) &&
    allF (slice p) (delimit m ++ q.2) (indices m)

private theorem polyCell (p : ℕ) [NeZero p] :
    IsPolyTime fun s => cell p (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have b := f.comp f
  have a := (f.comp r).comp f
  have rest := (f.comp r).comp r
  have x := polyFrameAt r (polyFrameAt b (polyFrameAt a (rest.comp f)))
  obtain ⟨g, hg, he⟩ := polyTotal a b r (rest.comp r)
  simpa only [cell, Function.comp_def, decode_encodeNat, he] using
    polyNatEq x (hg.comp (polyResidue p))

private theorem polyVerify (p : ℕ) [NeZero p] : IsPolyTime (verify p) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have z := polyConst ([] : Bits)
  have hrow : IsPolyTime fun s => row p (firstFrame s) (afterFrame s) :=
    polyAllF (polyCell p) (polyPack r f)
      (polyIndices (polyFrameAt z (polyFrameAt z ((f.comp r).comp f))))
  have hs : IsPolyTime fun s => slice p (firstFrame s) (afterFrame s) :=
    polyAllF hrow (polyPack r f) (polyIndices (polyFrameAt z (f.comp f)))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp hu
  have w := r.comp hu
  have m := x.comp f
  have hd : PolyDecodable Instance := polyDecodable_prod
    (polyDecodable_list (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
    polyDecodable_nat
  have hk : IsPolyTime fun s => decide (decodeNat (afterFrame (unframeBits (firstFrame s))) <
      count (unframeBits (afterFrame s))) := by
    convert polyNatLt (x.comp r) ((w.comp polyMarks).comp polyLen) using 2 with s
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    simp only [count, Function.comp_apply, decode_encodeNat]
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hd _ x) (polyShape p m))
    (polyNotB hk)) (polyAllF hs (polyPack m w) (polyIndices m))
  apply polyFromRaw h
  rintro ⟨a, b⟩
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [verify, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

private theorem entry_lt {p : ℕ} {i : Instance} (hi : WellFormed p i)
    (a : Fin (dim₁ i)) (b : Fin (dim₂ i)) (c : Fin (dim₃ i)) : entry i a b c < p := by
  have ha : a.val < i.1.length := a.isLt.trans_eq (dim₁_eq i)
  obtain ⟨hs, hr⟩ := (wellFormed_iff p i).mp hi _ (List.getElem_mem ha)
  have hb := b.isLt.trans_eq hs.symm
  obtain ⟨hl, hx⟩ := hr _ (List.getElem_mem hb)
  have hc := c.isLt.trans_eq hl.symm
  rw [entry_eq, List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb,
    List.getD_eq_getElem _ _ hc]
  exact hx _ (List.getElem_mem hc)

private theorem grid_iff {p : ℕ} [NeZero p] {i : Instance} {m : Bits}
    (hm : bitDecode m = some i.1) (hi : WellFormed p i) (w : Bits) :
    allF (slice p) (delimit m ++ w) (indices m) = true ↔
      ∀ a b c, tensor p i a b c = ((terms p i w).map fun t => t.eval a b c).sum := by
  rw [all_indices _ _ _ ((count_decode hm).trans (dim₁_eq i).symm)]
  apply forall_congr'
  intro a
  simp only [slice, firstFrame_delimit]
  rw [all_indices _ _ _ ((count_decode (first_decode hm)).trans (dim₂_eq i).symm)]
  apply forall_congr'
  intro b
  simp only [row, afterFrame_delimit, firstFrame_delimit]
  rw [all_indices _ _ _ ((count_decode (first_decode (first_decode hm))).trans (dim₃_eq i).symm)]
  apply forall_congr'
  intro c
  have hs := at_decode hm (encodeNat a) (d := []) rfl
  have hr := at_decode hs (encodeNat b) (d := []) rfl
  have hx := at_decode hr (encodeNat c) (d := 0) rfl
  rw [← total_eq, ← (ZMod.val_injective p).eq_iff, tensor_apply, ZMod.val_natCast,
    Nat.mod_eq_of_lt (entry_lt hi a b c)]
  simp only [cell, firstFrame_delimit, afterFrame_delimit, Option.some.inj hx,
    decode_encodeNat, entry_eq, decide_eq_true_eq]

private theorem verify_iff {p : ℕ} [NeZero p] {x : Bits} {i : Instance}
    (hx : bitDecode x = some i) (w : Bits) : verify p (x, w) = true ↔
    WellFormed p i ∧ count w ≤ i.2 ∧
      ∀ a b c, tensor p i a b c = ((terms p i w).map fun t => t.eval a b c).sum := by
  obtain ⟨hm, hk⟩ := decode_pair_fields hx
  simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    shape_iff (i := i) p hm, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    Option.some.inj hk, and_assoc]
  exact and_congr_right fun hi => and_congr_right fun _ => grid_iff hm hi w

/-! ### A short certificate -/

-- Fix the first two coordinates and put the entire remaining line in the third factor.
private theorem capped (p : ℕ) (i : Instance) (h : TensorRankPrimeFieldFeasible p i) :
    HasTrilinearRankAtMost (tensor p i) (min i.2 (dim₁ i * dim₂ i)) := by
  by_cases hr : i.2 ≤ dim₁ i * dim₂ i
  · rw [min_eq_left hr]
    exact (feasible_iff p i).mp h
  rw [min_eq_right (le_of_not_ge hr)]
  let line (j : Fin (dim₁ i) × Fin (dim₂ i)) : Term p i :=
    ⟨fun a => if a = j.1 then 1 else 0, fun b => if b = j.2 then 1 else 0, tensor p i j.1 j.2⟩
  refine ⟨Finset.univ.toList.map line, by simp, fun a b c => ?_⟩
  simp only [List.map_map, Finset.sum_map_toList, Function.comp_apply, line,
    RankOneTrilinearTerm.eval]
  rw [Finset.sum_eq_single (a, b)]
  · simp
  · rintro ⟨u, v⟩ _ hne
    by_cases hu : a = u
    · have hv : b ≠ v := fun hv => hne (Prod.ext hu.symm hv.symm)
      simp [hv]
    · simp [hu]
  · simp

private def vector {p n : ℕ} (v : Fin n → ZMod p) : Bits :=
  frames (List.ofFn fun j => List.replicate (v j).val false)

private def pack {p : ℕ} {i : Instance} (t : Term p i) : Bits :=
  delimit (vector t.left) ++ (delimit (vector t.middle) ++ vector t.right)

private def certificate {p : ℕ} {i : Instance} (ts : List (Term p i)) := frames (ts.map pack)

private theorem read_vector {p n : ℕ} [NeZero p] (v : Fin n → ZMod p) (j : Fin n) :
    ((frameAt (encodeNat j) (vector v)).length : ZMod p) = v j := by
  rw [vector, frames, frameAt, undelimitBlocks_flatten_delimit]
  simp [decode_encodeNat, List.getD_eq_getElem?_getD]

private theorem read_pack {p : ℕ} [NeZero p] {i : Instance} (t : Term p i) :
    readTerm p i (pack t) = t := by
  cases t
  simp only [readTerm, pack, firstFrame_delimit, afterFrame_delimit, read_vector]

private theorem count_certificate {p : ℕ} {i : Instance} (ts : List (Term p i)) :
    count (certificate ts) = ts.length := by
  rw [count, certificate, frames, frameMarks_frames, List.length_replicate, List.length_map]

private theorem read_certificate {p : ℕ} [NeZero p] {i : Instance} (ts : List (Term p i)) :
    terms p i (certificate ts) = ts := by
  rw [terms, count_certificate]
  apply List.ext_getElem (by simp)
  intro j _ hj
  simp only [List.getElem_map, List.getElem_range, certificate, frames, frameAt,
    undelimitBlocks_flatten_delimit, decode_encodeNat]
  simp [List.getD_eq_getElem?_getD, hj, read_pack]

private theorem frames_bound (xs : List Bits) (m : ℕ) (h : ∀ x ∈ xs, x.length ≤ m) :
    (frames xs).length ≤ xs.length * (2 * m + 1) := by
  induction xs with
  | nil => simp [frames]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [frames, List.map_cons, List.flatten_cons, List.length_append, length_delimit,
      List.length_cons, Nat.succ_mul] at ht ⊢
    omega

private theorem vector_bound {p n : ℕ} [NeZero p] (v : Fin n → ZMod p) :
    (vector v).length ≤ n * (2 * p + 1) := by
  unfold vector
  apply (frames_bound _ p ?_).trans
  · rw [List.length_ofFn]
  · rw [List.forall_mem_ofFn_iff]
    intro j
    rw [List.length_replicate]
    exact (v j).val_lt.le

private theorem certificate_bound {p : ℕ} [NeZero p] {x : Bits} {i : Instance}
    (hx : bitDecode x = some i) (ts : List (Term p i)) (ht : ts.length ≤ dim₁ i * dim₂ i) :
    (certificate ts).length ≤ x.length ^ 2 * (10 * (2 * p + 1) * x.length + 7) := by
  have hm := (decode_pair_fields hx).1
  have h₁ := (dim₁_eq i).trans_le (decoded_fst_list_length_le hx)
  have h₂ := (dim₂_eq i).trans_le (decoded_list_length_le (first_decode hm))
  have h₃ := (dim₃_eq i).trans_le (decoded_list_length_le (first_decode (first_decode hm)))
  have hfirst (s : Bits) : (firstFrame s).length ≤ s.length := by
    have := length_frames s
    omega
  have hz (s : Bits) : (frameAt [] s).length ≤ s.length := by
    cases he : undelimitBlocks s with
    | none => simp [frameAt, he]
    | some bs =>
      rw [frameAt, he]
      have hb := blocks_decode_sound he
      cases bs with
      | nil => simp
      | cons b bs =>
        change b.length ≤ s.length
        rw [hb]
        simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
        omega
  have hn := h₂.trans ((hz _).trans (hfirst x))
  have hk := h₃.trans ((hz _).trans ((hz _).trans (hfirst x)))
  have hpack (t : Term p i) : (pack t).length ≤ 5 * (2 * p + 1) * x.length + 3 := by
    have ha := (vector_bound t.left).trans (Nat.mul_le_mul_right _ h₁)
    have hb := (vector_bound t.middle).trans (Nat.mul_le_mul_right _ hn)
    have hc := (vector_bound t.right).trans (Nat.mul_le_mul_right _ hk)
    simp only [pack, List.length_append, length_delimit]
    nlinarith
  refine (frames_bound (ts.map pack) (5 * (2 * p + 1) * x.length + 3)
    (by simpa only [List.forall_mem_map] using fun t (_ : t ∈ ts) => hpack t)).trans ?_
  rw [List.length_map, sq]
  exact Nat.mul_le_mul (ht.trans (Nat.mul_le_mul h₁ hn)) (by nlinarith)

/-- **TENSOR RANK over the prime field `ZMod p` belongs to NP, for every prime `p`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem tensorRankPrimeField_mem_NP (p : ℕ) (hp : p.Prime) :
    tensorRankPrimeFieldDec p ∈ Cslib.Complexity.NP := by
  let : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨Polynomial.X ^ 2 * (Polynomial.C (10 * (2 * p + 1)) * Polynomial.X + Polynomial.C 7),
    verify p, polyVerify p, fun x => ?_⟩
  rw [dec_iff]
  constructor
  · rintro ⟨i, hx, hi, hf⟩
    obtain ⟨ts, ht, he⟩ := capped p i hf
    obtain ⟨hr, hd⟩ := le_min_iff.mp ht
    refine ⟨certificate ts, ?_, (verify_iff hx _).mpr ⟨hi, ?_, ?_⟩⟩
    · simpa using certificate_bound hx ts hd
    · rwa [count_certificate]
    · rwa [read_certificate]
  · rintro ⟨w, -, hv⟩
    have h := hv
    simp only [verify, Bool.and_eq_true] at h
    obtain ⟨i, hx⟩ := Option.isSome_iff_exists.mp h.1.1.1
    obtain ⟨hi, hk, he⟩ := (verify_iff hx w).mp hv
    exact ⟨i, hx, hi, (feasible_iff p i).mpr ⟨terms p i w, by simpa [terms] using hk, he⟩⟩

end MetaMathlibExt.Complexity.NPComplete.TensorRankPrimeField
