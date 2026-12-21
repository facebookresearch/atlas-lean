/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StaffSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum
import MathlibExt.Computability.BinaryNatEncoding

/-!
# STAFF SCHEDULING belongs to NP

This module proves `staffScheduling_mem_NP`: the decision problem STAFF SCHEDULING belongs to NP.

A certificate for an instance with schedules $c_1, \dots, c_r$ of $m$ periods and requirements
$R_0, \dots, R_{m-1}$ gives, in binary, a number $f_i$ of workers for each schedule $c_i$, the
total $\sum_i f_i$, and one row for each period $j < m$: the index $j$, the bits $c_{1, j}, \dots,
c_{r, j}$ of the schedules at $j$, and the coverage $T_j = \sum_{i : c_{i, j} = 1} f_i$. For a
yes-instance with $n$ workers every $f_i$, $T_j$ and the total is at most $n$, so the certificate
has length $O(|x|^2)$ for an instance $x$.

The verifier reads the instance and the certificate as raw bit strings, with the frame loops of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`: comparisons of binary numbers (`polyNatLt`),
checks on every frame (`polyAllF`) and on two lists of frames in step (`polyAll2`), the frame at a
binary index (`polyFrameAt`) and counts of frames (`polyFrameCountEq`). It checks that the instance
decodes and is well formed. The SUBSET-SUM certificate check
`Cslib.Complexity.Karp.SSVerify.ssCheck` does all the arithmetic: given a list of numbers, a target
and a mask, it checks that the numbers that the mask selects sum to the target. With the mask of
all ones it checks the total, which must be at most $n$. There must be $m$ rows, pairwise distinct
(`Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`), and each row must be the row at the
index it names: distinct rows then name their own positions, so the row at position $j$ names $j$.
In each row, the bits must be the bits of the schedules at its index, `ssCheck` checks that the
numbers of workers they select sum to its coverage, and the coverage must be at least the
requirement at its index.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StaffScheduling

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Computability (decodeNat encodeNat)
open Cslib.Complexity.Karp (encodeSS isPolyTime_ssCheck)
open Cslib.Complexity.Karp.SSVerify (ssCheck pick)

/-! ### Fields of raw tuples -/

-- The fields of a raw tuple `delimit a ++ (delimit b ++ (delimit c ++ (delimit d ++ e)))`, read
-- with `firstFrame` and `afterFrame`.
local notation "fld0 " s:max => firstFrame s
local notation "fld1 " s:max => firstFrame (afterFrame s)
local notation "fld2 " s:max => firstFrame (afterFrame (afterFrame s))
local notation "fld3 " s:max => firstFrame (afterFrame (afterFrame (afterFrame s)))
local notation "rest2 " s:max => afterFrame (afterFrame s)
local notation "rest3 " s:max => afterFrame (afterFrame (afterFrame s))
local notation "rest4 " s:max => afterFrame (afterFrame (afterFrame (afterFrame s)))

private theorem fields_tuple (a b c d e : List Bool) :
    fld0 (delimit a ++ (delimit b ++ (delimit c ++ (delimit d ++ e)))) = a ∧
      fld1 (delimit a ++ (delimit b ++ (delimit c ++ (delimit d ++ e)))) = b ∧
      fld2 (delimit a ++ (delimit b ++ (delimit c ++ (delimit d ++ e)))) = c ∧
      fld3 (delimit a ++ (delimit b ++ (delimit c ++ (delimit d ++ e)))) = d ∧
      rest4 (delimit a ++ (delimit b ++ (delimit c ++ (delimit d ++ e)))) = e := by
  simp

/-! ### Raw schedules -/

private theorem encode_cons (b : Bool) (c : List Bool) :
    bitEncode (b :: c) = true :: b :: false :: bitEncode c := rfl

-- Keep, of the raw encoding of a schedule, the frames of its true bits.
private def trueStep : Fin 4 → Bool → Fin 4 × List Bool
  | 0, _ => (1, [])
  | 1, b => (if b then 2 else 3, [])
  | 2, _ => (0, [true, true, false])
  | _, _ => (0, [])

private def trues (s : List Bool) : List Bool := scan trueStep (fun _ => []) 0 s

private theorem trues_encode (c : List Bool) : trues (bitEncode c) = bitEncode (c.filter id) := by
  induction c with
  | nil => rfl
  | cons b c ih =>
    rw [encode_cons]
    cases b
    · simpa [trues, scan, trueStep] using ih
    · simp only [trues] at ih
      simp [trues, scan, trueStep, ih, encode_cons]

-- A list decodes only from the encoding of its value when its entries do.
private theorem eq_encode_of_decode_list {α : Type} [BitstringEncoding α]
    (henc : ∀ (p : List Bool) (a : α), bitDecode p = some a → p = bitEncode a)
    {x : List Bool} {as : List α} (h : bitDecode (α := List α) x = some as) :
    x = bitEncode as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  change (bs.map delimit).flatten = ((as.map bitEncode).map delimit).flatten
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hb hm
  induction hf with
  | nil => rfl
  | cons hba _ ih =>
    rw [List.map_cons, List.flatten_cons, ih, henc _ _ hba]
    rfl

/-! ### Well-formedness on raw instances -/

-- The checks of one raw schedule `c` in the context `delimit m ++ k`: `c` has `m` bits, `k` of
-- them true.
private def schedOK (ctx c : List Bool) : Bool :=
  frameCountEq (firstFrame ctx) c && frameCountEq (afterFrame ctx) (trues c)

/-- Well-formedness of a raw instance `delimit m ++ (delimit k ++ (delimit C ++ (delimit R ++
n)))`. -/
private def wfRaw (x : List Bool) : Bool :=
  decide (decodeNat [] < decodeNat (fld0 x)) && decide (decodeNat [] < decodeNat (fld1 x)) &&
    !decide (decodeNat (fld0 x) < decodeNat (fld1 x)) &&
    allF schedOK (delimit (fld0 x) ++ fld1 x) (fld2 x) && frameCountEq (fld0 x) (fld3 x)

private theorem polyWfRaw : IsPolyTime wfRaw := by
  have hP : IsPolyTime fun s => schedOK (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameCountEq (polyFirstFrame.comp polyFirstFrame) polyAfterFrame)
      (polyFrameCountEq (polyFirstFrame.comp polyAfterFrame)
        (polyAfterFrame.comp (polyScan _ _ _)))
  have h0 : IsPolyTime fun s => fld0 s := polyFirstFrame
  have h1 : IsPolyTime fun s => fld1 s := polyAfterFrame.comp polyFirstFrame
  have h2 : IsPolyTime fun s => fld2 s := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have h3 : IsPolyTime fun s => fld3 s :=
    ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyNatLt (polyConst []) h0) (polyNatLt (polyConst []) h1))
    (polyNotB (polyNatLt h0 h1))) (polyAllF hP (polyPack h0 h1) h2)) (polyFrameCountEq h0 h3)

private theorem count_true_eq (c : List Bool) : c.count true = (c.filter id).length := by
  rw [List.count_eq_length_filter]
  congr 2

private theorem wfRaw_iff (mR kR nR : List Bool) (cs rr : List (List Bool)) :
    wfRaw (delimit mR ++ (delimit kR ++ (delimit (bitEncode cs) ++
        (delimit (rr.map delimit).flatten ++ nR)))) = true ↔
      WellFormed (decodeNat mR, decodeNat kR, cs, rr.map decodeNat, decodeNat nR) := by
  obtain ⟨h0, h1, h2, h3, -⟩ := fields_tuple mR kR (bitEncode cs) (rr.map delimit).flatten nR
  have hall : allF schedOK (delimit mR ++ kR) (bitEncode cs) =
      cs.all fun c => decide (c.length = decodeNat mR) &&
        decide ((c.filter id).length = decodeNat kR) := by
    refine allF_decode (bitDecode_bitEncode cs) fun b c hb => ?_
    rw [eq_encode_of_decode_list (fun _ _ h => bool_eq_of_decode h) hb]
    simp only [schedOK, firstFrame_delimit, afterFrame_delimit, trues_encode]
    rw [frameCountEq_decode (bitDecode_bitEncode c),
      frameCountEq_decode (bitDecode_bitEncode (c.filter id))]
  have hRR : bitDecode (α := List ℕ) (rr.map delimit).flatten = some (rr.map decodeNat) := by
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat, undelimitBlocks_flatten_delimit]
    rfl
  simp only [wfRaw, h0, h1, h2, h3, hall, frameCountEq_decode hRR, WellFormed, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.all_eq_true,
    List.length_map, count_true_eq, show decodeNat [] = 0 from rfl]
  tauto

/-! ### Equality of raw strings and frames at an index -/

/-- Equality of two raw strings, decided by the frame-multiplicity check on their two frames. -/
private def eqRaw (a b : List Bool) : Bool := countCheck true (delimit a ++ delimit b) [true, true]

private theorem eqRaw_eq (a b : List Bool) : eqRaw a b = decide (a = b) := by
  have h : delimit a ++ delimit b = ([a, b].map delimit).flatten := by simp
  rw [eqRaw, h, countCheck, undelimitBlocks_flatten_delimit]
  by_cases hab : a = b
  · subst hab
    simp
  · simp [hab, Ne.symm hab, List.count_cons]

private theorem polyEqRaw {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => eqRaw (f s) (g s) :=
  (polyPair (polyPack hf (hg.comp polyDelimit)) (polyConst [true, true])).comp
    (isPolyTime_countCheck true)

private theorem frameAt_frames (j : List Bool) (ps : List (List Bool)) :
    frameAt j (ps.map delimit).flatten = ps.getD (decodeNat j) [] := by
  simp [frameAt, undelimitBlocks_flatten_delimit]

-- The raw encoding of a bit list has the frame `[b]` for each bit `b`.
private theorem encode_bits (c : List Bool) :
    bitEncode c = ((c.map fun b => [b]).map delimit).flatten := rfl

-- The frame at an index `j < |c|` of the raw encoding of a schedule `c` is its bit at `j`.
private theorem frameAt_encode {c j : List Bool} (hj : decodeNat j < c.length) :
    frameAt j (bitEncode c) = [c.getD (decodeNat j) false] := by
  rw [encode_bits, frameAt_frames, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getD_eq_getElem _ _ hj]

-- Frames whose multiplicities are below `2` are distinct.
private theorem all_count_iff_nodup (L : List (List Bool)) :
    (L.all fun s => decide ([true, true].length ≤ L.count s) == false) = true ↔ L.Nodup := by
  rw [List.all_eq_true, List.nodup_iff_count_le_one]
  constructor
  · intro h a
    by_cases ha : a ∈ L
    · have := h a ha
      simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not,
        not_le] at this
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
    omega

private theorem getElem_mem_zip {α β : Type} (l₁ : List α) (l₂ : List β) {i : ℕ}
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) : (l₁[i], l₂[i]) ∈ l₁.zip l₂ := by
  have hi : i < (l₁.zip l₂).length := by simp [h₁, h₂]
  simpa [List.getElem_zip] using List.getElem_mem hi

-- The fields of a raw row `delimit j ++ (delimit D ++ T)`.
private theorem fields_row (j D T : List Bool) :
    fld0 (delimit j ++ (delimit D ++ T)) = j ∧ fld1 (delimit j ++ (delimit D ++ T)) = D ∧
      rest2 (delimit j ++ (delimit D ++ T)) = T := by
  simp

-- The fields of a raw tuple `delimit a ++ (delimit b ++ (delimit c ++ d))`.
private theorem fields_triple (a b c d : List Bool) :
    fld0 (delimit a ++ (delimit b ++ (delimit c ++ d))) = a ∧
      fld1 (delimit a ++ (delimit b ++ (delimit c ++ d))) = b ∧
      fld2 (delimit a ++ (delimit b ++ (delimit c ++ d))) = c ∧
      rest3 (delimit a ++ (delimit b ++ (delimit c ++ d))) = d := by
  simp

/-! ### Decoding raw instances -/

-- A decoded instance is read off its raw fields.
private theorem raw_of_decode {x : List Bool} {i : StaffSchedulingInstance}
    (h : bitDecode x = some i) :
    ∃ (mR kR nR : List Bool) (cs rr : List (List Bool)),
      x = delimit mR ++ (delimit kR ++ (delimit (bitEncode cs) ++
        (delimit (rr.map delimit).flatten ++ nR))) ∧
      i = (decodeNat mR, decodeNat kR, cs, rr.map decodeNat, decodeNat nR) := by
  obtain ⟨m, k, cs, R, n⟩ := i
  obtain ⟨mR, y, rfl, hm, hy⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  obtain ⟨kR, z, rfl, hk, hz⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hy
  obtain ⟨CR, u, rfl, hC, hu⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hz
  obtain ⟨RR, nR, rfl, hR, hn⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hu
  have hCR : CR = bitEncode cs :=
    eq_encode_of_decode_list
      (fun _ _ h => eq_encode_of_decode_list (fun _ _ h => bool_eq_of_decode h) h) hC
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hR
  obtain ⟨rr, hrr, rfl⟩ := Option.map_eq_some_iff.mp hR
  refine ⟨mR, kR, nR, cs, rr, ?_, ?_⟩
  · rw [hCR, ← Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hrr]
  · have hnat (p : List Bool) : bitDecode (α := ℕ) p = some (decodeNat p) := rfl
    rw [Option.some.inj ((hnat mR).symm.trans hm), Option.some.inj ((hnat kR).symm.trans hk),
      Option.some.inj ((hnat nR).symm.trans hn)]

/-! ### The SUBSET-SUM check on raw numbers -/

-- `ssCheck` on a raw target `p` and raw numbers `FL`.
private theorem ssCheck_delimit (p FL mask : List Bool) :
    ssCheck (delimit p ++ FL) mask = true ↔
      ∃ as : List ℕ, FL = bitEncode as ∧ p = encodeNat (pick as mask).sum := by
  have hss (as : List ℕ) (t : ℕ) : encodeSS as t = delimit (encodeNat t) ++ bitEncode as := by
    change _ = delimit (encodeNat t) ++ ((as.map encodeNat).map delimit).flatten
    simp [encodeSS, List.flatMap_def, List.map_map, Function.comp_def]
  constructor
  · intro h
    unfold ssCheck at h
    cases hd : Cslib.Complexity.Karp.SSVerify.decodeSS (delimit p ++ FL) with
    | none => rw [hd] at h; exact absurd h (by simp)
    | some a =>
      obtain ⟨as, t⟩ := a
      rw [hd] at h
      have he := Cslib.Complexity.Karp.SSVerify.decodeSS_eq_some.mp hd
      rw [hss] at he
      have hu := congrArg undelimit he
      rw [undelimit_delimit, undelimit_delimit] at hu
      obtain ⟨hp, hF⟩ := Prod.mk.inj (Option.some.inj hu)
      refine ⟨as, hF.symm, ?_⟩
      rw [← hp, eq_of_beq h]
  · rintro ⟨as, rfl, rfl⟩
    rw [← hss, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]

private theorem pick_nil_mask : ∀ as : List ℕ, pick as [] = []
  | [] => rfl
  | _ :: as => by simpa [pick] using pick_nil_mask as

-- The numbers that a mask selects, summed as in `StaffSchedulingFeasible`.
private theorem sum_pick_map {α : Type} (g : α → Bool) : ∀ (cs : List α) (fs : List ℕ),
    (pick fs (cs.map g)).sum =
      ∑ i : Fin cs.length, fs.getD i 0 * (if g (cs.get i) then 1 else 0)
  | [], fs => by simp [pick_nil_mask]
  | c :: cs, [] => by simp [pick]
  | c :: cs, a :: fs => by
    have h := sum_pick_map g cs fs
    change (pick (a :: fs) (g c :: cs.map g)).sum = ∑ i : Fin (cs.length + 1),
      (a :: fs).getD i 0 * (if g ((c :: cs).get i) then 1 else 0)
    rw [Cslib.Complexity.Karp.SSVerify.sum_pick_cons, Fin.sum_univ_succ]
    simp only [List.headD_cons, List.tail_cons, h, Fin.val_zero, List.getD_cons_zero,
      Fin.val_succ, List.getD_cons_succ, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ]
    congr 1
    by_cases hc : g c = true <;> simp [hc]

private theorem sum_getD_le : ∀ (L : ℕ) (fs : List ℕ), ∑ i : Fin L, fs.getD i 0 ≤ fs.sum
  | 0, _ => by simp
  | L + 1, [] => by simp
  | L + 1, a :: fs => by
    rw [Fin.sum_univ_succ]
    have := sum_getD_le L fs
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ,
      List.sum_cons]
    omega

/-! ### The periods -/

/-- The bit at index `j` of the raw schedule `c` is the raw bit `d`. -/
private def bitOK (j d c : List Bool) : Bool := eqRaw (frameAt j c) d

/-- The check of a row `ρ = delimit j ++ (delimit D ++ T)` of the certificate, in the context
`delimit P ++ (delimit C ++ (delimit F ++ R))` of the raw rows `P`, schedules `C`, numbers of
workers `F` and requirements `R`: `ρ` is the frame of `P` at index `j`, the bits of `D` are the bits
at index `j` of the schedules, the numbers of workers that `D` selects sum to `T`, and `T` is at
least the requirement at index `j`. -/
private def rowOK (ctx ρ : List Bool) : Bool :=
  eqRaw (frameAt (fld0 ρ) (fld0 ctx)) ρ && all2 bitOK (fld0 ρ) (fld1 ρ) (fld1 ctx) &&
    ssCheck (delimit (rest2 ρ) ++ fld2 ctx) (unframeBits (fld1 ρ)) &&
    !decide (decodeNat (rest2 ρ) < decodeNat (frameAt (fld0 ρ) (rest3 ctx)))

/-- The check of raw rows `P` against the raw number of periods `mR`, schedules `C`, numbers of
workers `F` and requirements `R`: `P` has one row for each period, its rows are distinct, and each
passes `rowOK`. -/
private def periodsOK (mR C F R P : List Bool) : Bool :=
  frameCountEq mR P && countCheck false P [true, true] &&
    allF rowOK (delimit P ++ (delimit C ++ (delimit F ++ R))) P

private theorem polyRowOK : IsPolyTime fun s => rowOK (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have h0 : IsPolyTime fun s => fld0 s := hF
  have h1 : IsPolyTime fun s => fld1 s := hA.comp hF
  have h2 : IsPolyTime fun s => fld2 s := (hA.comp hA).comp hF
  have r2 : IsPolyTime fun s => rest2 s := hA.comp hA
  have r3 : IsPolyTime fun s => rest3 s := (hA.comp hA).comp hA
  have hBit : IsPolyTime fun s =>
      bitOK (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyEqRaw (polyFrameAt hF (hA.comp hA)) (hA.comp hF)
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyEqRaw (polyFrameAt (hA.comp h0) (hF.comp h0)) hA)
    (polyAll2 hBit (hA.comp h0) (hA.comp h1) (hF.comp h1)))
    ((polyPair (polyPack (hA.comp r2) (hF.comp h2)) ((hA.comp h1).comp hu)).comp
      isPolyTime_ssCheck))
    (polyNotB (polyNatLt (hA.comp r2) (polyFrameAt (hA.comp h0) (hF.comp r3))))

private theorem polyPeriodsOK {m c f r p : List Bool → List Bool} (hm : IsPolyTime m)
    (hc : IsPolyTime c) (hf : IsPolyTime f) (hr : IsPolyTime r) (hp : IsPolyTime p) :
    IsPolyTime fun s => periodsOK (m s) (c s) (f s) (r s) (p s) :=
  combine Bool.and (combine Bool.and (polyFrameCountEq hm hp)
      ((polyPair hp (polyConst [true, true])).comp (isPolyTime_countCheck false)))
    (polyAllF polyRowOK (polyPack hp (polyPack hc (polyPack hf hr))) hp)

/-- **The periods, soundness.** For schedules of `m` bits and `m` requirements, rows that pass
`periodsOK` give in every period a coverage by the numbers of workers `fs` at least the
requirement. -/
private theorem periods_sound {mR P : List Bool} {cs rr : List (List Bool)} {fs : List ℕ}
    (hcs : ∀ c ∈ cs, c.length = decodeNat mR) (hrr : rr.length = decodeNat mR)
    (h : periodsOK mR (bitEncode cs) (bitEncode fs) (rr.map delimit).flatten P = true) :
    ∀ j < decodeNat mR,
      (rr.map decodeNat).getD j 0 ≤ (pick fs (cs.map fun c => c.getD j false)).sum := by
  simp only [periodsOK, Bool.and_eq_true] at h
  obtain ⟨⟨hcount, hdist⟩, hall⟩ := h
  cases hP : undelimitBlocks P with
  | none => simp [countCheck, hP] at hdist
  | some ps =>
    have hPe : P = (ps.map delimit).flatten :=
      Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hP
    have hlen : ps.length = decodeNat mR := by simpa [frameCountEq, hP] using hcount
    have hnd : ps.Nodup := by
      simp only [countCheck, hP] at hdist
      exact (all_count_iff_nodup ps).mp hdist
    obtain ⟨c0, c1, c2, c3⟩ :=
      fields_triple P (bitEncode cs) (bitEncode fs) (rr.map delimit).flatten
    simp only [allF, hP, List.all_eq_true] at hall
    intro j hj
    have hjp : j < ps.length := hlen ▸ hj
    have hρ := hall ps[j] (List.getElem_mem hjp)
    simp only [rowOK, c0, c1, c2, c3, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      not_lt, eqRaw_eq, decide_eq_true_eq] at hρ
    obtain ⟨⟨⟨hself, hbits⟩, hss⟩, hreq⟩ := hρ
    -- The row at position `j` names the index `j`.
    have hidx : decodeNat (fld0 ps[j]) = j := by
      rw [hPe, frameAt_frames] at hself
      by_cases hi : decodeNat (fld0 ps[j]) < ps.length
      · rw [List.getD_eq_getElem _ _ hi] at hself
        exact hnd.getElem_inj_iff.mp hself
      · rw [List.getD_eq_default _ _ (not_lt.mp hi)] at hself
        rw [← hself] at hi
        have h0 : decodeNat (fld0 ([] : List Bool)) = 0 := by simp [decodeNat_eq_zero_iff]
        rw [h0] at hi
        omega
    -- Its bits are the bits of the schedules at `j`.
    have hjc : ∀ c ∈ cs, decodeNat (fld0 ps[j]) < c.length := fun c hc => by
      rw [hidx, hcs c hc]
      exact hj
    have hmask : unframeBits (fld1 ps[j]) = cs.map fun c => c.getD j false := by
      cases hD : undelimitBlocks (fld1 ps[j]) with
      | none => simp [all2, hD] at hbits
      | some ds =>
        have hDe := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hD
        rw [hDe, show bitEncode cs = ((cs.map bitEncode).map delimit).flatten from rfl,
          all2_frames] at hbits
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_map] at hbits
        obtain ⟨hdl, hdz⟩ := hbits
        have hds : ds = cs.map fun c => [c.getD j false] := by
          refine List.ext_getElem (by simpa using hdl) fun i hi1 hi2 => ?_
          have hci : i < cs.length := by simpa using hi2
          have hz := hdz _ (getElem_mem_zip ds (cs.map bitEncode) hi1 (by simpa using hci))
          simp only [bitOK, eqRaw_eq, decide_eq_true_eq, List.getElem_map] at hz
          rw [frameAt_encode (hjc _ (List.getElem_mem hci)), hidx] at hz
          simp [← hz]
        have h1 : (cs.map fun c => [c.getD j false]) =
            (cs.map fun c => c.getD j false).map fun b => [b] := by
          simp [List.map_map, Function.comp_def]
        rw [hDe, hds, h1, ← encode_bits, unframeBits_encode]
    -- Its coverage is the sum that they select, and it meets the requirement at `j`.
    obtain ⟨as, has, hT⟩ := (ssCheck_delimit _ _ _).mp hss
    have has' : fs = as := (BitstringEncoding.toEncoding (α := List ℕ)).encode_injective has
    rw [hT, Computability.decode_encodeNat, frameAt_frames, hidx, hmask, ← has'] at hreq
    have hjr : j < rr.length := hrr ▸ hj
    rw [List.getD_eq_getElem _ _ hjr] at hreq
    simpa [List.getD_eq_getElem?_getD, hjr] using hreq

/-- The rows of the certificate: for each period `j < m`, the index `j`, the bits of the schedules
`cs` at `j`, and the coverage `T j`. -/
private def rows (m : ℕ) (cs : List (List Bool)) (T : ℕ → ℕ) : List (ℕ × List Bool × ℕ) :=
  (List.range m).map fun j => (j, cs.map fun c => c.getD j false, T j)

/-- **The periods, completeness.** For schedules of `m` bits, `m` requirements and numbers of
workers `fs` whose coverages `T j` meet the requirements, the rows of `T` pass `periodsOK`. -/
private theorem periods_complete {mR : List Bool} {cs rr : List (List Bool)} {fs : List ℕ}
    (T : ℕ → ℕ) (hcs : ∀ c ∈ cs, c.length = decodeNat mR) (hrr : rr.length = decodeNat mR)
    (hT : ∀ j, (pick fs (cs.map fun c => c.getD j false)).sum = T j)
    (hcov : ∀ (j : ℕ) (hj : j < rr.length), decodeNat rr[j] ≤ T j) :
    periodsOK mR (bitEncode cs) (bitEncode fs) (rr.map delimit).flatten
      (bitEncode (rows (decodeNat mR) cs T)) = true := by
  set rs := rows (decodeNat mR) cs T with hrs
  have hP : bitEncode rs = ((rs.map bitEncode).map delimit).flatten := rfl
  have hU : undelimitBlocks (bitEncode rs) = some (rs.map bitEncode) := by
    rw [hP, undelimitBlocks_flatten_delimit]
  have hnd : (rs.map bitEncode).Nodup := by
    refine (List.nodup_map_iff
      (BitstringEncoding.toEncoding (α := ℕ × List Bool × ℕ)).encode_injective).mpr ?_
    rw [hrs, rows]
    exact List.Nodup.map (fun a b h => (Prod.mk.inj h).1) List.nodup_range
  obtain ⟨c0, c1, c2, c3⟩ :=
    fields_triple (bitEncode rs) (bitEncode cs) (bitEncode fs) (rr.map delimit).flatten
  simp only [periodsOK, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [frameCountEq_decode (bitDecode_bitEncode rs)]
    simp [hrs, rows]
  · rw [countCheck, hU]
    exact (all_count_iff_nodup _).mpr hnd
  · simp only [allF, hU, List.all_eq_true, List.mem_map]
    rintro _ ⟨row, hrow, rfl⟩
    obtain ⟨j, hj, rfl⟩ : ∃ j, j < decodeNat mR ∧
        (j, cs.map (fun c => c.getD j false), T j) = row := by
      simpa [hrs, rows] using hrow
    have hjr : j < rr.length := hrr ▸ hj
    have hρ : bitEncode (j, cs.map (fun c => c.getD j false), T j) =
        delimit (encodeNat j) ++ (delimit (bitEncode (cs.map fun c => c.getD j false)) ++
          encodeNat (T j)) := rfl
    obtain ⟨r0, r1, r2⟩ :=
      fields_row (encodeNat j) (bitEncode (cs.map fun c => c.getD j false)) (encodeNat (T j))
    rw [hρ]
    simp only [rowOK, c0, c1, c2, c3, r0, r1, r2, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, eqRaw_eq, decide_eq_true_eq, unframeBits_encode]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [hP, frameAt_frames, Computability.decode_encodeNat,
        List.getD_eq_getElem _ _ (by simpa [hrs, rows] using hj), List.getElem_map]
      simp only [hrs, rows, List.getElem_map, List.getElem_range]
      rfl
    · rw [encode_bits (cs.map _), show bitEncode cs = ((cs.map bitEncode).map delimit).flatten
        from rfl, all2_frames]
      simp only [List.map_map, Function.comp_def, List.zip_map', Bool.and_eq_true,
        decide_eq_true_eq, List.length_map, List.all_eq_true, List.mem_map, true_and]
      rintro _ ⟨c, hc, rfl⟩
      simp only [bitOK, eqRaw_eq, decide_eq_true_eq]
      rw [frameAt_encode (by rw [Computability.decode_encodeNat, hcs c hc]; exact hj),
        Computability.decode_encodeNat]
    · exact (ssCheck_delimit _ _ _).mpr ⟨fs, rfl, by rw [hT]⟩
    · simp only [frameAt_frames, Computability.decode_encodeNat]
      rw [List.getD_eq_getElem _ _ hjr]
      exact hcov j hjr

/-! ### The verifier -/

/-- The verifier on `delimit x ++ w`, for a raw instance `x` and a raw certificate
`w = delimit F ++ (delimit P ++ S)` with the numbers of workers `F`, the rows `P` and the total
`S`. -/
private def checkT (t : List Bool) : Bool :=
  (bitDecode (α := StaffSchedulingInstance) (fld0 t)).isSome && wfRaw (fld0 t) &&
    ssCheck (delimit (rest3 t) ++ fld1 t) (frameMarks (fld1 t)) &&
    !decide (decodeNat (rest4 (fld0 t)) < decodeNat (rest3 t)) &&
    periodsOK (fld0 (fld0 t)) (fld2 (fld0 t)) (fld1 t) (fld3 (fld0 t)) (fld2 t)

private theorem polyCheckT : IsPolyTime checkT := by
  have hdec : PolyDecodable StaffSchedulingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
        (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)))
  have h0 : IsPolyTime fun s => fld0 s := polyFirstFrame
  have h1 : IsPolyTime fun s => fld1 s := polyAfterFrame.comp polyFirstFrame
  have h2 : IsPolyTime fun s => fld2 s := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have r3 : IsPolyTime fun s => rest3 s := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have h3 : IsPolyTime fun s => fld3 s := r3.comp polyFirstFrame
  have r4 : IsPolyTime fun s => rest4 s := r3.comp polyAfterFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (hdec _ h0) (h0.comp polyWfRaw))
      ((polyPair (polyPack r3 h1) (h1.comp (polyScan _ _ _))).comp isPolyTime_ssCheck))
    (polyNotB (polyNatLt (h0.comp r4) r3)))
    (polyPeriodsOK (h0.comp h0) (h0.comp h2) h1 (h0.comp h3) h2)

/-! ### Soundness -/

/-- Numbers of workers whose total is at most `n` and whose selections by the periods' masks meet
the requirements give a feasible instance. -/
private theorem feasible_of_sums {m k n : ℕ} {cs : List (List Bool)} {R fs : List ℕ}
    (htot : fs.sum ≤ n)
    (hcov : ∀ j < m, R.getD j 0 ≤ (pick fs (cs.map fun c => c.getD j false)).sum) :
    StaffSchedulingFeasible (m, k, cs, R, n) := by
  refine ⟨fun c => fs.getD c 0, (sum_getD_le _ fs).trans htot, fun j hj => ?_⟩
  have h := hcov j hj
  rw [sum_pick_map] at h
  exact h

private theorem checkT_sound {x w : List Bool} (hw : checkT (delimit x ++ w) = true) :
    staffSchedulingDec x = true := by
  have hx : fld0 (delimit x ++ w) = x := by simp
  have hF : fld1 (delimit x ++ w) = firstFrame w := by simp
  have hP : fld2 (delimit x ++ w) = firstFrame (afterFrame w) := by simp
  have hS : rest3 (delimit x ++ w) = afterFrame (afterFrame w) := by simp
  simp only [checkT, hx, hF, hP, hS, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt] at hw
  obtain ⟨⟨⟨⟨hdec, hwf⟩, htot⟩, hle⟩, hper⟩ := hw
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hdec
  obtain ⟨mR, kR, nR, cs, rr, rfl, rfl⟩ := raw_of_decode hi
  obtain ⟨h0, -, h2, h3, h4⟩ := fields_tuple mR kR (bitEncode cs) (rr.map delimit).flatten nR
  rw [h0, h2, h3] at hper
  rw [h4] at hle
  have hwf' := (wfRaw_iff mR kR nR cs rr).mp hwf
  obtain ⟨fs, hfs, hS'⟩ := (ssCheck_delimit _ _ _).mp htot
  have hmarks : frameMarks (bitEncode fs) = List.replicate fs.length true := by
    rw [show bitEncode fs = ((fs.map encodeNat).map delimit).flatten from rfl, frameMarks_frames,
      List.length_map]
  rw [hfs, hmarks, Cslib.Complexity.SSVerifierSum.pick_all fs _ le_rfl] at hS'
  rw [hS', Computability.decode_encodeNat] at hle
  rw [hfs] at hper
  have hcs : ∀ c ∈ cs, c.length = decodeNat mR := fun c hc => (hwf'.2.2.2.1 c hc).1
  have hrr : rr.length = decodeNat mR := by
    have := hwf'.2.2.2.2
    rwa [List.length_map] at this
  unfold staffSchedulingDec
  rw [hi]
  simp only [decide_eq_true_eq]
  exact ⟨hwf', feasible_of_sums hle (periods_sound hcs hrr hper)⟩

/-! ### Completeness -/

-- A number at most the value of a raw numeral `p` has a canonical encoding at most one bit longer
-- than `p`.
private theorem length_encodeNat_le {a : ℕ} {p : List Bool} (h : a ≤ decodeNat p) :
    (encodeNat a).length ≤ p.length + 1 := by
  rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
  calc a.size ≤ (decodeNat p).size := Nat.size_le_size h
    _ = (encodeNat (decodeNat p)).length :=
      (MetaMathlibExt.BinaryNatEncoding.length_encodeNat _).symm
    _ = (Cslib.Complexity.FramedCNF.normalizeNat p).length := by
      rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    _ ≤ p.length + 1 := Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_encode_rows_le (B : ℕ) : ∀ L : List (ℕ × List Bool × ℕ),
    (∀ a ∈ L, (bitEncode a).length ≤ B) → (bitEncode L).length ≤ L.length * (2 * B + 1)
  | [], _ => by simp [show bitEncode ([] : List (ℕ × List Bool × ℕ)) = [] from rfl]
  | a :: L, h => by
    have h1 := h a (by simp)
    have h2 := length_encode_rows_le B L (fun b hb => h b (by simp [hb]))
    have he : bitEncode (a :: L) = delimit (bitEncode a) ++ bitEncode L := rfl
    rw [he, List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **Completeness.** A well-formed instance with an assignment `f` of workers that meets the
requirements passes the certificate of `f`, which is at most `48 (|x| + 1)²` bits long on the raw
instance `x`. -/
private theorem checkT_complete {mR kR nR : List Bool} {cs rr : List (List Bool)}
    (hwf : WellFormed (decodeNat mR, decodeNat kR, cs, rr.map decodeNat, decodeNat nR))
    (hfe : StaffSchedulingFeasible (decodeNat mR, decodeNat kR, cs, rr.map decodeNat, decodeNat nR))
    (hd : bitDecode (α := StaffSchedulingInstance) (delimit mR ++ (delimit kR ++
      (delimit (bitEncode cs) ++ (delimit (rr.map delimit).flatten ++ nR)))) =
      some (decodeNat mR, decodeNat kR, cs, rr.map decodeNat, decodeNat nR)) :
    ∃ w : List Bool, w.length ≤ 48 * ((delimit mR ++ (delimit kR ++ (delimit (bitEncode cs) ++
        (delimit (rr.map delimit).flatten ++ nR)))).length + 1) ^ 2 ∧
      checkT (delimit (delimit mR ++ (delimit kR ++ (delimit (bitEncode cs) ++
        (delimit (rr.map delimit).flatten ++ nR)))) ++ w) = true := by
  obtain ⟨f, hf, hcov⟩ := hfe
  have hcs : ∀ c ∈ cs, c.length = decodeNat mR := fun c hc => (hwf.2.2.2.1 c hc).1
  have hrr : rr.length = decodeNat mR := by
    have := hwf.2.2.2.2
    rwa [List.length_map] at this
  -- The numbers of workers, their coverages and their total.
  let T : ℕ → ℕ := fun j => ∑ c, f c * (if (cs.get c).getD j false then 1 else 0)
  let fs : List ℕ := List.ofFn f
  have hfs_get (c : Fin cs.length) : fs.getD c 0 = f c := by
    simp [fs, List.getD_eq_getElem?_getD]
  have hfs_sum : fs.sum = ∑ c, f c := List.sum_ofFn
  have hT (j : ℕ) : (pick fs (cs.map fun c => c.getD j false)).sum = T j := by
    rw [sum_pick_map]
    exact Finset.sum_congr rfl fun c _ => by rw [hfs_get]
  have hTle (j : ℕ) : T j ≤ ∑ c, f c :=
    Finset.sum_le_sum fun c _ => by split <;> simp
  have hfs_le : ∀ a ∈ fs, a ≤ decodeNat nR := by
    intro a ha
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp ha
    exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans hf
  have hcov' : ∀ (j : ℕ) (hj : j < rr.length), decodeNat rr[j] ≤ T j := by
    intro j hj
    have h1 := hcov j (hrr ▸ hj)
    have h2 : (rr.map decodeNat).getD j 0 = decodeNat rr[j] := by
      simp [List.getD_eq_getElem?_getD, hj]
    rw [h2] at h1
    exact h1
  refine ⟨delimit (bitEncode fs) ++ (delimit (bitEncode (rows (decodeNat mR) cs T)) ++
    encodeNat (∑ c, f c)), ?_, ?_⟩
  · -- The length bound.
    generalize hL : (delimit mR ++ (delimit kR ++ (delimit (bitEncode cs) ++
      (delimit (rr.map delimit).flatten ++ nR)))).length = L
    have hL' := hL
    simp only [List.length_append, length_delimit] at hL'
    have hx := length_le_length_flatten_delimit (cs.map bitEncode)
    have hr := length_le_length_flatten_delimit rr
    rw [List.length_map] at hx
    change cs.length ≤ (bitEncode cs).length at hx
    have hcsL : cs.length ≤ L := by omega
    have hrrL : rr.length ≤ L := by omega
    have hnL : nR.length ≤ L := by omega
    have hF : (bitEncode fs).length ≤ fs.length * (2 * (nR.length + 1) + 1) :=
      Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le fs _ fun a ha => by
        simpa [MetaMathlibExt.BinaryNatEncoding.length_encodeNat] using
          length_encodeNat_le (hfs_le a ha)
    have hfsl : fs.length = cs.length := List.length_ofFn
    have hrow : ∀ a ∈ rows (decodeNat mR) cs T,
        (bitEncode a).length ≤ 2 * L + 1 + (2 * (3 * L) + 1 + (L + 1)) := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ : ∃ j, j < decodeNat mR ∧
          (j, cs.map (fun c => c.getD j false), T j) = a := by
        simpa [rows] using ha
      have he : bitEncode (j, cs.map (fun c => c.getD j false), T j) =
          delimit (encodeNat j) ++ (delimit (bitEncode (cs.map fun c => c.getD j false)) ++
            encodeNat (T j)) := rfl
      have hj1 : (encodeNat j).length ≤ L := by
        rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
        have : j.size ≤ j := Nat.size_le.mpr Nat.lt_two_pow_self
        omega
      have hj2 := length_encodeNat_le ((hTle j).trans hf)
      rw [he]
      simp only [List.length_append, length_delimit, length_bitEncode_bits, List.length_map]
      omega
    have hR := length_encode_rows_le _ _ hrow
    have hrl : (rows (decodeNat mR) cs T).length = rr.length := by simp [rows, hrr]
    rw [hrl] at hR
    have htot := length_encodeNat_le hf
    rw [hfsl] at hF
    have hF' : (bitEncode fs).length ≤ L * (2 * L + 3) :=
      hF.trans (Nat.mul_le_mul hcsL (by omega))
    have hR' : (bitEncode (rows (decodeNat mR) cs T)).length ≤ L * (18 * L + 7) :=
      hR.trans (Nat.mul_le_mul hrrL (by omega))
    simp only [List.length_append, length_delimit]
    nlinarith
  · -- The verifier accepts.
    obtain ⟨h0, h1, h2, h3⟩ := fields_triple
      (delimit mR ++ (delimit kR ++ (delimit (bitEncode cs) ++
        (delimit (rr.map delimit).flatten ++ nR)))) (bitEncode fs)
        (bitEncode (rows (decodeNat mR) cs T)) (encodeNat (∑ c, f c))
    obtain ⟨x0, -, x2, x3, x4⟩ := fields_tuple mR kR (bitEncode cs) (rr.map delimit).flatten nR
    have hmarks : frameMarks (bitEncode fs) = List.replicate fs.length true := by
      rw [show bitEncode fs = ((fs.map encodeNat).map delimit).flatten from rfl,
        frameMarks_frames, List.length_map]
    simp only [checkT, h0, h1, h2, h3, x0, x2, x3, x4, hd, Option.isSome_some,
      Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      Computability.decode_encodeNat]
    refine ⟨⟨⟨(wfRaw_iff mR kR nR cs rr).mpr hwf, ?_⟩, hf⟩, ?_⟩
    · refine (ssCheck_delimit _ _ _).mpr ⟨fs, rfl, ?_⟩
      rw [hmarks, Cslib.Complexity.SSVerifierSum.pick_all fs _ le_rfl, hfs_sum]
    · exact periods_complete T hcs hrr hT hcov'

/-! ### Membership in NP -/

-- The verifier on the encoding of a pair of bit strings.
private theorem polyVerify :
    IsPolyTime fun q : List Bool × List Bool => checkT (delimit q.1 ++ q.2) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hraw : IsPolyTime fun s =>
      checkT (delimit (unframeBits (firstFrame s)) ++ unframeBits (afterFrame s)) :=
    (polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp polyCheckT
  refine polyFromRaw hraw fun q => ?_
  change checkT (delimit (unframeBits (firstFrame (delimit (bitEncode q.1) ++ bitEncode q.2))) ++
    unframeBits (afterFrame (delimit (bitEncode q.1) ++ bitEncode q.2))) = _
  rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]

/-- **STAFF SCHEDULING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem staffScheduling_mem_NP :
    staffSchedulingDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 48 * (Polynomial.X + 1) ^ 2, fun q => checkT (delimit q.1 ++ q.2),
    polyVerify, fun x => ⟨fun hx => ?_, fun ⟨w, _, hw⟩ => checkT_sound hw⟩⟩
  cases hd : bitDecode (α := StaffSchedulingInstance) x with
  | none => simp [staffSchedulingDec, hd] at hx
  | some i =>
    obtain ⟨mR, kR, nR, cs, rr, rfl, rfl⟩ := raw_of_decode hd
    simp only [staffSchedulingDec, hd, decide_eq_true_eq] at hx
    obtain ⟨w, hlen, hw⟩ := checkT_complete hx.1 hx.2 hd
    exact ⟨w, by simpa using hlen, hw⟩

end MetaMathlibExt.Complexity.NPComplete.StaffScheduling
