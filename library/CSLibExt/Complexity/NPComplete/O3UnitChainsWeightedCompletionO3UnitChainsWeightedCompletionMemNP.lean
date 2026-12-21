/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletionDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# OPEN SHOP `O3|p_ij=1;chains|Σw_iC_i` belongs to NP

We prove `o3UnitChainsWeightedCompletion_mem_NP`. The verifier checks a table of compressed
start times, completion bounds and suffix sums of weighted completion bounds.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion

open F3UnitChainsWeightedCompletion (F3UnitChainsWeightedCompletionInstance WellFormed)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open UnitFlowShopPrecedenceMakespan (Prec)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MetaMathlibExt BitstringEncoding BinaryNatEncoding ComplexityTheory
open Computability (decodeNat encodeNat)
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open CardinalitySubsetSum (polyFramedLength)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine comp)

section Helpers

private abbrev Bits := List Bool
private abbrev pack (a b : Bits) := delimit a ++ b

@[local simp] private theorem decode_encode (n : ℕ) : decodeNat (encodeNat n) = n :=
  Option.some.inj (bitDecode_bitEncode n)

private theorem compress {i : F3UnitChainsWeightedCompletionInstance}
    (h : O3UnitChainsWeightedCompletionFeasible i) :
    ∃ s : Fin 3 → Fin i.1.length → ℕ, IsUnitOpenShopSchedule 3 i.1.length i.2.1 s ∧
      (∑ j, i.1.get j * completionTime (fun _ _ => 1) (fun j k => s k j) j) ≤ i.2.2 ∧
      ∀ k j, s k j < 3 * i.1.length := by
  obtain ⟨s, ⟨hm, hj, ha⟩, hc⟩ := h
  let times := Finset.univ.image (fun p : Fin 3 × Fin i.1.length => s p.1 p.2)
  let rank (t : ℕ) := (times.filter (· < t)).card
  have mem (k : Fin 3) (j : Fin i.1.length) : s k j ∈ times :=
    Finset.mem_image.mpr ⟨(k, j), Finset.mem_univ _, rfl⟩
  have mono : StrictMonoOn rank (↑times : Set ℕ) := by
    intro a ha b _ hab
    apply Finset.card_lt_card
    refine ⟨fun _ ht => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2.trans hab⟩, ?_⟩
    intro hsub
    exact (lt_irrefl a) (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨ha, hab⟩))).2
  have rank_le (t : ℕ) : rank t ≤ t := by
    exact (Finset.card_le_card (t := Finset.range t)
      (fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)).trans (Finset.card_range t).le
  refine ⟨fun k j => rank (s k j), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k j l h
    exact hm k (mono.injOn (mem k j) (mem k l) h)
  · intro j k l h
    exact hj j (mono.injOn (mem k j) (mem l j) h)
  · intro j l e k r
    exact mono (mem k j) (mem r l) (ha j l e k r)
  · refine (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_).trans hc
    unfold completionTime
    exact Finset.sup_le fun k hk =>
      (Nat.succ_le_succ (rank_le _)).trans (Finset.le_sup (f := fun k => s k j + 1) hk)
  · intro k j
    have hcard : times.card ≤ 3 * i.1.length := by
      simpa [times, Fintype.card_prod] using
        (Finset.card_image_le (s := Finset.univ) (f := fun p : Fin 3 × Fin i.1.length => s p.1 p.2))
    refine (Finset.card_lt_card ⟨Finset.filter_subset _ _, ?_⟩).trans_le hcard
    intro hsub
    exact (lt_irrefl _) (Finset.mem_filter.mp (hsub (mem k j))).2

private def three (f : Fin 3 → Bool) : Bool := (f 0 && f 1) && f 2

private theorem three_iff (f : Fin 3 → Bool) : three f = true ↔ ∀ k, f k = true := by
  simp only [three, Bool.and_eq_true]
  exact ⟨fun h k => by fin_cases k <;> tauto, fun h => ⟨⟨h 0, h 1⟩, h 2⟩⟩

private theorem polyThree {f : Bits → Fin 3 → Bool}
    (h : ∀ k, IsPolyTime fun x => f x k) : IsPolyTime fun x => three (f x) :=
  combine Bool.and (combine Bool.and (h 0) (h 1)) (h 2)

private def indices (x : Bits) : Bits :=
  (List.range (frameMarks x).length).flatMap fun j => delimit (encodeNat j)

private theorem polyMarks : IsPolyTime frameMarks := polyScan _ _ _

private theorem polyIndex : IsPolyTime indices := by
  have h := polyTabulate polyMarks (polyConst []) (f := fun u _ => delimit (encodeNat u.length))
    (polyFirstFrame.comp polyFramedLength)
  unfold indices
  simpa only [List.length_replicate] using h

private theorem frames_reassemble {fuel : ℕ} {x : Bits} {bs : List Bits}
    (h : undelimitBlocksAux fuel x = some bs) : x = (bs.map delimit).flatten := by
  induction fuel generalizing x bs with
  | zero =>
    cases x <;> simp_all [undelimitBlocksAux]
  | succ fuel ih =>
    cases x with
    | nil => simp_all [undelimitBlocksAux]
    | cons b x =>
      simp only [undelimitBlocksAux, Option.bind_eq_some_iff] at h
      obtain ⟨⟨p, r⟩, hp, hr⟩ := h
      obtain ⟨cs, hc, rfl⟩ := Option.map_eq_some_iff.mp hr
      have he := ih (x := r) hc
      rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hp]
      exact congrArg (delimit p ++ ·) he

private theorem marks_length {α : Type} [BitstringEncoding α] {x : Bits} {xs : List α}
    (hx : bitDecode x = some xs) : (frameMarks x).length = xs.length := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some xs at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have he := frames_reassemble hb
  rw [he, frameMarks_frames, List.length_replicate]
  exact (length_eq_of_mapM_eq_some _ hm).symm

private def each (p : Bits → Bits → Bool) (c x : Bits) := allF p c (indices x)

private theorem each_iff {α : Type} [BitstringEncoding α] {x : Bits} {xs : List α}
    (hx : bitDecode x = some xs) (p : Bits → Bits → Bool) (c : Bits) :
    each p c x = true ↔ ∀ j : Fin xs.length, p c (encodeNat j.val) = true := by
  have he := undelimitBlocks_flatten_delimit ((List.range xs.length).map encodeNat)
  simp only [List.map_map, ← List.flatMap_def, Function.comp_def] at he
  simp [each, indices, marks_length hx, allF, he, List.all_eq_true, Fin.forall_iff]

private theorem polyEach {p : Bits → Bits → Bool}
    (hp : IsPolyTime fun x => p (firstFrame x) (afterFrame x))
    {c x : Bits → Bits} (hc : IsPolyTime c) (hx : IsPolyTime x) :
    IsPolyTime fun s => each p (c s) (x s) :=
  polyAllF hp hc (hx.comp polyIndex)

private def pairs (p : Bits → Bits → Bits → Bool) (c x : Bits) :=
  each (fun z i => each (fun v j => p (afterFrame v) (firstFrame v) j)
    (pack i (afterFrame z)) (firstFrame z)) (pack x c) x

private theorem pairs_iff {α : Type} [BitstringEncoding α] {x : Bits} {xs : List α}
    (hx : bitDecode x = some xs) (p : Bits → Bits → Bits → Bool) (c : Bits) :
    pairs p c x = true ↔ ∀ i j : Fin xs.length, p c (encodeNat i.val) (encodeNat j.val) = true := by
  simp only [pairs, each_iff hx, firstFrame_delimit, afterFrame_delimit]

private theorem polyPairs {p : Bits → Bits → Bits → Bool}
    (hp : ∀ {c i j : Bits → Bits}, IsPolyTime c → IsPolyTime i → IsPolyTime j →
      IsPolyTime fun x => p (c x) (i x) (j x))
    {c x : Bits → Bits} (hc : IsPolyTime c) (hx : IsPolyTime x) :
    IsPolyTime fun s => pairs p (c s) (x s) := by
  have h := polyEach (p := fun v j => p (afterFrame v) (firstFrame v) j)
    (hp (polyFirstFrame.comp polyAfterFrame) (polyFirstFrame.comp polyFirstFrame) polyAfterFrame)
    (polyPack polyAfterFrame (polyFirstFrame.comp polyAfterFrame))
    (polyFirstFrame.comp polyFirstFrame)
  exact polyEach h (polyPack hx hc) hx

private def col (t i : Bits) (k : ℕ) := frameAt (encodeNat k) (frameAt i t)

private def value (t i : Bits) (k : ℕ) := decodeNat (col t i k)

private def time (t i : Bits) (k : Fin 3) := value t i k.val

private def jobCheck (c i : Bits) : Bool :=
  let w := firstFrame c
  let t := afterFrame c
  let next := encodeNat (decodeNat i + 1)
  (three fun k => decide (time t i k < value t i 3) &&
    three fun l => decide (k = l) || !decide (time t i k = time t i l)) &&
    decide (decodeNat (frameAt i w) * value t i 3 + value t next 4 = value t i 4)

private def machineCheck (t i j : Bits) : Bool :=
  decide (decodeNat i = decodeNat j) || three fun k => !decide (time t i k = time t j k)

private def arcCheck (c a : Bits) : Bool :=
  let w := firstFrame c
  let t := afterFrame c
  let i := firstFrame a
  let j := afterFrame a
  frameLt i w && frameLt j w &&
    three fun k => three fun l => decide (time t i k < time t j l)

private def arcPairCheck (a i j : Bits) : Bool :=
  let e := frameAt i a
  let f := frameAt j a
  decide (decodeNat i = decodeNat j) ||
    (!decide (decodeNat (firstFrame e) = decodeNat (firstFrame f)) &&
      !decide (decodeNat (afterFrame e) = decodeNat (afterFrame f)))

private def check (w a b t : Bits) : Bool :=
  !decide (decodeNat b < value t (encodeNat 0) 4) &&
    decide (value t (encodeNat (frameMarks w).length) 4 = 0) &&
    each jobCheck (pack w t) w &&
    pairs machineCheck t w &&
    allF arcCheck (pack w t) a &&
    pairs arcPairCheck a a

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := F3UnitChainsWeightedCompletionInstance) q.1).isSome &&
    check (firstFrame q.1) (firstFrame (afterFrame q.1))
      (afterFrame (afterFrame q.1)) q.2

private theorem polyCol {t i : Bits → Bits} (ht : IsPolyTime t) (hi : IsPolyTime i) (k : ℕ) :
    IsPolyTime fun s => col (t s) (i s) k :=
  polyFrameAt (polyConst _) (polyFrameAt hi ht)

private theorem polyCongr {f g : Bits → Bool} (hf : IsPolyTime f)
    (h : ∀ x, f x = g x) : IsPolyTime g :=
  funext h ▸ hf

private theorem polyJob : IsPolyTime fun s => jobCheck (firstFrame s) (afterFrame s) := by
  have i := polyAfterFrame
  have r := polyCol (polyFirstFrame.comp polyAfterFrame) i
  have next := polyEncodeAdd i (polyConst (encodeNat 1))
  have nextSum := polyCol (polyFirstFrame.comp polyAfterFrame) next 4
  have wt := polyFrameAt i (polyFirstFrame.comp polyFirstFrame)
  have prod := polyEncodeMul wt (r 3)
  have add := polyEncodeAdd prod nextSum
  have h := polyNatEq add (r 4)
  exact combine Bool.and (polyThree fun k =>
    combine Bool.and (polyNatLt (r k.val) (r 3))
      (polyThree fun l => combine Bool.or (polyHead (polyConst [decide (k = l)]))
        (polyNotB (polyNatEq (r k.val) (r l.val))))) (by
          apply polyCongr h
          intro s
          rw [Bool.eq_iff_iff]
          simp only [Function.comp_apply, decide_eq_true_eq, decode_encode, value]
          exact ⟨decide_eq_true, of_decide_eq_true⟩)

private theorem polyMachine {t i j : Bits → Bits} (ht : IsPolyTime t) (hi : IsPolyTime i)
    (hj : IsPolyTime j) : IsPolyTime fun s => machineCheck (t s) (i s) (j s) :=
  combine Bool.or (polyNatEq hi hj) (polyThree fun k =>
    polyNotB (polyNatEq (polyCol ht hi k.val) (polyCol ht hj k.val)))

private theorem polyArc : IsPolyTime fun s => arcCheck (firstFrame s) (afterFrame s) := by
  have w := polyFirstFrame.comp polyFirstFrame
  have t := polyFirstFrame.comp polyAfterFrame
  have i := polyAfterFrame.comp polyFirstFrame
  have j := polyAfterFrame.comp polyAfterFrame
  exact combine Bool.and (combine Bool.and (polyFrameLt i w) (polyFrameLt j w))
    (polyThree fun k => polyThree fun l => polyNatLt (polyCol t i k.val) (polyCol t j l.val))

private theorem polyArcPair {a i j : Bits → Bits} (ha : IsPolyTime a) (hi : IsPolyTime i)
    (hj : IsPolyTime j) : IsPolyTime fun s => arcPairCheck (a s) (i s) (j s) := by
  have e := polyFrameAt hi ha
  have f := polyFrameAt hj ha
  exact combine Bool.or (polyNatEq hi hj) (combine Bool.and
    (polyNotB (polyNatEq (e.comp polyFirstFrame) (f.comp polyFirstFrame)))
    (polyNotB (polyNatEq (e.comp polyAfterFrame) (f.comp polyAfterFrame))))

private theorem polyCheck {w a b t : Bits → Bits} (hw : IsPolyTime w) (ha : IsPolyTime a)
    (hb : IsPolyTime b) (ht : IsPolyTime t) :
    IsPolyTime fun x => check (w x) (a x) (b x) (t x) := by
  have n := (hw.comp polyMarks).comp (polyFramedLength.comp polyFirstFrame)
  have endSum := polyNatEq (polyCol ht n 4) (polyConst (encodeNat 0))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNotB (polyNatLt hb (polyCol ht (polyConst (encodeNat 0)) 4)))
    (by
      apply polyCongr endSum
      intro s
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, decide_eq_true_eq, decode_encode, value,
        fun v => by simpa using firstFrame_delimit v []]
      exact ⟨decide_eq_true, of_decide_eq_true⟩))
    (polyEach polyJob (polyPack hw ht) hw))
    (polyPairs polyMachine ht hw))
    (polyAllF polyArc (polyPack hw ht) ha))
    (polyPairs polyArcPair ha ha)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have t := polyAfterFrame.comp hu
  have w := x.comp polyFirstFrame
  have r := x.comp polyAfterFrame
  have inst : PolyDecodable F3UnitChainsWeightedCompletionInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  refine polyFromRaw (combine Bool.and (inst _ x)
    (polyCheck w (r.comp polyFirstFrame) (r.comp polyAfterFrame) t)) fun ⟨u, v⟩ => ?_
  have he : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private def start (t : Bits) (j : ℕ) (k : Fin 3) : ℕ := time t (encodeNat j) k
private def finish (t : Bits) (j : ℕ) : ℕ := value t (encodeNat j) 3
private def cost (t : Bits) (j : ℕ) : ℕ := value t (encodeNat j) 4

private def ArcValid (n : ℕ) (t : Bits) (e : ℕ × ℕ) : Prop :=
  e.1 < n ∧ e.2 < n ∧ ∀ k l, start t e.1 k < start t e.2 l

private structure Valid (ws : List ℕ) (es : List (ℕ × ℕ)) (b : ℕ) (t : Bits) : Prop where
  budget : cost t 0 ≤ b
  last : cost t ws.length = 0
  job : ∀ j : Fin ws.length,
    (∀ k, start t j k < finish t j ∧ ∀ l, k = l ∨ start t j k ≠ start t j l) ∧
    ws.get j * finish t j + cost t (j.val + 1) = cost t j
  machine : ∀ i j : Fin ws.length, i = j ∨ ∀ k, start t i k ≠ start t j k
  arc : ∀ e ∈ es, ArcValid ws.length t e
  degree : ∀ i j : Fin es.length, i = j ∨
    ((es.get i).1 ≠ (es.get j).1 ∧ (es.get i).2 ≠ (es.get j).2)

private theorem frame_get {α : Type} [BitstringEncoding α] {x : Bits} {xs : List α}
    (hx : bitDecode x = some xs) (j : Fin xs.length) :
    bitDecode (frameAt (encodeNat j.val) x) = some (xs.get j) := by
  simpa only [List.get_eq_getElem, decode_encode] using frameAt_decode hx (j := encodeNat j.val)
    (by simpa only [decode_encode] using j.isLt)

private theorem arc_iff {w a : Bits} {ws : List ℕ} {e : ℕ × ℕ}
    (hw : bitDecode w = some ws) (ha : bitDecode a = some e) (t : Bits) :
    arcCheck (pack w t) a = true ↔ ArcValid ws.length t e := by
  obtain ⟨hi, hj⟩ := decode_pair_fields ha
  have hi' := Option.some.inj hi
  have hj' := Option.some.inj hj
  have read (u : Bits) (k : Fin 3) : time t u k = start t (decodeNat u) k := by
    simp [time, start, value, col, frameAt]
  simp [arcCheck, ArcValid, three_iff, frameLt_decode hw, read, hi', hj', pack, and_assoc]

private theorem check_iff {w a b : Bits} {ws : List ℕ} {es : List (ℕ × ℕ)} {B : ℕ}
    (hw : bitDecode w = some ws) (ha : bitDecode a = some es) (hb : decodeNat b = B)
    (t : Bits) : check w a b t = true ↔ Valid ws es B t := by
  classical
  have hJob (j : Fin ws.length) :
      decodeNat (frameAt (encodeNat j.val) w) = ws.get j := Option.some.inj (frame_get hw j)
  have hArc :
      allF arcCheck (pack w t) a = es.all (fun e => decide (ArcValid ws.length t e)) :=
    allF_decode ha fun a e h => Bool.eq_iff_iff.mpr (by simp [arc_iff hw h t])
  have hFirst (j : Fin es.length) :
      decodeNat (firstFrame (frameAt (encodeNat j.val) a)) = (es.get j).1 :=
    Option.some.inj (decode_pair_fields (frame_get ha j)).1
  have hSecond (j : Fin es.length) :
      decodeNat (afterFrame (frameAt (encodeNat j.val) a)) = (es.get j).2 :=
    Option.some.inj (decode_pair_fields (frame_get ha j)).2
  simp only [check, Bool.and_eq_true, and_assoc, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, hb, marks_length hw, each_iff hw, pairs_iff hw, pairs_iff ha, hArc, List.all_eq_true,
    decide_eq_true_eq, jobCheck, machineCheck, arcPairCheck, pack, firstFrame_delimit,
    afterFrame_delimit, three_iff, Bool.or_eq_true, decode_encode, hJob, hFirst, hSecond,
    ← Fin.ext_iff]
  exact ⟨fun ⟨hb, hl, hj, hm, he, hd⟩ => ⟨hb, hl, hj, hm, he, hd⟩,
    fun h => ⟨h.budget, h.last, h.job, h.machine, h.arc, h.degree⟩⟩

private def suffix {n : ℕ} (f : Fin n → ℕ) (m : ℕ) :=
  ∑ j, if m ≤ j.val then f j else 0

private theorem suffix_zero {n : ℕ} (f : Fin n → ℕ) : suffix f 0 = ∑ j, f j := by
  simp [suffix]

private theorem suffix_end {n : ℕ} (f : Fin n → ℕ) : suffix f n = 0 := by
  simp [suffix, Nat.not_le.mpr (Fin.isLt _)]

private theorem suffix_step {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    suffix f i = f i + suffix f (i.val + 1) := by
  have he : f i = ∑ j, if j = i then f j else 0 := by simp
  unfold suffix
  conv_rhs => lhs; rw [he]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> omega

private theorem suffix_le_sum {n : ℕ} (f : Fin n → ℕ) (m : ℕ) :
    suffix f m ≤ ∑ j, f j :=
  Finset.sum_le_sum fun _ _ => by split <;> simp

private theorem sound {ws : List ℕ} {es : List (ℕ × ℕ)} {K : ℕ} {t : Bits}
    (h : Valid ws es K t) :
    WellFormed (ws, es, K) ∧ O3UnitChainsWeightedCompletionFeasible (ws, es, K) := by
  have unique (g : ℕ × ℕ → ℕ) (hg : ∀ i j : Fin es.length, i = j ∨
      g (es.get i) ≠ g (es.get j)) : ∀ e ∈ es, ∀ f ∈ es, g e = g f → e = f := by
    intro e he f hf heq
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hf
    exact (hg i j).elim (congrArg es.get) (fun hn => (hn heq).elim)
  have succ_lt {i j : ℕ} (he : (i, j) ∈ es) : start t i 0 < start t j 0 :=
    (h.arc _ he).2.2 0 0
  refine ⟨⟨List.nodup_iff_injective_get.mpr ?_, fun e he => ⟨(h.arc e he).1, (h.arc e he).2.1⟩,
    unique Prod.fst (fun i j => (h.degree i j).imp_right And.left),
    unique Prod.snd (fun i j => (h.degree i j).imp_right And.right), ?_⟩, ?_⟩
  · intro i j he
    exact (h.degree i j).resolve_right fun hn => hn.1 (congrArg Prod.fst he)
  · intro i hi
    have lt_of_path {a b : ℕ} (p : Relation.TransGen (fun i j => (i, j) ∈ es) a b) :
        start t a 0 < start t b 0 := by
      induction p with
      | single e => exact succ_lt e
      | tail _ e ih => exact ih.trans (succ_lt e)
    exact (lt_irrefl _) (lt_of_path hi)
  · let f (j : Fin ws.length) := ws.get j * finish t j
    have suffix_eq (m : ℕ) (hm : m ≤ ws.length) : suffix f m = cost t m := by
      induction hm using Nat.decreasingInduction with
      | self => rw [suffix_end, h.last]
      | of_succ m hm ih =>
        let j : Fin ws.length := ⟨m, hm⟩
        rw [show m = j.val from rfl, suffix_step f j, ih]
        exact (h.job j).2
    refine ⟨fun k j => start t j k, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro k i j he
      exact (h.machine i j).resolve_right fun hn => hn k he
    · intro j k l he
      exact ((h.job j).1 k).2 l |>.resolve_right (fun hn => hn he)
    · intro i j he k l
      exact (h.arc _ he).2.2 k l
    · calc
        _ ≤ ∑ j, f j := by
          refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
          exact Finset.sup_le fun k _ => ((h.job j).1 k).1
        _ = cost t 0 := (suffix_zero f).symm.trans (suffix_eq 0 (Nat.zero_le _))
        _ ≤ K := h.budget

private def completed {n : ℕ} (s : Fin 3 → Fin n → ℕ) (j : Fin n) :=
  completionTime (fun _ _ => 1) (fun j k => s k j) j

private def weighted {ws : List ℕ} (s : Fin 3 → Fin ws.length → ℕ) (j : Fin ws.length) :=
  ws.get j * completed s j

private def row {ws : List ℕ} (s : Fin 3 → Fin ws.length → ℕ) (j : Fin (ws.length + 1)) :
    List ℕ :=
  if h : j.val < ws.length then
    let k : Fin ws.length := ⟨j.val, h⟩
    [s 0 k, s 1 k, s 2 k, completed s k, suffix (weighted s) k]
  else [0, 0, 0, 0, 0]

private def table {ws : List ℕ} (s : Fin 3 → Fin ws.length → ℕ) : Bits :=
  bitEncode (List.ofFn (row (ws := ws) s))

private theorem readRow {ws : List ℕ} (s : Fin 3 → Fin ws.length → ℕ)
    (j : Fin (ws.length + 1)) (k : Fin 5) :
    value (table s) (encodeNat j.val) k.val = (row s j)[k.val]'(by
      have := k.isLt
      unfold row
      split <;> exact k.isLt) := by
  have h₁ : bitDecode (α := List ℕ) (frameAt (encodeNat j.val) (table s)) = some (row s j) := by
    have hj : j.val < (List.ofFn (row (ws := ws) s)).length := by simpa using j.isLt
    simpa only [table, decode_encode, List.getElem_ofFn] using
      frameAt_decode (bitDecode_bitEncode (List.ofFn (row (ws := ws) s)))
        (j := encodeNat j.val) (by simpa only [decode_encode] using hj)
  have hk : decodeNat (encodeNat k.val) < (row s j).length := by
    rw [decode_encode]
    unfold row
    split <;> exact k.isLt
  simpa only [value, col, decode_encode] using Option.some.inj (frameAt_decode h₁ hk)

private theorem readStart {ws : List ℕ} (s : Fin 3 → Fin ws.length → ℕ)
    (j : Fin ws.length) (k : Fin 3) : start (table s) j k = s k j := by
  have hr := readRow s ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ⟨k.val, by omega⟩
  fin_cases k <;> simpa [start, time, row, j.isLt] using hr

private theorem readFinish {ws : List ℕ} (s : Fin 3 → Fin ws.length → ℕ)
    (j : Fin ws.length) : finish (table s) j = completed s j := by
  simpa [finish, row, j.isLt] using readRow s ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ 3

private theorem readCost {ws : List ℕ} (s : Fin 3 → Fin ws.length → ℕ)
    (j : ℕ) (hj : j ≤ ws.length) : cost (table s) j = suffix (weighted s) j := by
  have hr := readRow s ⟨j, Nat.lt_succ_of_le hj⟩ 4
  rcases hj.lt_or_eq with h | rfl
  · simpa [cost, row, h] using hr
  · simpa [cost, row, suffix_end] using hr

private theorem complete {ws : List ℕ} {es : List (ℕ × ℕ)} {K : ℕ}
    (hw : WellFormed (ws, es, K)) {s : Fin 3 → Fin ws.length → ℕ}
    (hs : IsUnitOpenShopSchedule 3 ws.length es s) (hb : (∑ j, weighted s j) ≤ K) :
    Valid ws es K (table s) := by
  constructor
  · rwa [readCost s 0 (Nat.zero_le _), suffix_zero]
  · rw [readCost s ws.length le_rfl, suffix_end]
  · intro j
    constructor
    · intro k
      rw [readStart, readFinish]
      refine ⟨Finset.le_sup (f := fun l => s l j + 1) (Finset.mem_univ k), ?_⟩
      intro l
      simp only [readStart]
      exact or_iff_not_imp_left.mpr fun hkl ht => hkl (hs.2.1 j ht)
    · rw [readFinish, readCost s (j.val + 1) j.isLt, readCost s j j.isLt.le, suffix_step]
      rfl
  · intro i j
    refine or_iff_not_imp_left.mpr fun hij k => ?_
    rw [readStart, readStart]
    exact fun ht => hij (hs.1 k ht)
  · intro e he
    obtain ⟨h₁, h₂⟩ := hw.2.1 e he
    refine ⟨h₁, h₂, fun k l => ?_⟩
    let i : Fin ws.length := ⟨e.1, h₁⟩
    let j : Fin ws.length := ⟨e.2, h₂⟩
    change start (table s) i k < start (table s) j l
    rw [readStart, readStart]
    exact hs.2.2 i j (by simpa [Prec, i, j] using he) k l
  · intro i j
    refine or_iff_not_imp_left.mpr fun hij => ⟨?_, ?_⟩
    · intro he
      exact hij (List.nodup_iff_injective_get.mp hw.1
        (hw.2.2.1 _ (List.get_mem _ _) _ (List.get_mem _ _) he))
    · intro he
      exact hij (List.nodup_iff_injective_get.mp hw.1
        (hw.2.2.2.1 _ (List.get_mem _ _) _ (List.get_mem _ _) he))

private theorem table_bound {x b : Bits} {ws : List ℕ} {es : List (ℕ × ℕ)} {K : ℕ}
    (hx : bitDecode x = some (ws, es, K)) (hb : decodeNat b = K) (hbl : b.length ≤ x.length)
    {s : Fin 3 → Fin ws.length → ℕ} (hs : ∀ k j, s k j < 3 * ws.length)
    (hK : (∑ j, weighted s j) ≤ K) :
    (table s).length ≤ 71 * (x.length + 1) ^ 2 := by
  let L := x.length + 1
  have hn := decoded_fst_list_length_le hx
  have hsize : K.size ≤ L := by
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le b
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hb, length_encodeNat] at h
    exact h.trans (Nat.succ_le_succ hbl)
  have hsmall (a : ℕ) (ha : a ≤ 3 * ws.length) : a.size ≤ 3 * L :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hrows (j : Fin (ws.length + 1)) :
      (bitEncode (row s j)).length ≤ 5 * (2 * (3 * L) + 1) := by
    have hval (a : ℕ) (ha : a ∈ row s j) : a.size ≤ 3 * L := by
      unfold row at ha
      split at ha
      · rename_i hj
        let q : Fin ws.length := ⟨j.val, hj⟩
        have hc : completed s q ≤ 3 * ws.length := by
          unfold completed completionTime
          exact Finset.sup_le fun k _ => hs k q
        have hcost := (Nat.size_le_size ((suffix_le_sum (weighted s) q.val).trans hK)).trans hsize
        change a ∈ [s 0 q, s 1 q, s 2 q, completed s q, suffix (weighted s) q] at ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl
        · exact hsmall _ (hs 0 q).le
        · exact hsmall _ (hs 1 q).le
        · exact hsmall _ (hs 2 q).le
        · exact hsmall _ hc
        · exact hcost.trans (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ha
        subst a
        simp
    have hlen : (row s j).length = 5 := by
      unfold row
      split <;> rfl
    simpa only [hlen] using list_nat_encode_length_le (row s j) (3 * L) hval
  change (((List.ofFn (row s)).map bitEncode).map delimit).flatten.length ≤ _
  rw [List.length_flatten, List.map_ofFn, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  have hsums := Finset.sum_le_sum (s := Finset.univ)
    (f := fun j => (delimit (bitEncode (row s j))).length)
    (g := fun _ : Fin (ws.length + 1) => 2 * (5 * (2 * (3 * L) + 1)) + 1)
    (fun j _ => by
      simp only [length_delimit]
      have := hrows j
      omega)
  refine hsums.trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hh := Nat.mul_le_mul_right (2 * (5 * (2 * (3 * L) + 1)) + 1)
    (show ws.length + 1 ≤ L from Nat.succ_le_succ hn)
  exact hh.trans (by
    change L * (2 * (5 * (2 * (3 * L) + 1)) + 1) ≤ 71 * L ^ 2
    have hpos : 1 ≤ L := Nat.succ_pos _
    nlinarith)

end Helpers

/-- **OPEN SHOP `O3|p_ij=1;chains|Σw_iC_i` belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem o3UnitChainsWeightedCompletion_mem_NP :
    o3UnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨Polynomial.C 71 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := F3UnitChainsWeightedCompletionInstance) x with
  | none => simp [o3UnitChainsWeightedCompletionDec, verify, hx]
  | some inst =>
    obtain ⟨ws, es, K⟩ := inst
    obtain ⟨hw, hr⟩ := decode_pair_fields hx
    obtain ⟨ha, hb⟩ := decode_pair_fields hr
    have hbl := (length_afterFrame_le (afterFrame x)).trans (length_afterFrame_le x)
    have hc := check_iff hw ha (Option.some.inj hb)
    simp only [o3UnitChainsWeightedCompletionDec, hx, decide_eq_true_eq, verify,
      Option.isSome_some, Bool.true_and]
    constructor
    · rintro ⟨wf, hf⟩
      obtain ⟨s, hs, hk, htime⟩ := compress hf
      exact ⟨table s, by simpa using table_bound hx (Option.some.inj hb) hbl htime hk,
        (hc _).mpr (complete wf hs hk)⟩
    · rintro ⟨t, _, ht⟩
      exact sound ((hc t).mp ht)

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion
