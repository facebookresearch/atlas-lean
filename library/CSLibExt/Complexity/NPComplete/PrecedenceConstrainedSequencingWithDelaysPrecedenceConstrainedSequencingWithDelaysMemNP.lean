/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelaysDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-!
# PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS belongs to NP

This module proves `precedenceConstrainedSequencingWithDelays_mem_NP`.
The certificate lists binary start times. The verifier checks distinctness, the time bound,
and every precedence edge. Strictly increasing start times also certify acyclicity.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelays

section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)

private def sumBits (x : List Bool) : List Bool :=
  firstFrame (Partition.reduceToSubsetSum x)

private theorem polySumBits : IsPolyTime sumBits :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

private theorem sumBits_two (a b : List Bool) :
    decodeNat (sumBits (delimit a ++ delimit b)) = decodeNat a + decodeNat b := by
  have hd : bitDecode (α := List ℕ) (delimit a ++ delimit b) =
      some [decodeNat a, decodeNat b] := by
    rw [decode_list_nat]
    have he : delimit a ++ delimit b = ([[a, b]].flatten.map delimit).flatten := by simp
    rw [he, undelimitBlocks_flatten_delimit]
    rfl
  simp [sumBits, Partition.reduceToSubsetSum, hd, Cslib.Complexity.Karp.encodeSS,
    firstFrame_delimit, List.sum_cons, List.sum_nil]

private def normStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool :=
  (some b, [b])

private def normFinish (q : Option Bool) : List Bool :=
  if q = some false then [true] else []

private theorem normScan (b : Bool) (x : List Bool) (q : Option Bool) :
    scan normStep normFinish q (b :: x) = (b :: x) ++ normFinish ((b :: x).getLast?) := by
  induction x generalizing b q with
  | nil => rfl
  | cons c x ih =>
    change b :: scan normStep normFinish (some b) (c :: x) =
      b :: ((c :: x) ++ normFinish ((c :: x).getLast?))
    exact congrArg (b :: ·) (ih c (some b))

private def normalized (w : List Bool) : List Bool :=
  frameMap normStep normFinish none w

private theorem normalized_decode {w : List Bool} {ss : List ℕ}
    (hw : bitDecode w = some ss) : normalized w = bitEncode ss := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some ss at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  rw [blocks_decode_sound hb]
  rw [normalized, frameMap_frames]
  have hn (b : List Bool) : scan normStep normFinish none b = encodeNat (decodeNat b) := by
    cases b with
    | nil => rfl
    | cons c b =>
      rw [normScan]
      have h := Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode (c :: b)
      unfold normFinish
      split_ifs with ht
      · simpa [Cslib.Complexity.FramedCNF.normalizeNat, ht] using h
      · simpa [Cslib.Complexity.FramedCNF.normalizeNat, ht] using h
  simp only [hn]
  have he : ss = bs.map decodeNat := by
    exact Option.some.inj (hm.symm.trans (mapM_decode_nat bs))
  rw [he]
  change _ = (((bs.map decodeNat).map encodeNat).map delimit).flatten
  simp only [List.map_map, Function.comp_def]

private theorem countCheck_iff (ss : List ℕ) :
    FrameCount.countCheck false (bitEncode ss) [false, false] ↔ ss.Nodup := by
  change (match undelimitBlocks ((ss.map encodeNat).map delimit).flatten with
    | none => false
    | some bs => bs.all fun b => decide (2 ≤ bs.count b) == false) = true ↔ _
  rw [undelimitBlocks_flatten_delimit]
  simp only [List.all_eq_true, beq_false, Bool.not_eq_true', decide_eq_false_iff_not]
  have hinj : Function.Injective encodeNat := by
    intro a b h
    simpa using congrArg decodeNat h
  rw [← List.nodup_map_iff hinj, List.nodup_iff_count_le_one]
  constructor
  · intro h b
    by_cases hb : b ∈ ss.map encodeNat
    · exact Nat.le_of_lt_succ (Nat.lt_of_not_ge (h b hb))
    · simp [List.count_eq_zero_of_not_mem hb]
  · intro h b _
    have := h b
    omega

private def localCheck (c d s : List Bool) : Bool :=
  (!decide (decodeNat (firstFrame c) < decodeNat d)) &&
    decide (decodeNat s < decodeNat (afterFrame c))

private def edgeCheck (c e : List Bool) : Bool :=
  frameLt (firstFrame e) (firstFrame c) && frameLt (afterFrame e) (firstFrame c) &&
    decide (decodeNat (sumBits (delimit (frameAt (firstFrame e) (afterFrame c)) ++
      delimit (frameAt (firstFrame e) (firstFrame c)))) <
        decodeNat (frameAt (afterFrame e) (afterFrame c)))

private def verifier (x w : List Bool) : Bool :=
  (bitDecode (α := PrecedenceConstrainedSequencingWithDelaysInstance) x).isSome &&
    (bitDecode (α := List ℕ) w).isSome &&
    (!decide (decodeNat (firstFrame (afterFrame (afterFrame x))) = 0)) &&
    (!decide (decodeNat (afterFrame (afterFrame (afterFrame x))) = 0)) &&
    all2 localCheck (afterFrame (afterFrame x)) (firstFrame x) w &&
    FrameCount.countCheck false (normalized w) [false, false] &&
    allF edgeCheck (delimit (firstFrame x) ++ w) (firstFrame (afterFrame x))

private theorem polyLocal : IsPolyTime fun z =>
    localCheck (firstFrame z) (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) := by
  exact combine Bool.and
    (polyNotB (polyNatLt (polyFirstFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyFirstFrame)))
    (polyNatLt (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp polyAfterFrame))

private theorem polyEdge : IsPolyTime fun z => edgeCheck (firstFrame z) (afterFrame z) := by
  have hc := polyFirstFrame
  have he := polyAfterFrame
  have hd := hc.comp polyFirstFrame
  have hw := hc.comp polyAfterFrame
  have hi := he.comp polyFirstFrame
  have hj := he.comp polyAfterFrame
  have hs := polyAppend ((polyFrameAt hi hw).comp polyDelimit)
    ((polyFrameAt hi hd).comp polyDelimit)
  exact combine Bool.and (combine Bool.and (polyFrameLt hi hd) (polyFrameLt hj hd))
    (polyNatLt (hs.comp polySumBits) (polyFrameAt hj hw))

private theorem polyVerifier : IsPolyTime fun z => verifier (firstFrame z) (afterFrame z) := by
  have hx := polyFirstFrame
  have hw := polyAfterFrame
  have hr := hx.comp polyAfterFrame
  have hb := hr.comp polyAfterFrame
  have hD := hb.comp polyFirstFrame
  have hK := hb.comp polyAfterFrame
  have hi := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)) (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hnorm := hw.comp (polyFrameMap normStep normFinish none)
  have hcnt := (polyPair hnorm (polyConst [false, false])).comp
    (FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (hi _ hx) ((polyDecodable_list polyDecodable_nat) _ hw))
      (polyNotB (polyNatEq hD (polyConst []))))
      (polyNotB (polyNatEq hK (polyConst []))))
      (polyAll2 polyLocal hb (hx.comp polyFirstFrame) hw)) hcnt)
    (polyAllF polyEdge (polyPack (hx.comp polyFirstFrame) hw) (hr.comp polyFirstFrame))

private def scheduleOK (i : PrecedenceConstrainedSequencingWithDelaysInstance)
    (ss : List ℕ) : Prop :=
  ss.length = i.1.length ∧ ss.Nodup ∧
    (∀ t : Task i, ss[t.val]! < i.2.2.2) ∧
    (∀ d ∈ i.1, d ≤ i.2.2.1) ∧
    ∀ e ∈ i.2.1, e.1 < i.1.length ∧ e.2 < i.1.length ∧
      ss[e.1]! + i.1[e.1]! < ss[e.2]!

private theorem verifier_decoded {x w : List Bool}
    {i : PrecedenceConstrainedSequencingWithDelaysInstance} {ss : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some ss) :
    verifier x w ↔ 0 < i.2.2.1 ∧ 0 < i.2.2.2 ∧ scheduleOK i ss := by
  have hf := decode_pair_fields hx
  have he := decode_pair_fields hf.2
  have hb := decode_pair_fields he.2
  have hD : decodeNat (firstFrame (afterFrame (afterFrame x))) = i.2.2.1 :=
    Option.some.inj hb.1
  have hK : decodeNat (afterFrame (afterFrame (afterFrame x))) = i.2.2.2 :=
    Option.some.inj hb.2
  have hl := all2_decode (P := localCheck)
    (c := afterFrame (afterFrame x)) hf.1 hw (Q := fun d s =>
      !decide (i.2.2.1 < d) && decide (s < i.2.2.2)) (by
        intro d s a b hd hs
        simp only [localCheck, hD, hK]
        have hda : decodeNat d = a := Option.some.inj hd
        have hsb : decodeNat s = b := Option.some.inj hs
        rw [hda, hsb])
  by_cases hlen : ss.length = i.1.length
  case neg =>
    rw [verifier, hl]
    simp [hlen, scheduleOK, eq_comm]
  have hedge : ∀ e a, bitDecode (α := ℕ × ℕ) e = some a →
      edgeCheck (delimit (firstFrame x) ++ w) e =
        decide (a.1 < i.1.length ∧ a.2 < i.1.length ∧
          ss[a.1]! + i.1[a.1]! < ss[a.2]!) := by
    intro e a ha
    have hp := decode_pair_fields ha
    have hai : decodeNat (firstFrame e) = a.1 := Option.some.inj hp.1
    have haj : decodeNat (afterFrame e) = a.2 := Option.some.inj hp.2
    simp only [edgeCheck, firstFrame_delimit, afterFrame_delimit,
      frameLt_decode hf.1, hai, haj]
    by_cases h1 : a.1 < i.1.length
    · by_cases h2 : a.2 < i.1.length
      · have hs1 := frameAt_decode hw (j := firstFrame e) (by omega)
        have hs2 := frameAt_decode hw (j := afterFrame e) (by omega)
        have hd1 := frameAt_decode hf.1 (j := firstFrame e) (by omega)
        have hs1' : decodeNat (frameAt (firstFrame e) w) = ss[a.1]! := by
          have := Option.some.inj hs1
          simpa [hai, getElem!_pos, hlen, h1] using this
        have hs2' : decodeNat (frameAt (afterFrame e) w) = ss[a.2]! := by
          have := Option.some.inj hs2
          simpa [haj, getElem!_pos, hlen, h2] using this
        have hd1' : decodeNat (frameAt (firstFrame e) (firstFrame x)) = i.1[a.1]! := by
          have := Option.some.inj hd1
          simpa [hai, getElem!_pos, h1] using this
        simp [h1, h2, sumBits_two, hs1', hs2', hd1']
      · simp [h2]
    · simp [h1]
  have hh := allF_decode he.1 hedge
  rw [verifier, hx, hw, hD, hK, hl, normalized_decode hw]
  simp only [Option.isSome_some, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, countCheck_iff, hh, List.all_eq_true]
  unfold scheduleOK
  constructor
  · rintro ⟨⟨⟨⟨hD, hK⟩, hln, hloc⟩, hn⟩, hed⟩
    refine ⟨by omega, by omega, hln.symm, hn, ?_, ?_, hed⟩
    · intro t
      have ht : t.val < ss.length := by simp [hlen]
      have hm : (i.1[t.val], ss[t.val]) ∈ i.1.zip ss :=
        by
          have hz : t.val < (i.1.zip ss).length := by simp; omega
          simpa only [List.getElem_zip] using List.getElem_mem hz
      have := hloc _ hm
      simpa [getElem!_pos, ht] using this.2
    · intro d hd
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hd
      have hs : n < ss.length := by omega
      have hm : (i.1[n], ss[n]) ∈ i.1.zip ss := by
        have hz : n < (i.1.zip ss).length := by simp; omega
        simpa only [List.getElem_zip] using List.getElem_mem hz
      have := hloc _ hm
      simpa using this.1
  · rintro ⟨hD, hK, hlen, hn, hbound, hdelay, hed⟩
    refine ⟨⟨⟨⟨by omega, by omega⟩, hlen.symm, ?_⟩, hn⟩, hed⟩
    intro p hp
    have hd := hdelay _ (List.of_mem_zip hp).1
    obtain ⟨n, hs, hn⟩ := List.getElem_of_mem (List.of_mem_zip hp).2
    have hi : n < i.1.length := by omega
    have ht := hbound ⟨n, hi⟩
    have ht' : p.2 < i.2.2.2 := by
      simpa [getElem!_pos, hs, hn] using ht
    exact ⟨by omega, ht'⟩

private theorem scheduleOK_iff (i : PrecedenceConstrainedSequencingWithDelaysInstance) :
    (∃ ss, scheduleOK i ss) ↔
      (∀ d ∈ i.1, d ≤ i.2.2.1) ∧
      (∀ e ∈ i.2.1, e.1 < i.1.length ∧ e.2 < i.1.length) ∧
      PrecedenceConstrainedSequencingWithDelaysFeasible i := by
  constructor
  · rintro ⟨ss, hlen, hn, hb, hd, he⟩
    refine ⟨hd, fun e hm => ⟨(he e hm).1, (he e hm).2.1⟩,
      fun t => ss[t.val]!, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro a b hab
      apply Fin.ext
      have ha : a.val < ss.length := by omega
      have hb : b.val < ss.length := by omega
      exact (hn.getElem_inj_iff (hi := ha) (hj := hb)).mp (by
        simpa [getElem!_pos, ha, hb] using hab)
    · intro a b hab
      change ss[b.val]! < ss[a.val]! at hab
      change ss[b.val]! + 1 ≤ ss[a.val]!
      omega
    · intro a b hab
      have := (he (a.val, b.val) hab).2.2
      simpa [delay, List.get_eq_getElem, getElem!_pos, a.isLt] using this
    · intro t
      change ss[t.val]! + 1 ≤ i.2.2.2
      have := hb t
      omega
  · rintro ⟨hd, he, σ, hσ, hlag, hb⟩
    refine ⟨List.ofFn σ, by simp, ?_, ?_, hd, ?_⟩
    · exact List.nodup_ofFn.mpr hσ.1
    · intro t
      simpa using hb t
    · intro e hm
      have ha := (he e hm).1
      have hb' := (he e hm).2
      refine ⟨ha, hb', ?_⟩
      have := hlag ⟨e.1, ha⟩ ⟨e.2, hb'⟩ hm
      simpa [delay, List.get_eq_getElem, getElem!_pos, ha, hb'] using this

private theorem feasible_acyclic {i : PrecedenceConstrainedSequencingWithDelaysInstance}
    (h : PrecedenceConstrainedSequencingWithDelaysFeasible i) :
    ∀ t : Task i, ¬ Relation.TransGen (Edge i) t t := by
  obtain ⟨σ, _, he, _⟩ := h
  have hlt {a b : Task i} (hab : Relation.TransGen (Edge i) a b) : σ a < σ b := by
    induction hab with
    | single hab => have := he _ _ hab; omega
    | tail _ hab ih => have := he _ _ hab; omega
  intro t ht
  exact Nat.lt_irrefl _ (hlt ht)

private theorem verifier_sound {x w : List Bool} (h : verifier x w) :
    precedenceConstrainedSequencingWithDelaysDec x := by
  have hx : (bitDecode (α := PrecedenceConstrainedSequencingWithDelaysInstance) x).isSome := by
    have hv := h
    simp only [verifier, Bool.and_eq_true] at hv
    exact hv.1.1.1.1.1.1
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hx
  have hw : (bitDecode (α := List ℕ) w).isSome := by
    have hv := h
    simp only [verifier, Bool.and_eq_true] at hv
    exact hv.1.1.1.1.1.2
  obtain ⟨ss, hs⟩ := Option.isSome_iff_exists.mp hw
  obtain ⟨hD, hK, hss⟩ := (verifier_decoded hi hs).mp h
  obtain ⟨hd, he, hf⟩ := (scheduleOK_iff i).mp ⟨ss, hss⟩
  have hWF : WellFormed i := ⟨he, feasible_acyclic hf, hD, hd, hK⟩
  simpa [precedenceConstrainedSequencingWithDelaysDec, hi] using And.intro hWF hf

private theorem certificate {x : List Bool} (hx : precedenceConstrainedSequencingWithDelaysDec x) :
    ∃ w, w.length ≤ x.length * (2 * (x.length + 1) + 1) ∧ verifier x w := by
  cases hi : bitDecode (α := PrecedenceConstrainedSequencingWithDelaysInstance) x with
  | none => simp [precedenceConstrainedSequencingWithDelaysDec, hi] at hx
  | some i =>
    have hh : WellFormed i ∧ PrecedenceConstrainedSequencingWithDelaysFeasible i := by
      simpa [precedenceConstrainedSequencingWithDelaysDec, hi] using hx
    obtain ⟨σ, hσ, hlag, hb⟩ := hh.2
    let ss := List.ofFn σ
    have hs : scheduleOK i ss := by
      refine ⟨by simp [ss], List.nodup_ofFn.mpr hσ.1, ?_, hh.1.2.2.2.1, ?_⟩
      · intro t
        have := hb t
        simpa [ss] using (show σ t < i.2.2.2 by omega)
      · intro e hm
        have ha := (hh.1.1 e hm).1
        have hb' := (hh.1.1 e hm).2
        refine ⟨ha, hb', ?_⟩
        have := hlag ⟨e.1, ha⟩ ⟨e.2, hb'⟩ hm
        simpa [ss, delay, List.get_eq_getElem, getElem!_pos, ha, hb'] using this
    have hlen : ss.length ≤ x.length := by
      simpa [ss] using decoded_fst_list_length_le hi
    have hsize : i.2.2.2.size ≤ x.length + 1 := by
      obtain ⟨p, r, hx, _, hr⟩ := decoded_pair_parts hi
      obtain ⟨q, s, hr', _, hs'⟩ := decoded_pair_parts hr
      obtain ⟨d, k, hs'', _, hk⟩ := decoded_pair_parts hs'
      have hk' : decodeNat k = i.2.2.2 := Option.some.inj hk
      have hh := Cslib.Complexity.FramedCNF.length_normalizeNat_le k
      rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hk',
        BinaryNatEncoding.length_encodeNat] at hh
      rw [hx, hr', hs'']
      simp only [List.length_append, length_delimit]
      omega
    have hsz : ∀ a ∈ ss, a.size ≤ x.length + 1 := by
      intro a ha
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp ha
      exact (Nat.size_le_size (by have := hb t; omega)).trans hsize
    refine ⟨bitEncode ss, (list_nat_encode_length_le ss _ hsz).trans
      (Nat.mul_le_mul_right _ hlen), ?_⟩
    exact (verifier_decoded hi (bitDecode_bitEncode ss)).mpr
      ⟨hh.1.2.2.1, hh.1.2.2.2.2, hs⟩

private theorem polyVerifierPair : IsPolyTime fun q : List Bool × List Bool =>
    verifier q.1 q.2 := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hp := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  apply MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw (hp.comp polyVerifier)
  rintro ⟨x, w⟩
  change verifier (firstFrame (delimit (unframeBits (firstFrame (bitEncode (x, w)))) ++
    unframeBits (afterFrame (bitEncode (x, w)))))
    (afterFrame (delimit (unframeBits (firstFrame (bitEncode (x, w)))) ++
      unframeBits (afterFrame (bitEncode (x, w))))) = verifier x w
  change verifier (firstFrame (delimit (unframeBits (firstFrame
    (delimit (bitEncode x) ++ bitEncode w))) ++ unframeBits (afterFrame
      (delimit (bitEncode x) ++ bitEncode w))))
    (afterFrame (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
      unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w)))) = _
  simp [firstFrame_delimit, afterFrame_delimit, unframeBits_encode]

end Helpers

/-- **PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem precedenceConstrainedSequencingWithDelays_mem_NP :
    precedenceConstrainedSequencingWithDelaysDec ∈ Cslib.Complexity.NP
    := by
  refine ⟨Polynomial.X * (Polynomial.C 2 * (Polynomial.X + 1) + 1),
    fun q => verifier q.1 q.2, ?_, ?_⟩
  · exact polyVerifierPair
  · intro x
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_one]
    exact ⟨fun hx => certificate hx, fun ⟨w, _, hw⟩ => verifier_sound hw⟩

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelays
