/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValuesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SatVerifierSpec
import Mathlib.Data.List.Nodup

/-!
# Sequencing with two release times and two deadlines belongs to NP

The certificate gives a start and a finish for each job in input order. Checking the sum
against the supplied finish only needs the two-item SUBSET-SUM verifier. Both endpoints fit
within the deadline, giving a linear bound on the total certificate length.

The verifier compares every two interval frames. It allows a frame to be compared with itself,
but separately rejects repeated frames: otherwise two identical jobs could share one interval.
The restriction to two values is checked by looking for three distinct values in either field.

Only the input must decode under the instance encoding. For the witness, `all2` requires a
complete list of frames, but each payload is interpreted by the total `start` and `finish`
functions. Even noncanonical payloads therefore give actual times subject to all the checks.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValues

open ReleaseDeadlinesScheduling BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Word := List Bool

private def job (b : Word) : ℕ × ℕ × ℕ :=
  (decodeNat (firstFrame b), decodeNat (firstFrame (afterFrame b)),
    decodeNat (afterFrame (afterFrame b)))

private def start (c : Word) := decodeNat (firstFrame c)
private def finish (c : Word) := decodeNat (afterFrame c)

private def fits (_ : Word) (b c : Word) : Bool :=
  !decide (start c < (job b).2.1) && decide (start c + (job b).1 = finish c) &&
    !decide ((job b).2.2 < finish c)

private def apart (p q : Word) : Prop := finish p ≤ start q ∨ finish q ≤ start p

private def compatible (p q : Word) : Bool :=
  decide (p = q) || !decide (start q < finish p) || !decide (start p < finish q)

private def twoValues (f : Word → Word) (x : Word) : Bool :=
  allF (fun xs a => allF (fun ax b => allF (fun ab c =>
    decide (decodeNat (firstFrame ab) = decodeNat (afterFrame ab)) ||
    decide (decodeNat (firstFrame ab) = decodeNat (f c)) ||
    decide (decodeNat (afterFrame ab) = decodeNat (f c)))
    (delimit (firstFrame ax) ++ f b) (afterFrame ax)) (delimit (f a) ++ xs) xs) x x

private def valid (x : Word) : Bool :=
  allF (fun _ b => decide (0 < (job b).1) && decide (0 < (job b).2.2)) [] x &&
    twoValues (firstFrame ∘ afterFrame) x && twoValues (afterFrame ∘ afterFrame) x

private def verify (q : Word × Word) : Bool :=
  (bitDecode (α := ReleaseDeadlinesSchedulingInstance) q.1).isSome && valid q.1 &&
    all2 fits [] q.1 q.2 && FrameCount.countCheck false q.2 [true, true] &&
    allF (fun w p => allF compatible p w) q.2 q.2

/-! ### Reading the checks on frames -/

private theorem jobs_of_decode {x : Word} {i : ReleaseDeadlinesSchedulingInstance}
    (h : bitDecode x = some i) : ∃ bs, undelimitBlocks x = some bs ∧ bs.map job = i := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some i at h
  obtain ⟨bs, hx, hi⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨bs, hx, ?_⟩
  clear h hx
  rw [List.mapM_eq_some_iff_forall₂] at hi
  induction hi with
  | nil => rfl
  | @cons b t bs ts hbt _ ih =>
    obtain ⟨hp, hrd⟩ := decode_pair_fields hbt
    obtain ⟨hr, hd⟩ := decode_pair_fields hrd
    have he : job b = t := Prod.ext (Option.some.inj hp)
      (Prod.ext (Option.some.inj hr) (Option.some.inj hd))
    rw [List.map_cons, he, ih]

private theorem twoValues_iff (f : Word → Word) {x : Word} {bs : List Word}
    (hx : undelimitBlocks x = some bs) : twoValues f x = true ↔
      (bs.map fun b => decodeNat (f b)).toFinset.card ≤ 2 := by
  simp only [twoValues, allF, hx, List.all_eq_true, firstFrame_delimit, afterFrame_delimit,
    Bool.or_eq_true, decide_eq_true_eq, ← not_lt, Finset.two_lt_card, List.mem_toFinset,
    List.mem_map]
  constructor
  · rintro h ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, hab, hac, hbc⟩
    exact (h a ha b hb c hc).elim (fun e => e.elim hab hac) hbc
  · intro h a ha b hb c hc
    by_contra! hn
    exact h ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, hn.1.1, hn.1.2, hn.2⟩

private theorem valid_iff {x : Word} {bs : List Word} (hx : undelimitBlocks x = some bs) :
    valid x = true ↔ WellFormed (bs.map job) := by
  rw [valid, Bool.and_eq_true, Bool.and_eq_true, twoValues_iff _ hx, twoValues_iff _ hx]
  simp only [WellFormed, allF, hx, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.forall_mem_map, List.map_map, and_assoc]
  rfl

private theorem count_iff {w : Word} {cs : List Word} (hw : undelimitBlocks w = some cs) :
    FrameCount.countCheck false w [true, true] = true ↔ cs.Nodup := by
  simp only [FrameCount.countCheck, hw, List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not,
    List.length_cons, List.length_nil, List.nodup_iff_count_eq_one]
  constructor
  · intro h c hc
    have := List.count_pos_iff.mpr hc
    have := h c hc
    omega
  · intro h c hc
    rw [h c hc]
    decide

private theorem pairwise_iff (cs : List Word) :
    cs.Nodup ∧ (∀ p ∈ cs, ∀ q ∈ cs, compatible p q = true) ↔
      cs.Pairwise (fun p q => p ≠ q ∧ apart p q) := by
  have spec (p q : Word) : compatible p q = true ↔ p = q ∨ apart p q := by
    simp [compatible, apart, or_assoc]
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.pairwise_cons, List.nodup_cons]
    constructor
    · rintro ⟨⟨hn, hd⟩, h⟩
      refine ⟨fun q hq => ?_, ih.mp ⟨hd, fun p hp q hq => h p (by simp [hp]) q (by simp [hq])⟩⟩
      have ne : c ≠ q := by rintro rfl; exact hn hq
      exact ⟨ne, ((spec c q).mp (h c (by simp) q (by simp [hq]))).resolve_left ne⟩
    · rintro ⟨hc, ht⟩
      obtain ⟨hd, h⟩ := ih.mpr ht
      refine ⟨⟨fun hm => (hc c hm).1 rfl, hd⟩, ?_⟩
      simp only [List.forall_mem_cons]
      exact ⟨⟨(spec c c).mpr (.inl rfl), fun q hq => (spec c q).mpr (.inr (hc q hq).2)⟩,
        fun p hp => ⟨(spec p c).mpr (.inr (Or.symm (hc p hp).2)), h p hp⟩⟩

private def within (b c : Word) : Prop :=
  (job b).2.1 ≤ start c ∧ start c + (job b).1 = finish c ∧ finish c ≤ (job b).2.2

private theorem verify_iff {x w : Word} {bs cs : List Word}
    (hi : bitDecode x = some (bs.map job)) (hx : undelimitBlocks x = some bs)
    (hw : undelimitBlocks w = some cs) : verify (x, w) = true ↔
      WellFormed (bs.map job) ∧ bs.length = cs.length ∧
      (∀ p ∈ bs.zip cs, within p.1 p.2) ∧ cs.Pairwise (fun p q => p ≠ q ∧ apart p q) := by
  rw [← pairwise_iff]
  simp only [verify, hi, Option.isSome_some, Bool.and_eq_true, valid_iff hx, all2, hx, hw,
    List.all_eq_true, fits, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, decide_eq_true_eq,
    count_iff hw, allF, true_and, and_assoc, within]

/-! ### Soundness and short witnesses -/

private theorem sound {x w : Word} {bs : List Word}
    (hi : bitDecode x = some (bs.map job)) (hx : undelimitBlocks x = some bs)
    (h : verify (x, w) = true) :
    WellFormed (bs.map job) ∧ ReleaseDeadlinesSchedulingFeasible (bs.map job) := by
  cases hw : undelimitBlocks w with
  | none => simp [verify, all2, hw] at h
  | some cs =>
    obtain ⟨hv, hl, hfit, hp⟩ := (verify_iff hi hx hw).mp h
    have atJob (j : ℕ) (hj : j < bs.length) : within bs[j] cs[j] := by
      have hz : j < (bs.zip cs).length := by simp [← hl, hj]
      have := hfit _ (List.getElem_mem hz)
      simpa only [List.getElem_zip] using this
    refine ⟨hv, cs.map start, by simp [hl], ?_, ?_⟩
    · intro j hj
      simp only [List.length_map] at hj
      obtain ⟨hr, he, hd⟩ := atJob j hj
      rw [List.getD_eq_getElem _ _ (by simpa), List.getD_eq_getElem _ _ (by simpa [← hl]),
        List.getElem_map, List.getElem_map, he]
      exact ⟨hr, hd⟩
    · intro a ha b hb hab
      simp only [List.length_map] at ha hb
      have hd := (List.pairwise_iff_getElem.mp hp a b (by omega) (by omega) hab).2
      simp only [List.getD_eq_getElem _ _ (show a < (cs.map start).length by simpa [← hl]),
        List.getD_eq_getElem _ _ (show b < (cs.map start).length by simpa [← hl]),
        List.getD_eq_getElem _ _ (show a < (bs.map job).length by simpa),
        List.getD_eq_getElem _ _ (show b < (bs.map job).length by simpa), List.getElem_map,
        (atJob a ha).2.1, (atJob b hb).2.1]
      exact hd

private def interval (b : Word) (s : ℕ) : Word :=
  delimit (encodeNat s) ++ encodeNat (s + (job b).1)

@[simp] private theorem start_interval (b : Word) (s : ℕ) : start (interval b s) = s := by
  simp [start, interval]

@[simp] private theorem finish_interval (b : Word) (s : ℕ) :
    finish (interval b s) = s + (job b).1 := by
  simp [finish, interval]

private def certificate (bs : List Word) (ss : List ℕ) :=
  (bs.zip ss).map fun p => interval p.1 p.2

private theorem short (bs : List Word) (ss : List ℕ)
    (h : ∀ p ∈ bs.zip ss, p.2 + (job p.1).1 ≤ (job p.1).2.2) :
    ((certificate bs ss).map delimit).flatten.length ≤ 9 * (bs.map delimit).flatten.length := by
  induction bs generalizing ss with
  | nil => simp [certificate]
  | cons b bs ih =>
    cases ss with
    | nil => simp [certificate]
    | cons s ss =>
      simp only [List.zip_cons_cons, List.forall_mem_cons] at h
      have hd : (job b).2.2.size ≤ b.length + 1 := by
        have hn := Cslib.Complexity.FramedCNF.length_normalizeNat_le (afterFrame (afterFrame b))
        rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
          BinaryNatEncoding.length_encodeNat] at hn
        exact hn.trans (Nat.succ_le_succ ((length_afterFrame_le _).trans (length_afterFrame_le _)))
      have he := (Nat.size_le_size h.1).trans hd
      have hs := (Nat.size_le_size (Nat.le_add_right s (job b).1)).trans he
      have ht := ih ss h.2
      simp only [certificate, List.zip_cons_cons, List.map_cons, List.flatten_cons, interval,
        List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat] at ht ⊢
      omega

private theorem complete {x : Word} {bs : List Word}
    (hi : bitDecode x = some (bs.map job)) (hx : undelimitBlocks x = some bs)
    (hv : WellFormed (bs.map job)) (hf : ReleaseDeadlinesSchedulingFeasible (bs.map job)) :
    ∃ w : Word, w.length ≤ 9 * x.length ∧ verify (x, w) = true := by
  obtain ⟨ss, hl, htime, hdis⟩ := hf
  simp only [List.length_map] at hl htime hdis
  have times : ∀ p ∈ bs.zip ss, (job p.1).2.1 ≤ p.2 ∧ p.2 + (job p.1).1 ≤ (job p.1).2.2 := by
    rw [List.forall_mem_iff_getElem]
    intro j hj
    simp only [List.length_zip, lt_min_iff] at hj
    have h := htime j hj.1
    rw [List.getD_eq_getElem _ _ (by simpa using hj.1), List.getD_eq_getElem _ _ hj.2,
      List.getElem_map] at h
    simpa only [List.getElem_zip] using h
  let cs := certificate bs ss
  have hc : cs.length = bs.length := by simp [cs, certificate, hl]
  refine ⟨(cs.map delimit).flatten, ?_, ?_⟩
  · rw [blocks_decode_sound hx]
    exact short bs ss fun p hp => (times p hp).2
  rw [verify_iff hi hx (undelimitBlocks_flatten_delimit cs)]
  refine ⟨hv, hc.symm, ?_, ?_⟩
  · rw [List.forall_mem_iff_getElem]
    intro j hj
    have hz : j < (bs.zip ss).length := by simpa [hc, hl] using hj
    have ht := times _ (List.getElem_mem hz)
    simpa only [List.getElem_zip, cs, certificate, List.getElem_map, within, start_interval,
      finish_interval, true_and] using ht
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    rw [hc] at ha hb
    have h := hdis a ha b hb hab
    simp only [List.getD_eq_getElem _ _ (show a < ss.length by omega),
      List.getD_eq_getElem _ _ (show b < ss.length by omega),
      List.getD_eq_getElem _ _ (show a < (bs.map job).length by simpa),
      List.getD_eq_getElem _ _ (show b < (bs.map job).length by simpa), List.getElem_map] at h
    have pos (j : ℕ) (hj : j < bs.length) := (hv.1 _ (List.mem_map_of_mem (f := job)
      (List.getElem_mem hj))).1
    simp only [cs, certificate, List.getElem_map, List.getElem_zip, apart, finish_interval,
      start_interval]
    refine ⟨fun he => ?_, h⟩
    have hs := congrArg start he
    simp only [start_interval] at hs
    have := pos a ha
    have := pos b hb
    omega

/-! ### Polynomial running time -/

-- Appending a top bit makes the numerical comparison sensitive to every bit, including
-- high zeroes. The exception for self-comparison must use the same equality as `countCheck`.
private theorem polyCompatible : IsPolyTime fun s => compatible (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have inj : Function.Injective (fun p : Word => decodeNat (p ++ [true])) := by
    have canon (p : Word) : encodeNat (decodeNat (p ++ [true])) = p ++ [true] :=
      (Cslib.Complexity.SatVerifier.encodeNat_decodeNat_eq_iff _).mpr (.inr (by simp))
    intro p q h
    apply List.append_cancel_right (bs := [true])
    exact (canon p).symm.trans ((congrArg encodeNat h).trans (canon q))
  have he := polyNatEq (polyAppend hF (polyConst [true])) (polyAppend hA (polyConst [true]))
  have hEq : IsPolyTime fun s => decide (firstFrame s = afterFrame s) := by
    convert he using 1
    funext s
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact inj.eq_iff.symm)
  exact combine Bool.or (combine Bool.or hEq (polyNotB (polyNatLt (hA.comp hF) (hF.comp hA))))
    (polyNotB (polyNatLt (hF.comp hF) (hA.comp hA)))

private theorem polyTwoValues {f X : Word → Word} (hf : IsPolyTime f) (hX : IsPolyTime X) :
    IsPolyTime fun s => twoValues f (X s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  unfold twoValues
  refine polyAllF ?_ hX hX
  refine polyAllF ?_ (polyPack (hA.comp hf) hF) hF
  refine polyAllF ?_ (polyPack (hF.comp hF) (hA.comp hf)) (hF.comp hA)
  exact combine Bool.or (combine Bool.or (polyNatEq (hF.comp hF) (hF.comp hA))
    (polyNatEq (hF.comp hF) (hA.comp hf))) (polyNatEq (hF.comp hA) (hA.comp hf))

open Cslib.Complexity.Karp Cslib.Complexity.FramedCNF in
private theorem polyFits : IsPolyTime fun s =>
    fits (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hb := polyAfterFrame.comp polyFirstFrame
  have hc := polyAfterFrame.comp polyAfterFrame
  have hs := hc.comp polyFirstFrame
  have he := hc.comp polyAfterFrame
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  refine combine Bool.and (combine Bool.and
    (polyNotB (polyNatLt hs ((hb.comp polyAfterFrame).comp polyFirstFrame))) ?_)
    (polyNotB (polyNatLt ((hb.comp polyAfterFrame).comp polyAfterFrame) he))
  -- Select both summands, with the proposed finish as the target.
  have hss := polyPack (he.comp hn) (polyPack (hs.comp hn)
    (((hb.comp polyFirstFrame).comp hn).comp polyDelimit))
  convert (polyPair hss (polyConst [true, true])).comp isPolyTime_ssCheck using 1
  funext s
  simp only [Function.comp_apply, normalizeNat_eq_encode_decode]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  let b := firstFrame (afterFrame s)
  let c := afterFrame (afterFrame s)
  simpa [encodeSS, SSVerify.pick, start, finish, job, b, c] using
    (SSVerify.ssCheck_encode [start c, (job b).1] (finish c) [true, true]).symm

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hd : PolyDecodable ReleaseDeadlinesSchedulingInstance :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hA := polyAfterFrame
  have hF := polyFirstFrame
  have hp : IsPolyTime fun s => decide (0 < (job (afterFrame s)).1) &&
      decide (0 < (job (afterFrame s)).2.2) :=
    combine Bool.and (polyNatLt (polyConst []) (hA.comp hF))
      (polyNatLt (polyConst []) ((hA.comp hA).comp hA))
  have hv : IsPolyTime fun s => valid (unframeBits (firstFrame s)) :=
    combine Bool.and (combine Bool.and (polyAllF (P := fun _ b =>
      decide (0 < (job b).1) && decide (0 < (job b).2.2)) hp (polyConst []) hx)
      (polyTwoValues (hA.comp hF) hx)) (polyTwoValues (hA.comp hA) hx)
  have hpair := polyAllF (P := fun w p => allF compatible p w)
    (polyAllF polyCompatible hA hF) hw hw
  have hcount := (polyPair hw (polyConst [true, true])).comp
    (FrameCount.isPolyTime_countCheck false)
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (hd _ hx) hv)
    (polyAll2 polyFits (polyConst []) hx hw)) hcount) hpair
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-- **SEQUENCING WITH RELEASE TIMES AND DEADLINES belongs to NP with two release times and two
deadlines.** A yes-instance has a polynomially bounded certificate checkable in polynomial time.
-/
public theorem sequencingWithReleaseTimesAndDeadlinesTwoValues_mem_NP :
    sequencingWithReleaseTimesAndDeadlinesTwoValuesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 9 * Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hi : bitDecode (α := ReleaseDeadlinesSchedulingInstance) x with
  | none => simp [sequencingWithReleaseTimesAndDeadlinesTwoValuesDec, hi, verify]
  | some i =>
    obtain ⟨bs, hx, rfl⟩ := jobs_of_decode hi
    simp only [sequencingWithReleaseTimesAndDeadlinesTwoValuesDec, hi, decide_eq_true_eq]
    constructor
    · rintro ⟨hv, hf⟩
      simpa using complete hi hx hv hf
    · rintro ⟨w, -, h⟩
      exact sound hi hx h

end MetaMathlibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValues
