/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopReleaseWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MPMJobShopScheduleCheck
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|r_i;p_ij=1|Σw_iC_i` belongs to NP

This module proves that the two-machine multipurpose unit-time job shop with release dates and
total weighted completion time belongs to NP
(`multiPurposeUnitJobShopReleaseWeightedCompletion_mem_NP`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopReleaseWeightedCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open ResourceConstrainedScheduling (polyAddEq size_decodeNat_le)
open MinimumEquivalentDigraph (length_encode_list_le)
open JobShopScheduling (JobShopSchedulingInstance Task)
open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength eligible
  IsMPMJobShopSchedule MPMWellFormed)
open ThreeProcessorEqualLengthJobShop (Covers Covers_iff allTasks allTasks_iff allIx allIx_iff
  key_eq mem_below readAt polyAllIx polyAllTasks)
open MPMJobShopScheduleCheck (scheduleCheck scheduleCheck_iff polyScheduleCheck forall_task_iff
  fields)

/-! ### The check on encoded instances and certificates -/

-- A job has an operation, and every operation has length one and a nonempty set of eligible
-- machines, all among `1` and `2`.
private def jobOk (job : Bits) : Bool :=
  frameLt [] job && allF (fun _ o => decide (decodeNat (firstFrame o) = 1) &&
    frameLt [] (afterFrame o) && allF (fun _ M => decide (0 < decodeNat M) &&
      !decide (2 < decodeNat M)) [] (afterFrame o)) [] job

-- For the operation with key `p`, with the pairs, the jobs, the table and the job rows in `z`: it
-- starts no earlier than its release date, and the last operation of a job completes at the time
-- that the row of the job records.
private def opExtra (z p : Bits) : Bool :=
  let jobs := firstFrame (afterFrame z)
  let start := afterFrame (frameAt (afterFrame p)
    (frameAt (firstFrame p) (firstFrame (afterFrame (afterFrame z)))))
  !decide (decodeNat start < decodeNat (firstFrame (frameAt (firstFrame p) (firstFrame z)))) &&
    (!frameCountEq (encodeNat (decodeNat (afterFrame p) + 1)) (frameAt (firstFrame p) jobs) ||
      decide (decodeNat start + decodeNat (firstFrame (frameAt (afterFrame p)
        (frameAt (firstFrame p) jobs))) = decodeNat (firstFrame (frameAt (firstFrame p)
          (afterFrame (afterFrame (afterFrame z)))))))

-- For job `j`, with the pairs and the job rows in `z`: its running sum is its weight times its
-- completion time plus the running sum of job `j + 1`.
private def jobSum (z j : Bits) : Bool :=
  decide (decodeNat (afterFrame (frameAt j (afterFrame z))) =
    decodeNat (encodeNat (decodeNat (encodeNat (decodeNat (afterFrame (frameAt j (firstFrame z))) *
      decodeNat (firstFrame (frameAt j (afterFrame z))))) +
      decodeNat (afterFrame (frameAt (encodeNat (decodeNat j + 1)) (afterFrame z))))))

-- The certificate is a list of indices, a table with the machine and the start time of every
-- operation, checked by `MPMJobShopScheduleCheck.scheduleCheck`, and for every job its completion
-- time and the running sum of the weighted completion times from that job on, followed by a
-- closing row.
private def check (x w : Bits) : Bool :=
  let jobs := firstFrame (afterFrame (firstFrame x))
  let tab := firstFrame (afterFrame w)
  let rows := afterFrame (afterFrame w)
  decide (decodeNat (firstFrame (firstFrame x)) = 2) && allF (fun _ job => jobOk job) [] jobs &&
    all2 (fun _ _ _ => true) [] (afterFrame x) jobs &&
    scheduleCheck jobs (firstFrame w) tab &&
    allTasks opExtra (delimit (afterFrame x) ++ (delimit jobs ++ (delimit tab ++ rows)))
      (firstFrame w) tab &&
    allIx jobSum (delimit (afterFrame x) ++ rows) (firstFrame w) tab &&
    !decide (decodeNat (afterFrame (afterFrame (firstFrame x))) <
      decodeNat (afterFrame (frameAt [] rows)))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := MultiPurposeUnitJobShopReleaseWeightedCompletionInstance) q.1).isSome &&
    (bitDecode (α := List ℕ × List (List (ℕ × ℕ)) × List (ℕ × ℕ)) q.2).isSome && check q.1 q.2

/-! ### Polynomial time -/

private theorem polyVerify : IsPolyTime verify := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := hF.comp hu
  have hw := hA.comp hu
  have hjobs := (hx.comp hF |>.comp hA).comp hF
  have htab := (hw.comp hA).comp hF
  have hrows := (hw.comp hA).comp hA
  have hpairs := hx.comp hA
  have hjob : IsPolyTime fun s => jobOk (afterFrame s) := by
    have hop : IsPolyTime fun s : Bits =>
        decide (decodeNat (firstFrame (afterFrame s)) = 1) &&
          frameLt [] (afterFrame (afterFrame s)) && allF (fun _ M => decide (0 < decodeNat M) &&
            !decide (2 < decodeNat M)) [] (afterFrame (afterFrame s)) :=
      combine Bool.and (combine Bool.and (polyNatEq (hA.comp hF) (polyConst (encodeNat 1)))
        (polyFrameLt (polyConst []) (hA.comp hA)))
        (polyAllF (P := fun _ M => decide (0 < decodeNat M) && !decide (2 < decodeNat M))
          (combine Bool.and (polyNatLt (polyConst []) hA)
            (polyNotB (polyNatLt (polyConst (encodeNat 2)) hA))) (polyConst []) (hA.comp hA))
    exact combine Bool.and (polyFrameLt (polyConst []) hA) (polyAllF hop (polyConst []) hA)
  have hextra {z p : Bits → Bits} (hz : IsPolyTime z) (hp : IsPolyTime p) :
      IsPolyTime fun s => opExtra (z s) (p s) := by
    have hj := (hz.comp hA).comp hF
    have hs := (polyFrameAt (hp.comp hA) (polyFrameAt (hp.comp hF) (((hz.comp hA).comp hA).comp
      hF))).comp hA
    have hrel := polyNotB (polyNatLt hs ((polyFrameAt (hp.comp hF) (hz.comp hF)).comp hF))
    have hlast := polyFrameCountEq (polyEncodeAdd (hp.comp hA) (polyConst (encodeNat 1)))
      (polyFrameAt (hp.comp hF) hj)
    have hdone := polyAddEq hs ((polyFrameAt (hp.comp hA) (polyFrameAt (hp.comp hF) hj)).comp hF)
      ((polyFrameAt (hp.comp hF) (((hz.comp hA).comp hA).comp hA)).comp hF)
    exact combine Bool.and hrel (combine Bool.or (polyNotB hlast) hdone)
  have hsum {z j : Bits → Bits} (hz : IsPolyTime z) (hj : IsPolyTime j) :
      IsPolyTime fun s => jobSum (z s) (j s) := by
    have hr := hz.comp hA
    exact polyNatEq ((polyFrameAt hj hr).comp hA) (polyEncodeAdd (polyEncodeMul
      ((polyFrameAt hj (hz.comp hF)).comp hA) ((polyFrameAt hj hr).comp hF))
      ((polyFrameAt (polyEncodeAdd hj (polyConst (encodeNat 1))) hr).comp hA))
  have hnat := polyDecodable_nat
  have hpair := polyDecodable_prod hnat hnat
  have hinst : PolyDecodable MultiPurposeUnitJobShopReleaseWeightedCompletionInstance :=
    polyDecodable_prod (polyDecodable_prod hnat (polyDecodable_prod (polyDecodable_list
      (polyDecodable_list (polyDecodable_prod hnat (polyDecodable_list hnat)))) hnat))
      (polyDecodable_list hpair)
  have hcert : PolyDecodable (List ℕ × List (List (ℕ × ℕ)) × List (ℕ × ℕ)) :=
    polyDecodable_prod (polyDecodable_list hnat) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list hpair)) (polyDecodable_list hpair))
  have hcheck := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (polyNatEq ((hx.comp hF).comp hF) (polyConst (encodeNat 2)))
      (polyAllF (P := fun _ job => jobOk job) hjob (polyConst []) hjobs))
      (polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true])) (polyConst []) hpairs hjobs))
      (polyScheduleCheck hjobs (hw.comp hF) htab))
      (polyAllTasks (fun hz hp => hextra hz hp)
        (polyPack hpairs (polyPack hjobs (polyPack htab hrows))) (hw.comp hF) htab))
      (polyAllIx (fun hz hj => hsum hz hj) (polyPack hpairs hrows) (hw.comp hF) htab))
    (polyNotB (polyNatLt (((hx.comp hF).comp hA).comp hA)
      ((polyFrameAt (polyConst []) hrows).comp hA)))
  refine polyFromRaw (combine Bool.and (combine Bool.and (hinst _ hx) (hcert _ hw)) hcheck)
    fun ⟨x, w⟩ => ?_
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [verify, check, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, decode_encodeNat]

/-! ### The check on decoded data -/

section Decoded

variable {x : Bits} {i : MultiPurposeUnitJobShopReleaseWeightedCompletionInstance}

private theorem instance_fields (hx : bitDecode x = some i) :
    bitDecode (firstFrame (firstFrame x)) = some i.1.1 ∧
      bitDecode (firstFrame (afterFrame (firstFrame x))) = some i.1.2.1 ∧
      bitDecode (afterFrame (afterFrame (firstFrame x))) = some i.1.2.2 ∧
      bitDecode (afterFrame x) = some i.2 := by
  have hi := decode_pair_fields (decode_pair_fields hx).1
  have hj := decode_pair_fields hi.2
  exact ⟨hi.1, hj.1, hj.2, (decode_pair_fields hx).2⟩

private theorem jobOk_iff {b : Bits} {job : List (ℕ × List ℕ)} (h : bitDecode b = some job) :
    jobOk b = true ↔ job ≠ [] ∧ ∀ o ∈ job, o.1 = 1 ∧ o.2 ≠ [] ∧ ∀ M ∈ o.2, 1 ≤ M ∧ M ≤ 2 := by
  have h0 : decodeNat [] = 0 := rfl
  unfold jobOk
  rw [frameLt_decode h, allF_decode (Q := fun o : ℕ × List ℕ => decide (o.1 = 1) &&
    decide (0 < o.2.length) && o.2.all fun M => decide (0 < M) && !decide (2 < M)) h
    (fun c o hc => by
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hc
      rw [frameLt_decode h₂, allF_decode (Q := fun M => decide (0 < M) && !decide (2 < M)) h₂
        (fun d M hd => by rw [show decodeNat d = M from Option.some.inj hd]),
        show decodeNat (firstFrame c) = o.1 from Option.some.inj h₁, h0])]
  simp only [h0, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, Nat.pos_iff_ne_zero, Nat.one_le_iff_ne_zero, ne_eq,
    and_assoc, List.length_eq_zero_iff]

private theorem wf_iff (hx : bitDecode x = some i) :
    (decide (decodeNat (firstFrame (firstFrame x)) = 2) &&
        allF (fun _ job => jobOk job) [] (firstFrame (afterFrame (firstFrame x))) &&
        all2 (fun _ _ _ => true) [] (afterFrame x) (firstFrame (afterFrame (firstFrame x)))) =
        true ↔ WellFormed i := by
  obtain ⟨hm, hj, -, hp⟩ := instance_fields hx
  rw [allF_decode (Q := fun job : List (ℕ × List ℕ) => decide (job ≠ [] ∧ ∀ o ∈ job, o.1 = 1 ∧
    o.2 ≠ [] ∧ ∀ M ∈ o.2, 1 ≤ M ∧ M ≤ 2)) hj (fun b job hb => by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, jobOk_iff hb]),
    all2_decode (Q := fun _ _ => true) hp hj (fun _ _ _ _ _ _ => rfl),
    show decodeNat (firstFrame (firstFrame x)) = i.1.1 from Option.some.inj hm]
  simp only [WellFormed, MPMWellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    implies_true, and_true]
  constructor
  · rintro ⟨⟨hm2, hjobs⟩, hl⟩
    exact ⟨⟨hm2, fun job h => (hjobs job h).1, fun job h o ho => ((hjobs job h).2 o ho).2.1,
      fun job h o ho M hM => hm2 ▸ ((hjobs job h).2 o ho).2.2 M hM⟩,
      fun job h o ho => ((hjobs job h).2 o ho).1, hl⟩
  · rintro ⟨⟨hm2, hne, hμ, hM⟩, h1, hl⟩
    exact ⟨⟨hm2, fun job h => ⟨hne job h, fun o ho => ⟨h1 job h o ho, hμ job h o ho,
      fun M hm => hm2 ▸ hM job h o ho M hm⟩⟩⟩, hl⟩

private theorem extra_iff {pairs jobs tab rows r : Bits} {ns : List ℕ} {T : List (List (ℕ × ℕ))}
    (hp : bitDecode pairs = some i.2) (hj : bitDecode jobs = some i.1.2.1)
    (hr : bitDecode r = some ns) (ht : bitDecode tab = some T) (hc : Covers ns (0, T, 0))
    (hs : List.Forall₂ (fun row job => row.length = job.length) T i.1.2.1)
    (hl : i.2.length = i.1.2.1.length) :
    allTasks opExtra (delimit pairs ++ (delimit jobs ++ (delimit tab ++ rows))) r tab = true ↔
      ∀ o : Operation i.1, (i.2.getD o.1 (0, 0)).1 ≤ ((T.getD o.1 []).getD o.2 (0, 0)).2 ∧
        ((i.1.2.1.get o.1).length = o.2.val + 1 →
          ((T.getD o.1 []).getD o.2 (0, 0)).2 + opLength i.1 o =
            decodeNat (firstFrame (frameAt (encodeNat o.1) rows))) := by
  rw [allTasks_iff (i := (0, T, 0)) hr ht hc]
  simp only [key_eq]
  rw [forall_task_iff hs (fun j k => opExtra _ (delimit (encodeNat j) ++ encodeNat k) = true)]
  refine forall_congr' fun o => ?_
  obtain ⟨-, hb, hlen, -⟩ := fields hj ht hs o
  have h₁ : o.1.val < i.2.length := by rw [hl]; exact o.1.2
  have hrel : decodeNat (firstFrame (frameAt (encodeNat o.1) pairs)) = (i.2.getD o.1 (0, 0)).1 := by
    rw [List.getD_eq_getElem _ _ h₁]
    exact Option.some.inj (decode_pair_fields (readAt hp ⟨o.1, h₁⟩)).1
  simp only [opExtra, firstFrame_delimit, afterFrame_delimit, hb, hlen, hrel, decode_encodeNat,
    frameCountEq_decode (readAt hj o.1), Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, not_lt, imp_iff_not_or]

private theorem sum_iff {pairs rows r tab : Bits} {ns : List ℕ} {T : List (List (ℕ × ℕ))}
    (hp : bitDecode pairs = some i.2) (hr : bitDecode r = some ns) (ht : bitDecode tab = some T)
    (hc : Covers ns (0, T, 0)) (hl : i.2.length = T.length) :
    allIx jobSum (delimit pairs ++ rows) r tab = true ↔
      ∀ j < T.length, decodeNat (afterFrame (frameAt (encodeNat j) rows)) =
        (i.2.getD j (0, 0)).2 * decodeNat (firstFrame (frameAt (encodeNat j) rows)) +
          decodeNat (afterFrame (frameAt (encodeNat (j + 1)) rows)) := by
  rw [allIx_iff hr ht (mem_below hc ((Covers_iff _ _).mp hc).2.1), Fin.forall_iff]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have h₁ : j < i.2.length := by rw [hl]; exact hj
  have hw : decodeNat (afterFrame (frameAt (encodeNat j) pairs)) = (i.2.getD j (0, 0)).2 := by
    rw [List.getD_eq_getElem _ _ h₁]
    exact Option.some.inj (decode_pair_fields (readAt hp ⟨j, h₁⟩)).2
  simp only [jobSum, firstFrame_delimit, afterFrame_delimit, decode_encodeNat, hw,
    decide_eq_true_eq]

-- The check on a decoded instance, list of indices and table, with the job rows left encoded.
private theorem check_iff {w : Bits} (hx : bitDecode x = some i) {ns : List ℕ}
    {T : List (List (ℕ × ℕ))} (hr : bitDecode (firstFrame w) = some ns)
    (ht : bitDecode (firstFrame (afterFrame w)) = some T) :
    check x w = true ↔ WellFormed i ∧ Covers ns (0, T, 0) ∧
      List.Forall₂ (fun row job => row.length = job.length) T i.1.2.1 ∧
      IsMPMJobShopSchedule i.1 (fun t => ((T.getD t.1 []).getD t.2 (0, 0)).1)
        (fun t => ((T.getD t.1 []).getD t.2 (0, 0)).2) ∧
      (∀ o : Operation i.1, (i.2.getD o.1 (0, 0)).1 ≤ ((T.getD o.1 []).getD o.2 (0, 0)).2 ∧
        ((i.1.2.1.get o.1).length = o.2.val + 1 →
          ((T.getD o.1 []).getD o.2 (0, 0)).2 + opLength i.1 o =
            decodeNat (firstFrame (frameAt (encodeNat o.1) (afterFrame (afterFrame w)))))) ∧
      (∀ j < T.length, decodeNat (afterFrame (frameAt (encodeNat j) (afterFrame (afterFrame w)))) =
        (i.2.getD j (0, 0)).2 *
            decodeNat (firstFrame (frameAt (encodeNat j) (afterFrame (afterFrame w)))) +
          decodeNat (afterFrame (frameAt (encodeNat (j + 1)) (afterFrame (afterFrame w))))) ∧
      decodeNat (afterFrame (frameAt [] (afterFrame (afterFrame w)))) ≤ i.1.2.2 := by
  obtain ⟨-, hj, hK, hp⟩ := instance_fields hx
  have hK' : decodeNat (afterFrame (afterFrame (firstFrame x))) = i.1.2.2 := Option.some.inj hK
  simp only [check]
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, wf_iff hx,
    scheduleCheck_iff hj hr ht]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hK']
  constructor
  · rintro ⟨⟨⟨⟨hw, hc, hs, hsched⟩, he⟩, hsu⟩, hf⟩
    exact ⟨hw, hc, hs, hsched, (extra_iff hp hj hr ht hc hs hw.2.2).mp he,
      (sum_iff hp hr ht hc (hw.2.2.trans hs.length_eq.symm)).mp hsu, hf⟩
  · rintro ⟨hw, hc, hs, hsched, he, hsu, hf⟩
    exact ⟨⟨⟨⟨hw, hc, hs, hsched⟩, (extra_iff hp hj hr ht hc hs hw.2.2).mpr he⟩,
      (sum_iff hp hr ht hc (hw.2.2.trans hs.length_eq.symm)).mpr hsu⟩, hf⟩

-- A chain of running sums bounds the total.
private theorem sum_le_of_chain {n : ℕ} {S w C : ℕ → ℕ}
    (h : ∀ j < n, S j = w j * C j + S (j + 1)) : ∑ j ∈ Finset.range n, w j * C j ≤ S 0 := by
  suffices ∀ m ≤ n, ∑ j ∈ Finset.Ico (n - m) n, w j * C j + S n = S (n - m) by
    have := this n le_rfl
    rw [Nat.sub_self] at this
    rw [Finset.range_eq_Ico]
    omega
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have ha : n - (m + 1) + 1 = n - m := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot (show n - (m + 1) < n by omega), ha,
      h (n - (m + 1)) (by omega), ha, ← ih (by omega)]
    ring

private theorem sound {w : Bits} (hx : bitDecode x = some i) {ns : List ℕ}
    {T : List (List (ℕ × ℕ))} (hr : bitDecode (firstFrame w) = some ns)
    (ht : bitDecode (firstFrame (afterFrame w)) = some T) (h : check x w = true) :
    WellFormed i ∧ MultiPurposeUnitJobShopReleaseWeightedCompletionFeasible i := by
  obtain ⟨hw, -, hs, hsched, hx', hs', hfin⟩ := (check_iff hx hr ht).mp h
  refine ⟨hw, _, _, hsched, fun t => (hx' t).1,
    fun j => decodeNat (firstFrame (frameAt (encodeNat j.val) (afterFrame (afterFrame w)))),
    fun j k hk => ((hx' ⟨j, k⟩).2 hk.symm).symm, le_trans ?_ hfin⟩
  rw [Fin.sum_univ_eq_sum_range (fun j => (i.2.getD j (0, 0)).2 *
    decodeNat (firstFrame (frameAt (encodeNat j) (afterFrame (afterFrame w)))))]
  exact sum_le_of_chain (n := i.1.2.1.length) fun j hj => hs' j (hs.length_eq ▸ hj)

/-! ### A short certificate -/

-- Unit-time compression: the start times above `R` among `S` are renumbered consecutively after
-- `R`.
private def compress (S : Finset ℕ) (R s : ℕ) : ℕ :=
  if s ≤ R then s else R + (S.filter fun u => R < u ∧ u ≤ s).card

private theorem compress_lt {S : Finset ℕ} {R s s' : ℕ} (hs' : s' ∈ S) (h : s < s') :
    compress S R s < compress S R s' := by
  unfold compress
  split_ifs with h₁ h₂ h₂
  · exact h
  · have := (Finset.card_pos (s := S.filter fun u => R < u ∧ u ≤ s')).mpr
      ⟨s', Finset.mem_filter.mpr ⟨hs', by omega, le_rfl⟩⟩
    omega
  · omega
  · have hsub : (S.filter fun u => R < u ∧ u ≤ s) ⊆ S.filter fun u => R < u ∧ u ≤ s' :=
      fun u hu => by
        simp only [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, hu.2.1, hu.2.2.trans h.le⟩
    have := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
      ⟨s', Finset.mem_filter.mpr ⟨hs', by omega, le_rfl⟩, fun hm => by
        simp only [Finset.mem_filter] at hm
        omega⟩)
    omega

private theorem compress_le (S : Finset ℕ) (R s : ℕ) : compress S R s ≤ s := by
  unfold compress
  split_ifs with h
  · exact le_rfl
  · have := (Finset.card_le_card (s := S.filter fun u => R < u ∧ u ≤ s) (t := Finset.Ioc R s)
      fun u hu => by
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hu ⊢
        exact hu.2).trans_eq (Nat.card_Ioc R s)
    omega

private theorem le_compress (S : Finset ℕ) {R r s : ℕ} (hR : r ≤ R) (hs : r ≤ s) :
    r ≤ compress S R s := by
  by_cases h : s ≤ R
  · rw [compress, ite_eq_left h]
    exact hs
  · rw [compress, ite_eq_right h]
    exact hR.trans (Nat.le_add_right _ _)

private theorem compress_le_add (S : Finset ℕ) (R s : ℕ) : compress S R s ≤ R + S.card := by
  unfold compress
  split_ifs with h
  · omega
  · have := Finset.card_filter_le S fun u => R < u ∧ u ≤ s
    omega

-- Compressing the start times of a schedule with unit operations keeps it a schedule.
private theorem compress_schedule {I : MPMJobShopInstance} {a σ : Operation I → ℕ}
    (hunit : ∀ t, opLength I t = 1) (h : IsMPMJobShopSchedule I a σ) (R : ℕ) :
    IsMPMJobShopSchedule I a fun t => compress (Finset.univ.image σ) R (σ t) := by
  obtain ⟨helig, hmach, hchain⟩ := h
  have hS (t : Operation I) : σ t ∈ Finset.univ.image σ :=
    Finset.mem_image_of_mem σ (Finset.mem_univ t)
  refine ⟨helig, fun t t' hne ha hp hp' => ?_, fun j k k' hk => ?_⟩
  · have h := hmach t t' hne ha hp hp'
    rw [hunit, hunit] at h ⊢
    rcases h with h | h
    · exact Or.inl (compress_lt (hS t') h)
    · exact Or.inr (compress_lt (hS t) h)
  · have h := hchain j k k' hk
    rw [hunit] at h ⊢
    exact compress_lt (hS _) h

-- The table of a schedule: one row per job, with the machine and the start time of every
-- operation.
private def scheduleTable (I : MPMJobShopInstance) (a σ : Operation I → ℕ) :
    List (List (ℕ × ℕ)) :=
  List.ofFn fun j => List.ofFn fun k => (a ⟨j, k⟩, σ ⟨j, k⟩)

private theorem scheduleTable_getD {I : MPMJobShopInstance} (a σ : Operation I → ℕ)
    (t : Operation I) : ((scheduleTable I a σ).getD t.1 []).getD t.2 (0, 0) = (a t, σ t) := by
  simp [scheduleTable, List.getD_eq_getElem?_getD]

-- The rows of the jobs: completion times and running sums, then a closing row.
private def jobRows (n : ℕ) (D S : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range n).map (fun j => (D j, S j)) ++ [(0, 0)]

private theorem jobRows_read {n : ℕ} {D S : ℕ → ℕ} (hS : S n = 0) {j : ℕ} (hj : j ≤ n) :
    decodeNat (afterFrame (frameAt (encodeNat j) (bitEncode (jobRows n D S)))) = S j ∧
      (j < n → decodeNat (firstFrame (frameAt (encodeNat j) (bitEncode (jobRows n D S)))) =
        D j) := by
  have hl : decodeNat (encodeNat j) < (jobRows n D S).length := by simp [jobRows]; omega
  obtain ⟨h₁, h₂⟩ := decode_pair_fields (frameAt_decode (bitDecode_bitEncode _) hl)
  simp only [decode_encodeNat] at h₁ h₂
  rw [Option.some.inj h₁, Option.some.inj h₂]
  rcases Nat.lt_or_ge j n with h | h
  · simp [jobRows, List.getElem_append_left (as := (List.range n).map _) (by simpa using h), h]
  · obtain rfl : j = n := by omega
    simp [jobRows, hS]

private theorem input_sizes (hx : bitDecode x = some i) :
    i.1.2.1.length ≤ x.length ∧ (i.1.2.1.map List.length).sum ≤ x.length ∧
      (∀ p ∈ i.2, p.1.size ≤ x.length) ∧ i.1.2.2.size ≤ x.length + 1 := by
  obtain ⟨-, hj, hK, hp⟩ := instance_fields hx
  have h₁ := length_frames x
  have h₂ := length_frames (firstFrame x)
  have h₃ := length_frames (afterFrame (firstFrame x))
  have hn := decoded_list_length_le hj
  have hs := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hj
  have hr := sum_le_of_decode (fun p : ℕ × ℕ => p.1.size) (fun b p hb => by
    obtain ⟨q, r, rfl, hq, -⟩ := decoded_pair_parts hb
    have := size_decodeNat_le q
    rw [show decodeNat q = p.1 from Option.some.inj hq] at this
    simp only [List.length_append, length_delimit]
    omega) hp
  have hk := size_decodeNat_le (afterFrame (afterFrame (firstFrame x)))
  rw [show decodeNat (afterFrame (afterFrame (firstFrame x))) = i.1.2.2 from
    Option.some.inj hK] at hk
  refine ⟨by omega, by omega, fun p hp' => ?_, by omega⟩
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun p : ℕ × ℕ => p.1.size) hp')
  omega

private theorem cert_length {X : ℕ} {T : List (List (ℕ × ℕ))} {js : List (ℕ × ℕ)}
    (hT : T.length ≤ X)
    (hrow : ∀ row ∈ T, row.length ≤ X ∧ ∀ e ∈ row, e.1 ≤ 2 ∧ e.2 < 2 ^ (X + 2))
    (hjs : js.length ≤ X + 1) (hje : ∀ e ∈ js, e.1 < 2 ^ (X + 2) ∧ e.2.size ≤ X + 1) :
    (bitEncode (List.range (X + 1), T, js)).length ≤ 256 * (X + 1) ^ 3 := by
  have hns := bounded_nat_list_encode_length_le (List.range (X + 1)) (X + 1) (by simp)
    (fun _ h => List.mem_range.mp h)
  have hTe : (bitEncode T).length ≤ T.length * (2 * (X * (2 * (X + 7) + 1)) + 1) := by
    refine length_encode_list_le T _ fun row h => ?_
    refine (length_encode_list_le row (X + 7) fun e he => ?_).trans
      (Nat.mul_le_mul_right _ (hrow row h).1)
    obtain ⟨h₁, h₂⟩ := (hrow row h).2 e he
    have := Nat.size_le.mpr (show e.1 < 2 ^ 2 by omega)
    have := Nat.size_le.mpr h₂
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hje' : (bitEncode js).length ≤ js.length * (2 * (3 * X + 6) + 1) := by
    refine length_encode_list_le js _ fun e he => ?_
    have := Nat.size_le.mpr (hje e he).1
    have := (hje e he).2
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hT' := hTe.trans (Nat.mul_le_mul_right _ hT)
  have hjs' := hje'.trans (Nat.mul_le_mul_right _ hjs)
  change (delimit (bitEncode (List.range (X + 1))) ++
    (delimit (bitEncode T) ++ bitEncode js)).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith

private theorem complete (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : MultiPurposeUnitJobShopReleaseWeightedCompletionFeasible i) :
    ∃ c : List ℕ × List (List (ℕ × ℕ)) × List (ℕ × ℕ),
      check x (bitEncode c) = true ∧ (bitEncode c).length ≤ 256 * (x.length + 1) ^ 3 := by
  classical
  obtain ⟨a, σ, hsched, hrel, C, hC, hsum⟩ := hf
  obtain ⟨-, hj, hK, hp⟩ := instance_fields hx
  obtain ⟨hn, hN, hr, hKs⟩ := input_sizes hx
  have hunit (t : Operation i.1) : opLength i.1 t = 1 :=
    hw.2.1 _ (List.get_mem _ _) _ (List.get_mem _ _)
  have hne (j : Fin i.1.2.1.length) : 0 < (i.1.2.1.get j).length :=
    List.length_pos_iff_ne_nil.mpr (hw.1.2.1 _ (List.get_mem _ _))
  have hlen (j : Fin i.1.2.1.length) : (i.1.2.1.get j).length ≤ x.length :=
    (List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (List.get_mem _ j))).trans hN
  -- the largest release date
  obtain ⟨R, hR, hR2⟩ : ∃ R, (∀ j, (i.2.getD j (0, 0)).1 ≤ R) ∧ R ≤ 2 ^ x.length := by
    refine ⟨Finset.univ.sup fun j : Fin i.2.length => (i.2.get j).1, fun j => ?_,
      Finset.sup_le fun j _ => (Nat.size_le.mp (hr _ (List.get_mem _ j))).le⟩
    by_cases h : j < i.2.length
    · rw [List.getD_eq_getElem _ _ h]
      exact Finset.le_sup (f := fun j : Fin i.2.length => (i.2.get j).1)
        (Finset.mem_univ (⟨j, h⟩ : Fin i.2.length))
    · rw [List.getD_eq_default _ _ (not_lt.mp h)]
      exact Nat.zero_le _
  -- the compressed start times
  obtain ⟨τ, hτs, hτσ, hτr, hτb⟩ : ∃ τ : Operation i.1 → ℕ, IsMPMJobShopSchedule i.1 a τ ∧
      (∀ t, τ t ≤ σ t) ∧ (∀ t, (i.2.getD t.1 (0, 0)).1 ≤ τ t) ∧
      ∀ t, τ t ≤ 2 ^ x.length + x.length := by
    refine ⟨fun t => compress (Finset.univ.image σ) R (σ t), compress_schedule hunit hsched R,
      fun t => compress_le _ _ _, fun t => le_compress _ (hR _) (hrel t), fun t => ?_⟩
    have hcard : (Finset.univ.image σ).card ≤ x.length := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, Fintype.card_sigma]
      simpa using hN
    have := compress_le_add (Finset.univ.image σ) R (σ t)
    dsimp only
    omega
  -- completion times and running sums
  let last (j : Fin i.1.2.1.length) : Operation i.1 :=
    ⟨j, ⟨(i.1.2.1.get j).length - 1, Nat.sub_lt (hne j) Nat.one_pos⟩⟩
  let D : ℕ → ℕ := fun j => if h : j < i.1.2.1.length then τ (last ⟨j, h⟩) + 1 else 0
  let W : ℕ → ℕ := fun j => (i.2.getD j (0, 0)).2
  let S : ℕ → ℕ := fun j => ∑ l ∈ Finset.Ico j i.1.2.1.length, W l * D l
  have hS0 : S i.1.2.1.length = 0 := by simp [S]
  have hD (j : Fin i.1.2.1.length) : D j = τ (last j) + 1 := dite_eq_left j.2
  have hDC (j : Fin i.1.2.1.length) : D j ≤ C j := by
    have h₁ : C j = σ (last j) + opLength i.1 (last j) :=
      hC j (last j).2 (by simp only [last]; have := hne j; omega)
    have h₂ := hτσ (last j)
    rw [hunit] at h₁
    rw [hD]
    omega
  have hSK : S 0 ≤ i.1.2.2 := by
    refine le_trans ?_ hsum
    simp only [S, ← Finset.range_eq_Ico]
    rw [← Fin.sum_univ_eq_sum_range (fun l => W l * D l)]
    exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hDC j)
  let T := scheduleTable i.1 a τ
  let js := jobRows i.1.2.1.length D S
  have hT : bitDecode (bitEncode T) = some T := bitDecode_bitEncode T
  have hns : bitDecode (bitEncode (List.range (x.length + 1))) =
      some (List.range (x.length + 1)) := bitDecode_bitEncode _
  have hs : List.Forall₂ (fun row job => row.length = job.length) T i.1.2.1 :=
    List.forall₂_iff_get.mpr ⟨by simp [T, scheduleTable], fun j h₁ h₂ => by
      simp [T, scheduleTable]⟩
  have hc : Covers (List.range (x.length + 1)) (0, T, 0) := by
    rw [Covers_iff]
    refine ⟨fun n hn' => ?_, by simp [T, scheduleTable]; omega, fun row h => ?_⟩
    · rcases n with _ | n
      · exact Or.inl rfl
      · exact Or.inr ⟨n, by simp at hn' ⊢; omega, rfl⟩
    · simp only [T, scheduleTable, List.mem_ofFn] at h
      obtain ⟨j, rfl⟩ := h
      simp only [List.length_ofFn, List.mem_range]
      exact ⟨hne j, Nat.lt_succ_of_le (hlen j)⟩
  refine ⟨(List.range (x.length + 1), T, js), ?_, ?_⟩
  · rw [show bitEncode (List.range (x.length + 1), T, js) = delimit (bitEncode
      (List.range (x.length + 1))) ++ (delimit (bitEncode T) ++ bitEncode js) from rfl]
    refine (check_iff hx (by simp) (by simp)).mpr ⟨hw, hc, hs, ?_, fun o => ?_, fun j hj' => ?_, ?_⟩
    · simpa only [T, scheduleTable_getD] using hτs
    · simp only [T, scheduleTable_getD, afterFrame_delimit]
      refine ⟨hτr o, fun ho => ?_⟩
      rw [(jobRows_read hS0 o.1.2.le).2 o.1.2, hunit]
      obtain ⟨j, k⟩ := o
      rw [hD j]
      exact congrArg (fun k => τ ⟨j, k⟩ + 1) (Fin.ext (by simp only at ho ⊢; omega))
    · have hj'' : j < i.1.2.1.length := hs.length_eq ▸ hj'
      simp only [afterFrame_delimit]
      rw [(jobRows_read hS0 hj''.le).1, (jobRows_read hS0 hj''.le).2 hj'',
        (jobRows_read hS0 (show j + 1 ≤ i.1.2.1.length by omega)).1]
      simp only [S, W, Finset.sum_eq_sum_Ico_succ_bot hj'']
    · simp only [afterFrame_delimit]
      rw [show ([] : Bits) = encodeNat 0 from rfl, (jobRows_read hS0 (Nat.zero_le _)).1]
      exact hSK
  · refine cert_length (by simp [T, scheduleTable]; omega) (fun row h => ?_)
      (by simp [js, jobRows]; omega) (fun e he => ?_)
    · simp only [T, scheduleTable, List.mem_ofFn] at h
      obtain ⟨j, rfl⟩ := h
      refine ⟨by simpa using hlen j, fun e he => ?_⟩
      simp only [List.mem_ofFn] at he
      obtain ⟨k, rfl⟩ := he
      have hM := hw.1.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ k) _ (hsched.1 ⟨j, k⟩)
      have := hτb ⟨j, k⟩
      have := Nat.lt_two_pow_self (n := x.length)
      have := hw.1.1
      refine ⟨by omega, ?_⟩
      rw [pow_add]
      omega
    · simp only [js, jobRows, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
        at he
      rcases he with ⟨j, hj', rfl⟩ | rfl
      · have hSj : S j ≤ S 0 := Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left
          (Nat.zero_le j))
        have := Nat.lt_two_pow_self (n := x.length)
        have := hτb (last ⟨j, hj'⟩)
        refine ⟨?_, (Nat.size_le_size (hSj.trans hSK)).trans hKs⟩
        rw [hD ⟨j, hj'⟩, pow_add]
        omega
      · exact ⟨Nat.two_pow_pos _, by simp⟩

end Decoded

/-- **MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|r_i;p_ij=1|Σw_iC_i` belongs to NP.** A yes-instance has
a polynomially bounded certificate checkable in polynomial time. -/
public theorem multiPurposeUnitJobShopReleaseWeightedCompletion_mem_NP :
    multiPurposeUnitJobShopReleaseWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 256 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MultiPurposeUnitJobShopReleaseWeightedCompletionInstance) x with
  | none => simp [multiPurposeUnitJobShopReleaseWeightedCompletionDec, hx, verify]
  | some i =>
    simp only [multiPurposeUnitJobShopReleaseWeightedCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa using hlen, by simp [verify, hx, hc]⟩
    · rintro ⟨w, -, h⟩
      cases hc : bitDecode (α := List ℕ × List (List (ℕ × ℕ)) × List (ℕ × ℕ)) w with
      | none => simp [verify, hc] at h
      | some c =>
        simp only [verify, hx, hc, Option.isSome_some, Bool.true_and] at h
        obtain ⟨hr, hw'⟩ := decode_pair_fields hc
        exact sound hx hr (decode_pair_fields hw').1 h

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopReleaseWeightedCompletion
