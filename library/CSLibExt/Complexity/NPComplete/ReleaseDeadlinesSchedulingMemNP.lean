/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ReleaseDeadlinesSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SINGLE-MACHINE SCHEDULING WITH RELEASE TIMES AND DEADLINES belongs to NP

A certificate is a list of records `(t, s, e)` of natural numbers, one per job and in the order of
the jobs: a tag `t`, a start time `s` and a completion time `e`. The check asks that there are as
many records as jobs, that each job `(p, r, d)` and its record satisfy `r ≤ s`, `s + p = e` and
`e ≤ d`, that no two records are written as the same bit string, and that any two records
`(t, s, e)` and `(t', s', e')` written as different bit strings satisfy `e ≤ s'` or `e' ≤ s`.
The tags serve only to make the records of different jobs differ: without them, two jobs of
processing time `0` started at the same time would have equal records. Comparing records as bit
strings, in both the distinctness test and the pair test, keeps the two tests consistent even when
a number is written in a noncanonical binary form.

* `sound`, `complete`: a passing certificate gives the start times of a feasible schedule, and the
  certificate of the start times of a feasible schedule, with each job's index as its tag, passes.
  That certificate has at most `10 (|x| + 1)²` bits on an encoding `x`
  (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`). The multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` with bound two tests that the records
  are pairwise different, and whether two records are equal; the SUBSET-SUM certificate check
  `Cslib.Complexity.Karp.SSVerify.ssCheck` decides each sum `s + p = e`.
* `releaseDeadlinesScheduling_mem_NP`: SINGLE-MACHINE SCHEDULING WITH RELEASE TIMES AND DEADLINES
  belongs to NP.

Some declarations are adapted from other modules. From `ConjunctiveBooleanQueryMemNP.lean`: the
verifier and its polynomial-time proof (`verify`, `verify_of_decode_none_left`, `polyCheckRaw`,
`polyVerify`); the test that every two records pass `pairRaw`, the last conjunct of `checkRaw`,
from the last conjunct of `checkRaw` there; the length bounds `length_encode_le`, from the private
`length_encode_pairs_le`, and `length_certificateOf_le`, from the private
`length_certificateOf_le_of_decode`, with the private `size_decodeNat_le` written out; and the
proof of `releaseDeadlinesScheduling_mem_NP`, from that of `conjunctiveBooleanQuery_mem_NP`. From
`KAnonymityMemNP.lean`: `addRaw`, `addRaw_iff` and `polyAddRaw`, from the private `guard`,
`guard_iff` and `polyGuard`; `countCheck_frames_two`, from the private `countCheck_frames` and the
counting steps of the private `canon_iff`; and `frames_of_decode`, from the forward direction of
the private `bitDecode_list_iff`. `frames_of_decode` also follows the private `blocks_of_decode` of
`FrameLoop.lean`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ReleaseDeadlinesScheduling

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The certificate and the check on decoded jobs -/

/-- Certificates: lists of records `(t, s, e)` of natural numbers, read as a tag `t`, a start time
`s` and a completion time `e`. -/
private abbrev Certificate := List (ℕ × ℕ × ℕ)

/-- Whether a job `(p, r, d)` and a record `(t, s, e)` satisfy `r ≤ s`, `s + p = e` and
`e ≤ d`. -/
private def jobOk (job rec : ℕ × ℕ × ℕ) : Bool :=
  decide (job.2.1 ≤ rec.2.1) && decide (rec.2.1 + job.1 = rec.2.2) && decide (rec.2.2 ≤ job.2.2)

/-! ### The check on raw bit strings -/

/-- Whether the values of the binary payloads `a`, `b` and `c` satisfy `a + b = c`, decided by the
SUBSET-SUM certificate check on the instance with the numbers `a` and `b` and the target `c`, each
written in canonical binary, and the mask that selects both numbers. -/
private def addRaw (a b c : List Bool) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck
    (delimit (normalizeNat c) ++ (delimit (normalizeNat a) ++ delimit (normalizeNat b)))
    [true, true]

/-- Whether a job and a record, given by bit strings `J = δ(p) δ(r) d` and `P = δ(t) δ(s) e`,
where `δ` is the self-delimiting form, have binary payloads with values satisfying `r ≤ s`,
`s + p = e` and `e ≤ d`. The first argument is not used. -/
private def jobRaw (_ J P : List Bool) : Bool :=
  !decide (decodeNat (firstFrame (afterFrame P)) < decodeNat (firstFrame (afterFrame J))) &&
    addRaw (firstFrame (afterFrame P)) (firstFrame J) (afterFrame (afterFrame P)) &&
    !decide (decodeNat (afterFrame (afterFrame J)) < decodeNat (afterFrame (afterFrame P)))

/-- Whether two records, given by bit strings `P = δ(t) δ(s) e` and `Q = δ(t') δ(s') e'`, where
`δ` is the self-delimiting form, are the same bit string or have binary payloads with values
satisfying `e ≤ s'` or `e' ≤ s`. -/
private def pairRaw (P Q : List Bool) : Bool :=
  !FrameCount.countCheck false (delimit P ++ delimit Q) [true, true] ||
    !decide (decodeNat (firstFrame (afterFrame Q)) < decodeNat (afterFrame (afterFrame P))) ||
    !decide (decodeNat (firstFrame (afterFrame P)) < decodeNat (afterFrame (afterFrame Q)))

/-- The check on a raw instance `x` and a raw certificate `w`: `x` and `w` list equally many
frames, the jobs and the records pass `jobRaw` position by position, no two records are the same
bit string, and every two records pass `pairRaw`. -/
private def checkRaw (x w : List Bool) : Bool :=
  all2 jobRaw [] x w && FrameCount.countCheck false w [true, true] &&
    allF (fun c P => allF pairRaw P c) w w

/-- **The verifier.** Whether the first bit string decodes as an instance, the second decodes as a
certificate, and the two pass the check. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ReleaseDeadlinesSchedulingInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw checks on decoded payloads -/

private theorem addRaw_iff (a b c : List Bool) :
    addRaw a b c = true ↔ decodeNat a + decodeNat b = decodeNat c := by
  have he : delimit (normalizeNat c) ++ (delimit (normalizeNat a) ++ delimit (normalizeNat b)) =
      Cslib.Complexity.Karp.encodeSS [decodeNat a, decodeNat b] (decodeNat c) := by
    simp [Cslib.Complexity.Karp.encodeSS, normalizeNat_eq_encode_decode]
  rw [addRaw, he, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

private theorem jobRaw_eq (c : List Bool) {J P : List Bool} {job rec : ℕ × ℕ × ℕ}
    (hJ : bitDecode J = some job) (hP : bitDecode P = some rec) :
    jobRaw c J P = jobOk job rec := by
  obtain ⟨p, r, d⟩ := job
  obtain ⟨t, s, e⟩ := rec
  obtain ⟨hp, hJ'⟩ := decode_pair_fields hJ
  obtain ⟨hr, hd⟩ := decode_pair_fields hJ'
  obtain ⟨-, hP'⟩ := decode_pair_fields hP
  obtain ⟨hs, he⟩ := decode_pair_fields hP'
  have ep : decodeNat (firstFrame J) = p := Option.some.inj hp
  have er : decodeNat (firstFrame (afterFrame J)) = r := Option.some.inj hr
  have ed : decodeNat (afterFrame (afterFrame J)) = d := Option.some.inj hd
  have es : decodeNat (firstFrame (afterFrame P)) = s := Option.some.inj hs
  have ee : decodeNat (afterFrame (afterFrame P)) = e := Option.some.inj he
  rw [Bool.eq_iff_iff]
  simp only [jobRaw, jobOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, not_lt, addRaw_iff, ep, er, ed, es, ee]

-- Adapted from the private `countCheck_frames` and `canon_iff` of `KAnonymityMemNP.lean`.
/-- The multiplicity check with bound two accepts a sequence of frames exactly when their payloads
are pairwise different. -/
private theorem countCheck_frames_two (ps : List (List Bool)) :
    FrameCount.countCheck false (ps.map delimit).flatten [true, true] = decide ps.Nodup := by
  simp only [FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one]
  constructor
  · intro h a
    by_cases ha : a ∈ ps
    · have := h a ha
      simp only [List.length_cons, List.length_nil, beq_false, Bool.not_eq_true',
        decide_eq_false_iff_not, not_le] at this
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    simp only [List.length_cons, List.length_nil, beq_false, Bool.not_eq_true',
      decide_eq_false_iff_not, not_le]
    omega

private theorem pairRaw_eq {P Q : List Bool} {a b : ℕ × ℕ × ℕ} (hP : bitDecode P = some a)
    (hQ : bitDecode Q = some b) :
    pairRaw P Q = (decide (P = Q) || decide (a.2.2 ≤ b.2.1) || decide (b.2.2 ≤ a.2.1)) := by
  obtain ⟨t, s, e⟩ := a
  obtain ⟨t', s', e'⟩ := b
  obtain ⟨-, hP'⟩ := decode_pair_fields hP
  obtain ⟨hs, he⟩ := decode_pair_fields hP'
  obtain ⟨-, hQ'⟩ := decode_pair_fields hQ
  obtain ⟨hs', he'⟩ := decode_pair_fields hQ'
  have es : decodeNat (firstFrame (afterFrame P)) = s := Option.some.inj hs
  have ee : decodeNat (afterFrame (afterFrame P)) = e := Option.some.inj he
  have es' : decodeNat (firstFrame (afterFrame Q)) = s' := Option.some.inj hs'
  have ee' : decodeNat (afterFrame (afterFrame Q)) = e' := Option.some.inj he'
  have hc : FrameCount.countCheck false (delimit P ++ delimit Q) [true, true] =
      !decide (P = Q) := by
    have h := countCheck_frames_two [P, Q]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at h
    rw [h]
    simp
  rw [Bool.eq_iff_iff]
  simp only [pairRaw, hc, Bool.not_not, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, es, ee, es', ee']

-- Adapted from the private `blocks_of_decode` of `FrameLoop.lean` and the forward direction of the
-- private `bitDecode_list_iff` of `KAnonymityMemNP.lean`.
/-- A bit string that decodes as a list is the concatenation of the frames of raw payloads, one
per element, each decoding as its element. -/
private theorem frames_of_decode {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) :
    ∃ ps : List (List Bool), x = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode (α := α) p = some a) ps as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, blocks_decode_sound hps, List.mapM_eq_some_iff_forall₂.mp hm⟩

/-! ### Soundness and completeness -/

/-- **Soundness.** If a bit string `x` decodes as an instance and a bit string `w` decodes as a
certificate that passes the check on `x` and `w`, the instance is feasible. -/
private theorem sound {x w : List Bool} {i : ReleaseDeadlinesSchedulingInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) (h : checkRaw x w = true) :
    ReleaseDeadlinesSchedulingFeasible i := by
  obtain ⟨ps, rfl, hps⟩ := frames_of_decode hw
  simp only [checkRaw, Bool.and_eq_true] at h
  obtain ⟨⟨hjobs, hnd⟩, hpairs⟩ := h
  rw [all2_decode hx hw fun J P job rec hJ hP => jobRaw_eq [] hJ hP, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at hjobs
  obtain ⟨hlen, hjob⟩ := hjobs
  rw [countCheck_frames_two, decide_eq_true_eq] at hnd
  simp only [allF, undelimitBlocks_flatten_delimit, List.all_eq_true] at hpairs
  have hpl := hps.length_eq
  -- The facts about job `j` and its record.
  have key : ∀ j (hj : j < i.length), (i[j].2.1 ≤ T[j].2.1 ∧ T[j].2.1 + i[j].1 = T[j].2.2) ∧
      T[j].2.2 ≤ i[j].2.2 := by
    intro j hj
    have hz : (i[j], T[j]) ∈ i.zip T := by
      rw [← List.getElem_zip (h := by simp [List.length_zip]; omega)]
      exact List.getElem_mem _
    have := hjob _ hz
    simpa only [jobOk, Bool.and_eq_true, decide_eq_true_eq] using this
  have hstart : ∀ j (hj : j < i.length),
      (T.map fun r => r.2.1).getD j 0 = (T[j]'(by omega)).2.1 := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  refine ⟨T.map fun r => r.2.1, by simp [hlen], fun j hj => ?_, fun a ha b hb hab => ?_⟩
  · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := key j hj
    rw [List.getD_eq_getElem i _ hj, hstart j hj]
    omega
  · have haT : a < ps.length := by omega
    have hbT : b < ps.length := by omega
    have hda : bitDecode ps[a] = some (T[a]'(by omega)) := hps.get haT (by omega)
    have hdb : bitDecode ps[b] = some (T[b]'(by omega)) := hps.get hbT (by omega)
    have hne : ps[a] ≠ ps[b] := fun he => by
      have := (hnd.getElem_inj_iff).mp he
      omega
    have hp := hpairs _ (List.getElem_mem haT) _ (List.getElem_mem hbT)
    rw [pairRaw_eq hda hdb] at hp
    simp only [hne, decide_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨-, ha₂⟩, -⟩ := key a ha
    obtain ⟨⟨-, hb₂⟩, -⟩ := key b hb
    rw [List.getD_eq_getElem i _ ha, List.getD_eq_getElem i _ hb, hstart a ha, hstart b hb]
    omega

/-- The certificate of start times `start`: the record `(j, s_j, s_j + p_j)` for each job `j`,
where `s_j` is the entry of `start` at `j`, or `0` past its end, and `p_j` is the processing time
of job `j`. -/
private def certificateOf (i : ReleaseDeadlinesSchedulingInstance) (start : List ℕ) :
    Certificate :=
  (List.range i.length).map fun j => (j, start.getD j 0, start.getD j 0 + (i.getD j (0, 0, 0)).1)

private theorem length_certificateOf (i : ReleaseDeadlinesSchedulingInstance) (start : List ℕ) :
    (certificateOf i start).length = i.length := by
  simp [certificateOf]

private theorem getElem_certificateOf (i : ReleaseDeadlinesSchedulingInstance) (start : List ℕ)
    (j : ℕ) (hj : j < (certificateOf i start).length) :
    (certificateOf i start)[j] =
      (j, start.getD j 0, start.getD j 0 + (i.getD j (0, 0, 0)).1) := by
  simp [certificateOf]

/-- **Completeness.** If a bit string `x` decodes as an instance and the start times `start` meet
the release times and the deadlines of its jobs, no two jobs overlapping, then the encoding of the
certificate of `start` passes the check on `x`. -/
private theorem complete {x : List Bool} {i : ReleaseDeadlinesSchedulingInstance}
    (hx : bitDecode x = some i) {start : List ℕ}
    (hb : ∀ j < i.length, (i.getD j (0, 0, 0)).2.1 ≤ start.getD j 0 ∧
      start.getD j 0 + (i.getD j (0, 0, 0)).1 ≤ (i.getD j (0, 0, 0)).2.2)
    (hd : ∀ a < i.length, ∀ b < i.length, a < b →
      start.getD a 0 + (i.getD a (0, 0, 0)).1 ≤ start.getD b 0 ∨
        start.getD b 0 + (i.getD b (0, 0, 0)).1 ≤ start.getD a 0) :
    checkRaw x (bitEncode (certificateOf i start)) = true := by
  have hTlen := length_certificateOf i start
  have hw : bitEncode (certificateOf i start) =
      (((certificateOf i start).map bitEncode).map delimit).flatten := rfl
  simp only [checkRaw, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [all2_decode hx (bitDecode_bitEncode _) fun J P job rec hJ hP => jobRaw_eq [] hJ hP]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hTlen.symm, fun q hq => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    have hji : j < i.length := by simp [List.length_zip] at hj; omega
    rw [List.getElem_zip, getElem_certificateOf]
    obtain ⟨h₁, h₂⟩ := hb j hji
    rw [List.getD_eq_getElem i _ hji] at h₁ h₂
    simp only [jobOk, List.getD_eq_getElem i _ hji, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h₁, trivial⟩, h₂⟩
  · rw [hw, countCheck_frames_two, decide_eq_true_eq]
    refine List.Nodup.map (Computability.Encoding.encode_injective _) ?_
    refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    exact congrArg Prod.fst h
  · rw [hw]
    simp only [allF, undelimitBlocks_flatten_delimit, List.all_eq_true]
    intro P hP Q hQ
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hP
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hQ
    rw [pairRaw_eq (bitDecode_bitEncode r) (bitDecode_bitEncode r')]
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨b, hb', rfl⟩ := List.mem_iff_getElem.mp hr'
    rw [getElem_certificateOf, getElem_certificateOf]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rw [hTlen] at ha hb'
    rcases lt_trichotomy a b with hab | rfl | hab
    · rcases hd a ha b hb' hab with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · exact Or.inl (Or.inl rfl)
    · rcases hd b hb' a ha hab with h | h
      · exact Or.inr h
      · exact Or.inl (Or.inr h)

/-! ### The verifier on decoded inputs -/

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := ReleaseDeadlinesSchedulingInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

/-! ### The verifier is polynomial-time -/

private theorem polyAddRaw {A B C : List Bool → List Bool} (hA : IsPolyTime A)
    (hB : IsPolyTime B) (hC : IsPolyTime C) : IsPolyTime fun s => addRaw (A s) (B s) (C s) := by
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hX := polyPack (hC.comp hN) (polyPack (hA.comp hN)
    ((hB.comp hN).comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit))
  exact (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hX
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have two := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true]
  have hJ : IsPolyTime fun s => jobRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have hJs := hA.comp hF
    have hPs := hA.comp hA
    exact combine Bool.and (combine Bool.and
      (polyNotB (polyNatLt ((hPs.comp hA).comp hF) ((hJs.comp hA).comp hF)))
      (polyAddRaw ((hPs.comp hA).comp hF) (hJs.comp hF) ((hPs.comp hA).comp hA)))
      (polyNotB (polyNatLt ((hJs.comp hA).comp hA) ((hPs.comp hA).comp hA)))
  have hP : IsPolyTime fun s => pairRaw (firstFrame s) (afterFrame s) := by
    have hc := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
      (polyPack hF (hA.comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit)) two).comp
      (FrameCount.isPolyTime_countCheck false)
    exact combine Bool.or (combine Bool.or (polyNotB hc)
      (polyNotB (polyNatLt ((hA.comp hA).comp hF) ((hF.comp hA).comp hA))))
      (polyNotB (polyNatLt ((hF.comp hA).comp hF) ((hA.comp hA).comp hA)))
  have hjobs := polyAll2 hJ (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hX hW
  have hnd := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hW two).comp
    (FrameCount.isPolyTime_countCheck false)
  have hpairs := polyAllF (P := fun c P => allF pairRaw P c) (polyAllF hP hA hF) hW hW
  exact combine Bool.and (combine Bool.and hjobs hnd) hpairs

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hdec : PolyDecodable ReleaseDeadlinesSchedulingInstance :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hdec _ hX) (hdec _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

-- Adapted from the private `length_encode_pairs_le` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- A list of records whose entries have at most `B` binary digits is encoded in at most
`10 B + 5` bits per record. -/
private theorem length_encode_le (T : Certificate) (B : ℕ)
    (h : ∀ r ∈ T, r.1.size ≤ B ∧ r.2.1.size ≤ B ∧ r.2.2.size ≤ B) :
    (bitEncode T).length ≤ T.length * (10 * B + 5) := by
  induction T with
  | nil => exact Nat.zero_le _
  | cons r T ih =>
    have hr := h r (by simp)
    have hT := ih fun q hq => h q (by simp [hq])
    have hl : (bitEncode r).length = 2 * r.1.size + 1 + (2 * r.2.1.size + r.2.2.size + 1) := by
      change (delimit (bitEncode r.1) ++ bitEncode r.2).length = _
      rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
        BinaryNatEncoding.bitEncode_pair_nat_length]
    change (delimit (bitEncode r) ++ bitEncode T).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, hl]
    omega

/-- **The certificate is short.** If a bit string `x` decodes as an instance and the start times
`start` meet the deadlines of its jobs, the encoding of the certificate of `start` has at most
`10 (|x| + 1)²` bits. -/
private theorem length_certificateOf_le {x : List Bool} {i : ReleaseDeadlinesSchedulingInstance}
    (hx : bitDecode x = some i) {start : List ℕ}
    (hb : ∀ j < i.length, start.getD j 0 + (i.getD j (0, 0, 0)).1 ≤ (i.getD j (0, 0, 0)).2.2) :
    (bitEncode (certificateOf i start)).length ≤ 10 * (x.length + 1) ^ 2 := by
  have hn : i.length ≤ x.length := decoded_list_length_le hx
  -- The deadlines have at most `|x|` binary digits in total.
  have hsum : (i.map fun job => job.2.2.size).sum ≤ x.length := by
    refine sum_le_of_decode _ (fun q job hq => ?_) hx
    obtain ⟨p, q₁, rfl, -, hq₁⟩ := decoded_pair_parts hq
    obtain ⟨r, d, rfl, -, hd⟩ := decoded_pair_parts hq₁
    have ed : decodeNat d = job.2.2 := Option.some.inj hd
    have hl := Cslib.Complexity.FramedCNF.length_normalizeNat_le d
    rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat, ed] at hl
    simp only [List.length_append, length_delimit]
    omega
  have hsize : ∀ r ∈ certificateOf i start,
      r.1.size ≤ x.length ∧ r.2.1.size ≤ x.length ∧ r.2.2.size ≤ x.length := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
    rw [length_certificateOf] at hj
    rw [getElem_certificateOf]
    dsimp only
    have hdj : (i.getD j (0, 0, 0)).2.2.size ≤ x.length := by
      rw [List.getD_eq_getElem _ _ hj]
      exact (List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hj))).trans hsum
    have h₂ := hb j hj
    refine ⟨?_, ?_, ?_⟩
    · exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
    · exact (Nat.size_le_size (by omega)).trans hdj
    · exact (Nat.size_le_size h₂).trans hdj
  have hl := length_encode_le _ _ hsize
  rw [length_certificateOf] at hl
  calc (bitEncode (certificateOf i start)).length ≤ i.length * (10 * x.length + 5) := hl
    _ ≤ x.length * (10 * x.length + 5) := Nat.mul_le_mul_right _ hn
    _ ≤ 10 * (x.length + 1) ^ 2 := by nlinarith

/-! ### Membership in NP -/

/-- **SINGLE-MACHINE SCHEDULING WITH RELEASE TIMES AND DEADLINES belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem releaseDeadlinesScheduling_mem_NP :
    releaseDeadlinesSchedulingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ReleaseDeadlinesSchedulingInstance) x with
  | none =>
    simp [releaseDeadlinesSchedulingDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [releaseDeadlinesSchedulingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨start, -, hb, hd⟩
      refine ⟨bitEncode (certificateOf i start), ?_, ?_⟩
      · simpa using length_certificateOf_le hx fun j hj => (hb j hj).2
      · simp [verify, hx, complete hx hb hd]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true, Option.isSome_iff_exists] at hv
      obtain ⟨⟨-, T, hT⟩, hc⟩ := hv
      exact sound hx hT hc

end MetaMathlibExt.Complexity.NPComplete.ReleaseDeadlinesScheduling
