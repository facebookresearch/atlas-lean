/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.JobSequencingWithProcessingTimesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# JOB SEQUENCING WITH DEADLINES, PROCESSING TIMES, AND PROFITS belongs to NP

This module proves `jobSequencingWithProcessingTimes_mem_NP`. An instance `(J, K)` has the jobs
`J = ((p₀, d₀, w₀), …, (p_{n-1}, d_{n-1}, w_{n-1}))` and the profit bound `K`. A certificate is a
list of entries `(j, S, R)`, one for each scheduled job, in the order in which the jobs run: the
index `j` of the job, and the sums `S` of the processing times and `R` of the profits of the jobs
scheduled up to and including it.

The verifier accepts a pair `(x, w)` of bit strings when `x` decodes to an instance and the raw
check `checkRaw x w` passes. The raw check reads `w` as a list of self-delimiting frames, the
entries, whose fields it reads as binary numbers, and checks that

* every entry is nonempty, and the field holding its index is written without a final `false`
  bit, so that it is the canonical binary expansion of the index;
* the index fields of the entries are pairwise distinct bit strings, which the frame-multiplicity
  check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` decides; as these fields are
  canonical, the indices themselves are pairwise distinct;
* the entries form a chain of running sums, read by pairing the list of entries, preceded by an
  empty entry whose fields are read as `0`, with the list of entries followed by an empty frame:
  each entry `(j, S, R)` paired with the entry `(j', S', R')` before it has `j < n`,
  `S = S' + p_j`, `R = R' + w_j` and `S ≤ d_j`, and the entry paired with the final empty frame,
  which is the last entry or, for a certificate without entries, the empty entry, has `K ≤ R`.

Each step `a + b = c` of the running sums is checked in polynomial time with the SUBSET-SUM
verifier `Cslib.Complexity.Karp.SSVerify.ssCheck` on the numbers `a` and `b`, the target `c` and
the mask that selects both numbers (`polyNatAdd`). By `checkRaw_sound`, an instance with a passing
certificate is feasible, with the indices of the entries as the order of the jobs. By
`checkRaw_complete`, a feasible order passes as the list of its entries, which has at most
`16 (|x| + 1)²` bits on an encoding `x` (`length_entries_le`).

Some arguments are copied or adapted from other modules, and each names its source where it is
used: the polynomial-time arguments for the verifier (`polyVerifyOf`) and for binary addition
(`polyNatAdd`), the size bound for binary decoding and the bounds on the fields of the jobs in
`size_job_le`, and the bound on sums over an order in `length_entries_le`.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.JobSequencingWithProcessingTimes

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan polyAppend polyDelimit polyPair)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Helpers adapted from other modules -/

/-- `a + b = c` on raw binary numbers is polynomial-time to decide: the SUBSET-SUM verifier decides
it on the numbers `a` and `b`, the target `c` and the mask that selects both numbers. Adapted from
the private theorem `polyNatAdd` of
`CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP`. -/
private theorem polyNatAdd {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have h := (polyPair (polyPack (hc.comp hn) (polyPack (ha.comp hn) ((hb.comp hn).comp
    polyDelimit))) (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  convert h using 1
  funext s
  have he : delimit (Cslib.Complexity.FramedCNF.normalizeNat (c s)) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (a s)) ++
        delimit (Cslib.Complexity.FramedCNF.normalizeNat (b s))) =
      Cslib.Complexity.Karp.encodeSS [decodeNat (a s), decodeNat (b s)] (decodeNat (c s)) := by
    simp [Cslib.Complexity.Karp.encodeSS, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  simp only [Function.comp_apply, he]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

/-- The verifier that accepts a pair `(x, w)` of bit strings when `x` decodes to an instance and
`R x w` holds is polynomial-time, provided that `s ↦ R (X s) (W s)` is polynomial-time for all
polynomial-time maps `X` and `W`. Adapted from the private theorem `polyVerify` of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`. -/
private theorem polyVerifyOf {R : List Bool → List Bool → Bool}
    (hR : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => R (X s) (W s)) :
    IsPolyTime fun q : List Bool × List Bool =>
      (bitDecode (α := JobSequencingWithProcessingTimesInstance) q.1).isSome && R q.1 q.2 := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable JobSequencingWithProcessingTimesInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))) polyDecodable_nat
  refine polyFromRaw (combine Bool.and (hinst _ hX) (hR hX hW)) fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]

/-! ### The check on raw bit strings -/

-- The fields of a raw triple `t = delimit a ++ delimit b ++ c` are `a = firstFrame t`,
-- `b = firstFrame (afterFrame t)` and `c = afterFrame (afterFrame t)`; the check reads them on any
-- bit string, as binary numbers with `decodeNat`. A raw instance `delimit J ++ K` lists in `J` its
-- jobs `(p, d, w)`, and a raw certificate lists its entries `(j, S, R)`, as raw triples.

/-- One step of the schedule, for a job `(p, d, w)` given as the raw triple `job`: the sums of the
entry `f` are those of the entry `e` plus `p` and plus `w`, and the processing-time sum of `f` is at
most `d`. -/
private def stepOk (job e f : List Bool) : Bool :=
  decide (decodeNat (firstFrame (afterFrame e)) + decodeNat (firstFrame job) =
      decodeNat (firstFrame (afterFrame f))) &&
    decide (decodeNat (afterFrame (afterFrame e)) + decodeNat (afterFrame (afterFrame job)) =
      decodeNat (afterFrame (afterFrame f))) &&
    !decide (decodeNat (firstFrame (afterFrame job)) < decodeNat (firstFrame (afterFrame f)))

/-- The entry `f` follows the entry `e`, read on `delimit x ++ delimit e ++ f` for a raw instance
`x = delimit J ++ K`. When `f` is empty, the profit bound `K` is at most the profit sum of `e`.
Otherwise `J` is a list of frames with more frames than the index of `f`, and `stepOk` holds for
the frame of `J` at that index. -/
private def linkOk (x e f : List Bool) : Bool :=
  if f.isEmpty then !decide (decodeNat (afterFrame (afterFrame e)) < decodeNat (afterFrame x))
  else frameLt (firstFrame f) (firstFrame x) && stepOk (frameAt (firstFrame f) (firstFrame x)) e f

/-- An entry is nonempty, and its index field does not end with `false`. -/
private def entryOk (e : List Bool) : Bool :=
  !e.isEmpty && !Cslib.Complexity.Karp.SSVerify.lastF false (firstFrame e)

/-- The index fields of the entries of a raw certificate, as a raw list: the scan of `firstFrame`
run on every frame. -/
private def indexFields : List Bool → List Bool :=
  Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap (fun q b => match q with
    | none => (none, [])
    | some false => (if b then some true else none, [])
    | some true => (some false, [b])) (fun _ => []) (some false)

/-- The check of a raw certificate `w` against a raw instance `x`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF (fun _ e => entryOk e) [] w &&
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (indexFields w) [true, true] &&
    all2 linkOk x (delimit [] ++ w) (w ++ delimit [])

/-- **The verifier.** The instance decodes, and the raw check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := JobSequencingWithProcessingTimesInstance) q.1).isSome && checkRaw q.1 q.2

/-! ### Reading the raw check -/

/-- The job indices of a list of raw entries. -/
private def indices (bs : List (List Bool)) : List ℕ := bs.map fun b => decodeNat (firstFrame b)

private theorem indexFields_frames (bs : List (List Bool)) :
    indexFields (bs.map delimit).flatten = ((bs.map firstFrame).map delimit).flatten := by
  rw [indexFields, Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap_frames, List.map_map]
  rfl

/-- The frame-multiplicity check with bound `2` holds exactly when the frames are pairwise
distinct. -/
private theorem countCheck_two (L : List (List Bool)) :
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (L.map delimit).flatten
      [true, true] = decide L.Nodup := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.nodup_iff_count_le_one]
  simp only [Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck,
    undelimitBlocks_flatten_delimit, List.length_cons, List.length_nil, List.all_eq_true,
    beq_iff_eq, decide_eq_false_iff_not, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ L
    · have := h a ha
      omega
    · rw [List.count_eq_zero.mpr ha]
      omega
  · intro h a _
    have := h a
    omega

/-- Pairwise distinct canonical index fields give pairwise distinct indices. -/
private theorem nodup_indices {bs : List (List Bool)} (hn : (bs.map firstFrame).Nodup)
    (hc : ∀ b ∈ bs, Cslib.Complexity.Karp.SSVerify.lastF false (firstFrame b) = false) :
    (indices bs).Nodup := by
  have he : indices bs = (bs.map firstFrame).map decodeNat := by simp [indices]
  rw [he]
  refine hn.map_on fun p hp q hq hpq => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
  obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hq
  rw [← (Cslib.Complexity.Karp.SSVerify.encodeNat_decodeNat_iff _).mpr (hc b hb),
    ← (Cslib.Complexity.Karp.SSVerify.encodeNat_decodeNat_iff _).mpr (hc c hc'), hpq]

/-- The fields of the job of index `j` of a decoded list of jobs, read on the raw list. -/
private theorem job_fields {J : List Bool} {jobs : List (ℕ × ℕ × ℕ)}
    (hJ : bitDecode J = some jobs) {j : List Bool} (hj : decodeNat j < jobs.length) :
    decodeNat (firstFrame (frameAt j J)) = (jobs.getD (decodeNat j) (0, 0, 0)).1 ∧
      decodeNat (firstFrame (afterFrame (frameAt j J))) =
        (jobs.getD (decodeNat j) (0, 0, 0)).2.1 ∧
      decodeNat (afterFrame (afterFrame (frameAt j J))) =
        (jobs.getD (decodeNat j) (0, 0, 0)).2.2 := by
  have h := frameAt_decode hJ hj
  rw [List.getD_eq_getElem _ _ hj]
  generalize jobs[decodeNat j] = job at h ⊢
  obtain ⟨p, d, w⟩ := job
  obtain ⟨hp, hdw⟩ := decode_pair_fields h
  obtain ⟨hd, hw⟩ := decode_pair_fields hdw
  exact ⟨Option.some.inj hp, Option.some.inj hd, Option.some.inj hw⟩

/-- **The chain of running sums is sound.** For an instance `x` that decodes to `(J, K)`, if a list
of nonempty raw entries, after a raw entry `e`, passes the chain, then its indices are below the
number of jobs, `K` is at most the profit sum of `e` plus the profits of the indexed jobs, and, at
each position `t`, the processing-time sum of `e` plus the processing times of the first `t + 1`
indexed jobs is at most the deadline of the job at position `t`. -/
private theorem chain_sound {x : List Bool} {jobs : List (ℕ × ℕ × ℕ)} {K : ℕ}
    (hx : bitDecode x = some (jobs, K)) :
    ∀ (bs : List (List Bool)) (e : List Bool), (∀ b ∈ bs, b ≠ []) →
      ((e :: bs).zip (bs ++ [[]])).all (fun p => linkOk x p.1 p.2) = true →
      (∀ j ∈ indices bs, j < jobs.length) ∧
        K ≤ decodeNat (afterFrame (afterFrame e)) +
          ((indices bs).map fun j => (jobs.getD j (0, 0, 0)).2.2).sum ∧
        ∀ t < (indices bs).length, decodeNat (firstFrame (afterFrame e)) +
            (((indices bs).take (t + 1)).map fun j => (jobs.getD j (0, 0, 0)).1).sum ≤
          (jobs.getD ((indices bs).getD t 0) (0, 0, 0)).2.1 := by
  obtain ⟨hJ, hK⟩ := decode_pair_fields hx
  have eK : decodeNat (afterFrame x) = K := Option.some.inj hK
  intro bs
  induction bs with
  | nil =>
    intro e _ h
    simp only [List.zip_cons_cons, List.nil_append, List.zip_nil_right, List.all_cons,
      List.all_nil, Bool.and_true, linkOk, List.isEmpty_nil, ite_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, eK] at h
    simp [indices, h]
  | cons f bs ih =>
    intro e hne h
    have hf : f ≠ [] := hne f List.mem_cons_self
    have hbs : ∀ b ∈ bs, b ≠ [] := fun b hb => hne b (List.mem_cons_of_mem _ hb)
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hlink, hrest⟩ := h
    obtain ⟨ih₁, ih₂, ih₃⟩ := ih f hbs hrest
    have hfe : f.isEmpty = false := List.isEmpty_eq_false_iff.mpr hf
    simp only [linkOk, stepOk, hfe, Bool.false_eq_true, ite_false, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at hlink
    obtain ⟨hlt, ⟨hS, hR⟩, hd⟩ := hlink
    rw [frameLt_decode hJ, decide_eq_true_eq] at hlt
    obtain ⟨hp, hdd, hw⟩ := job_fields hJ hlt
    rw [hp] at hS
    rw [hw] at hR
    rw [hdd] at hd
    simp only [indices, List.map_cons, List.mem_cons, forall_eq_or_imp, List.sum_cons,
      List.length_cons] at ih₁ ih₂ ih₃ ⊢
    refine ⟨⟨hlt, ih₁⟩, by omega, fun t ht => ?_⟩
    cases t with
    | zero => simpa [List.take_succ_cons, ← hS] using hd
    | succ t =>
      have := ih₃ t (by omega)
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ]
      omega

/-- **Soundness.** If `x` decodes to an instance `i` and the raw check accepts `w` against `x`,
then `i` is feasible. -/
private theorem checkRaw_sound {x w : List Bool} {i : JobSequencingWithProcessingTimesInstance}
    (hx : bitDecode x = some i) (h : checkRaw x w = true) :
    JobSequencingWithProcessingTimesFeasible i := by
  obtain ⟨jobs, K⟩ := i
  simp only [checkRaw, Bool.and_eq_true] at h
  obtain ⟨⟨hent, hcount⟩, hchain⟩ := h
  obtain ⟨bs, hbs⟩ : ∃ bs, undelimitBlocks w = some bs := by
    cases hb : undelimitBlocks w with
    | none => simp [allF, hb] at hent
    | some bs => exact ⟨bs, rfl⟩
  have hw : w = (bs.map delimit).flatten :=
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs
  subst hw
  simp only [allF, hbs, List.all_eq_true, entryOk, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hent
  rw [indexFields_frames, countCheck_two, decide_eq_true_iff] at hcount
  have hchain' : ((([] : List Bool) :: bs).zip (bs ++ [[]])).all
      (fun p => linkOk x p.1 p.2) = true := by
    have he₁ : delimit [] ++ (bs.map delimit).flatten =
        ((([] : List Bool) :: bs).map delimit).flatten := by
      simp
    have he₂ : (bs.map delimit).flatten ++ delimit [] = ((bs ++ [[]]).map delimit).flatten := by
      simp
    rw [he₁, he₂, all2_frames, Bool.and_eq_true] at hchain
    exact hchain.2
  obtain ⟨h₁, h₂, h₃⟩ := chain_sound hx bs [] (fun b hb => (hent b hb).1) hchain'
  have h0 : decodeNat ([] : List Bool) = 0 := rfl
  simp only [afterFrame_nil, firstFrame_nil, h0, Nat.zero_add] at h₂ h₃
  exact ⟨indices bs, nodup_indices hcount fun b hb => (hent b hb).2, h₁, h₂, h₃⟩

/-! ### Completeness -/

/-- The entries of a list `js` of job indices, with running sums starting at `S` and `R`. -/
private def entries (jobs : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → List ℕ → List (ℕ × ℕ × ℕ)
  | _, _, [] => []
  | S, R, j :: js => (j, S + (jobs.getD j (0, 0, 0)).1, R + (jobs.getD j (0, 0, 0)).2.2) ::
      entries jobs (S + (jobs.getD j (0, 0, 0)).1) (R + (jobs.getD j (0, 0, 0)).2.2) js

private theorem map_fst_entries (jobs : List (ℕ × ℕ × ℕ)) :
    ∀ (S R : ℕ) (js : List ℕ), (entries jobs S R js).map Prod.fst = js
  | _, _, [] => rfl
  | S, R, j :: js => by simp [entries, map_fst_entries jobs _ _ js]

/-- The fields of a raw entry `bitEncode (j, S, R)`. -/
private theorem fields_bitEncode (c : ℕ × ℕ × ℕ) :
    firstFrame (bitEncode c) = encodeNat c.1 ∧
      decodeNat (firstFrame (bitEncode c)) = c.1 ∧
      decodeNat (firstFrame (afterFrame (bitEncode c))) = c.2.1 ∧
      decodeNat (afterFrame (afterFrame (bitEncode c))) = c.2.2 := by
  obtain ⟨j, S, R⟩ := c
  have he : bitEncode (j, S, R) = delimit (encodeNat j) ++ (delimit (encodeNat S) ++ encodeNat R) :=
    rfl
  simp [he, firstFrame_delimit, afterFrame_delimit, decode_encodeNat]

/-- **The chain of running sums is complete.** The entries of a list `js` of job indices, after a
raw entry `e` whose sums read as `S` and `R`, pass the chain when the indices are below the number
of jobs, `K` is at most `R` plus the profits of the indexed jobs, and, at each position `t`, `S`
plus the processing times of the first `t + 1` indexed jobs is at most the deadline of the job at
position `t`. -/
private theorem chain_complete {x : List Bool} {jobs : List (ℕ × ℕ × ℕ)} {K : ℕ}
    (hx : bitDecode x = some (jobs, K)) :
    ∀ (js : List ℕ) (e : List Bool) (S R : ℕ),
      decodeNat (firstFrame (afterFrame e)) = S → decodeNat (afterFrame (afterFrame e)) = R →
      (∀ j ∈ js, j < jobs.length) →
      K ≤ R + (js.map fun j => (jobs.getD j (0, 0, 0)).2.2).sum →
      (∀ t < js.length, S + ((js.take (t + 1)).map fun j => (jobs.getD j (0, 0, 0)).1).sum ≤
        (jobs.getD (js.getD t 0) (0, 0, 0)).2.1) →
      ((e :: (entries jobs S R js).map bitEncode).zip
        ((entries jobs S R js).map bitEncode ++ [[]])).all (fun p => linkOk x p.1 p.2) = true := by
  obtain ⟨hJ, hK⟩ := decode_pair_fields hx
  have eK : decodeNat (afterFrame x) = K := Option.some.inj hK
  intro js
  induction js with
  | nil =>
    intro e S R hS hR _ hKR _
    simp only [entries, List.map_nil, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
      List.all_cons, List.all_nil, Bool.and_true, linkOk, List.isEmpty_nil, ite_true,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hR, eK]
    simpa using hKR
  | cons j js ih =>
    intro e S R hS hR hlt hKR hdl
    have hj : j < jobs.length := hlt j List.mem_cons_self
    obtain ⟨hf₀, hf₁, hf₂, hf₃⟩ := fields_bitEncode (j, S + (jobs.getD j (0, 0, 0)).1,
      R + (jobs.getD j (0, 0, 0)).2.2)
    simp only [entries, List.map_cons, List.cons_append, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true]
    refine ⟨?_, ih _ _ _ hf₂ hf₃ (fun k hk => hlt k (List.mem_cons_of_mem _ hk)) ?_ ?_⟩
    · have hne : (bitEncode (j, S + (jobs.getD j (0, 0, 0)).1,
          R + (jobs.getD j (0, 0, 0)).2.2)).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff]
        intro h
        exact Cslib.Complexity.Karp.SSVerify.delimit_ne_nil _ (List.append_eq_nil_iff.mp h).1
      have hj' : decodeNat (firstFrame (bitEncode (j, S + (jobs.getD j (0, 0, 0)).1,
          R + (jobs.getD j (0, 0, 0)).2.2))) < jobs.length := by
        rw [hf₁]
        exact hj
      obtain ⟨hp, hd, hw⟩ := job_fields hJ hj'
      have h0 := hdl 0 (by simp)
      simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero, List.getD_cons_zero] at h0
      simp only [linkOk, stepOk, hne, Bool.false_eq_true, ite_false, frameLt_decode hJ, hp, hd, hw,
        hf₁,
        hf₂, hf₃, hS, hR, hj, decide_true, Bool.true_and, Bool.and_true, Bool.not_eq_true',
        decide_eq_false_iff_not, not_lt]
      exact h0
    · simp only [List.map_cons, List.sum_cons] at hKR
      omega
    · intro t ht
      have := hdl (t + 1) (by simp; omega)
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ] at this
      omega

/-- **Completeness.** If `x` decodes to `(J, K)` and `order` witnesses that `(J, K)` is feasible,
then the raw check accepts the encoding of the entries of `order` against `x`. -/
private theorem checkRaw_complete {x : List Bool} {jobs : List (ℕ × ℕ × ℕ)} {K : ℕ}
    (hx : bitDecode x = some (jobs, K)) {order : List ℕ} (hnd : order.Nodup)
    (hlt : ∀ j ∈ order, j < jobs.length)
    (hK : K ≤ (order.map fun j => (jobs.getD j (0, 0, 0)).2.2).sum)
    (hdl : ∀ t < order.length,
      ((order.take (t + 1)).map fun j => (jobs.getD j (0, 0, 0)).1).sum ≤
        (jobs.getD (order.getD t 0) (0, 0, 0)).2.1) :
    checkRaw x (bitEncode (entries jobs 0 0 order)) = true := by
  have hw : bitEncode (entries jobs 0 0 order) =
      (((entries jobs 0 0 order).map bitEncode).map delimit).flatten := rfl
  have hfirst : ((entries jobs 0 0 order).map bitEncode).map firstFrame = order.map encodeNat := by
    conv_rhs => rw [← map_fst_entries jobs 0 0 order]
    simp only [List.map_map]
    exact List.map_congr_left fun c _ => (fields_bitEncode c).1
  have hent : allF (fun _ e => entryOk e) [] (bitEncode (entries jobs 0 0 order)) = true := by
    rw [hw, allF, undelimitBlocks_flatten_delimit, List.all_eq_true]
    intro b hb
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hb
    obtain ⟨j, S, R⟩ := c
    have he : bitEncode (j, S, R) = delimit (encodeNat j) ++ (delimit (encodeNat S) ++
      encodeNat R) := rfl
    simp [entryOk, he, firstFrame_delimit, Cslib.Complexity.Karp.SSVerify.lastF_encodeNat,
      Cslib.Complexity.Karp.SSVerify.delimit_ne_nil]
  have hcount : Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false
      (indexFields (bitEncode (entries jobs 0 0 order))) [true, true] = true := by
    rw [hw, indexFields_frames, countCheck_two, hfirst, decide_eq_true_iff]
    exact hnd.map fun a b hab => by
      rw [← decode_encodeNat a, hab, decode_encodeNat]
  have hchain : all2 linkOk x (delimit [] ++ bitEncode (entries jobs 0 0 order))
      (bitEncode (entries jobs 0 0 order) ++ delimit []) = true := by
    have he₁ : delimit [] ++ bitEncode (entries jobs 0 0 order) =
        ((([] : List Bool) :: (entries jobs 0 0 order).map bitEncode).map delimit).flatten := by
      rw [hw]
      simp
    have he₂ : bitEncode (entries jobs 0 0 order) ++ delimit [] =
        (((entries jobs 0 0 order).map bitEncode ++ [[]]).map delimit).flatten := by
      rw [hw]
      simp
    rw [he₁, he₂, all2_frames, Bool.and_eq_true]
    refine ⟨by simp, chain_complete hx order [] 0 0 rfl rfl hlt (by simpa using hK)
      (by simpa using hdl)⟩
  simp [checkRaw, hent, hcount, hchain]

/-! ### The certificate is short -/

/-- The length of the encoding of a list of triples of natural numbers. -/
private theorem length_bitEncode_triples (C : List (ℕ × ℕ × ℕ)) :
    (bitEncode C).length =
      (C.map fun c => 4 * c.1.size + 4 * c.2.1.size + 2 * c.2.2.size + 5).sum := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    obtain ⟨j, S, R⟩ := c
    have he : bitEncode ((j, S, R) :: C) =
        delimit (delimit (encodeNat j) ++ (delimit (encodeNat S) ++ encodeNat R)) ++
          bitEncode C := rfl
    rw [he, List.length_append, ih]
    simp only [length_delimit, List.length_append, BinaryNatEncoding.length_encodeNat,
      List.map_cons, List.sum_cons]
    omega

/-- Each processing time and each profit of a decoded instance `x` has at most `|x|` bits. -/
private theorem size_job_le {x : List Bool} {jobs : List (ℕ × ℕ × ℕ)} {K : ℕ}
    (hx : bitDecode x = some (jobs, K)) (j : ℕ) :
    (jobs.getD j (0, 0, 0)).1.size ≤ x.length ∧ (jobs.getD j (0, 0, 0)).2.2.size ≤ x.length := by
  obtain ⟨J, r, rfl, hJ, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  -- Copy of the private theorem `size_decodeNat_le` of
  -- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
  have hsize : ∀ q : List Bool, (decodeNat q).size ≤ q.length + 1 := fun q => by
    rw [← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le q
  -- The bound `hpart`, its sum over the jobs and the closing case split are adapted from the
  -- private theorem `size_weight_le` of
  -- `CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP`.
  have hpart : ∀ (q : List Bool) (a : ℕ × ℕ × ℕ), bitDecode q = some a →
      a.1.size + a.2.2.size ≤ q.length := by
    rintro q ⟨a₁, a₂, a₃⟩ hq
    obtain ⟨p, t, rfl, hp, ht⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hq
    obtain ⟨d, u, rfl, -, hu⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts ht
    have h₁ := hsize p
    have h₂ := hsize u
    rw [Option.some.inj hp] at h₁
    rw [Option.some.inj hu] at h₂
    simp only [List.length_append, length_delimit]
    omega
  have hsum := sum_le_of_decode (fun a : ℕ × ℕ × ℕ => a.1.size + a.2.2.size) hpart hJ
  have hlen : J.length ≤ (delimit J ++ r).length := by
    simp only [List.length_append, length_delimit]
    omega
  by_cases hj : j < jobs.length
  · have hm : jobs[j] ∈ jobs := List.getElem_mem hj
    have := List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun a : ℕ × ℕ × ℕ => a.1.size + a.2.2.size) hm)
    rw [List.getD_eq_getElem _ _ hj]
    constructor <;> omega
  · rw [List.getD_eq_default _ _ (not_lt.mp hj)]
    simp

/-- Each entry `c` of the entries of `js` with running sums starting at `S` and `R` has its index
`c.1` in `js`, a processing-time sum `c.2.1` at most `S` plus the processing times of the jobs
indexed by `js`, and a profit sum `c.2.2` at most `R` plus their profits. -/
private theorem mem_entries (jobs : List (ℕ × ℕ × ℕ)) :
    ∀ (S R : ℕ) (js : List ℕ) (c : ℕ × ℕ × ℕ), c ∈ entries jobs S R js →
      c.1 ∈ js ∧ c.2.1 ≤ S + (js.map fun j => (jobs.getD j (0, 0, 0)).1).sum ∧
        c.2.2 ≤ R + (js.map fun j => (jobs.getD j (0, 0, 0)).2.2).sum
  | _, _, [], c, h => by simp [entries] at h
  | S, R, j :: js, c, h => by
    simp only [entries, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · obtain ⟨h₁, h₂, h₃⟩ := mem_entries jobs _ _ js c h
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      exact ⟨Or.inr h₁, by omega, by omega⟩

/-- **The certificate is short.** The entries of an order of pairwise distinct indices below the
number of jobs of a decoded instance `x` have an encoding of at most `16 (|x| + 1)²` bits. -/
private theorem length_entries_le {x : List Bool} {jobs : List (ℕ × ℕ × ℕ)} {K : ℕ}
    (hx : bitDecode x = some (jobs, K)) {order : List ℕ} (hnd : order.Nodup)
    (hlt : ∀ j ∈ order, j < jobs.length) :
    (bitEncode (entries jobs 0 0 order)).length ≤ 16 * (x.length + 1) ^ 2 := by
  set L := x.length
  have hn : jobs.length ≤ L := Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hx
  have hlen : order.length ≤ L := by
    have h := List.toFinset_card_of_nodup hnd
    have hsub : order.toFinset ⊆ Finset.range jobs.length := fun j hj =>
      Finset.mem_range.mpr (hlt j (List.mem_toFinset.mp hj))
    have := Finset.card_le_card hsub
    rw [Finset.card_range, h] at this
    omega
  have hpow : L * 2 ^ L < 2 ^ (2 * L + 1) := by
    have h := Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := L)) (Nat.two_pow_pos L)
    rw [← pow_add] at h
    calc L * 2 ^ L < 2 ^ (L + L) := h
      _ ≤ 2 ^ (2 * L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- Adapted from the bound `hsum` in the private theorem `length_certificate_le` of
  -- `CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP`.
  have hsum : ∀ f : ℕ → ℕ, (∀ j, (f j).size ≤ L) → (order.map f).sum < 2 ^ (2 * L + 1) := by
    intro f hf
    have h := List.sum_le_length_nsmul (order.map f) (2 ^ L) fun a ha => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
      exact (Nat.size_le.mp (hf j)).le
    simp only [List.length_map, smul_eq_mul] at h
    exact lt_of_le_of_lt (h.trans (Nat.mul_le_mul_right _ hlen)) hpow
  have hentry : ∀ c ∈ entries jobs 0 0 order,
      4 * c.1.size + 4 * c.2.1.size + 2 * c.2.2.size + 5 ≤ 16 * L + 13 := by
    intro c hc
    obtain ⟨h₁, h₂, h₃⟩ := mem_entries jobs 0 0 order c hc
    have hj : c.1.size ≤ L := Nat.size_le.mpr
      (lt_of_lt_of_le (hlt _ h₁) (hn.trans (Nat.lt_two_pow_self).le))
    have hS : c.2.1.size ≤ 2 * L + 1 := Nat.size_le.mpr (lt_of_le_of_lt (by simpa using h₂)
      (hsum _ fun j => (size_job_le hx j).1))
    have hR : c.2.2.size ≤ 2 * L + 1 := Nat.size_le.mpr (lt_of_le_of_lt (by simpa using h₃)
      (hsum _ fun j => (size_job_le hx j).2))
    omega
  rw [length_bitEncode_triples]
  have h := List.sum_le_length_nsmul _ (16 * L + 13) fun a ha => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    exact hentry c hc
  have hl : (entries jobs 0 0 order).length = order.length := by
    simpa using congrArg List.length (map_fst_entries jobs 0 0 order)
  simp only [List.length_map, smul_eq_mul, hl] at h
  nlinarith

/-! ### Membership in NP -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hLast : IsPolyTime fun s => Cslib.Complexity.Karp.SSVerify.lastF false s := by
    have hs (p : List Bool) : scan (fun (_ : Bool) b => (!b, [])) (fun q => [q]) false p =
        [Cslib.Complexity.Karp.SSVerify.lastF false p] := by
      suffices ∀ z, scan (fun (_ : Bool) b => (!b, [])) (fun q => [q]) z p =
          [Cslib.Complexity.Karp.SSVerify.lastF z p] from this false
      induction p with
      | nil => intro z; rfl
      | cons b p ih => intro z; exact ih (!b)
    have h := polyHead (polyScan (fun (_ : Bool) b => (!b, [])) (fun q => [q]) false)
    simpa [hs] using h
  -- On `delimit c ++ e`.
  have hEntry : IsPolyTime fun s => (fun _ e => entryOk e) (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (hA.comp polyIsEmpty)) (polyNotB ((hA.comp hF).comp hLast))
  -- On `delimit x ++ delimit e ++ f`.
  have hx := hF
  have he := hA.comp hF
  have hf := hA.comp hA
  have hj := hf.comp hF
  have hJ := hx.comp hF
  have hjob := polyFrameAt hj hJ
  have hStep : ∀ {J E F : List Bool → List Bool}, IsPolyTime J → IsPolyTime E → IsPolyTime F →
      IsPolyTime fun s => stepOk (J s) (E s) (F s) := fun hJ₀ hE₀ hF₀ =>
    combine Bool.and (combine Bool.and
        (polyNatAdd ((hE₀.comp hA).comp hF) (hJ₀.comp hF) ((hF₀.comp hA).comp hF))
        (polyNatAdd ((hE₀.comp hA).comp hA) ((hJ₀.comp hA).comp hA) ((hF₀.comp hA).comp hA)))
      (polyNotB (polyNatLt ((hJ₀.comp hA).comp hF) ((hF₀.comp hA).comp hF)))
  have hLink : IsPolyTime fun s =>
      linkOk (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyIteB (hf.comp polyIsEmpty) (polyNotB (polyNatLt ((he.comp hA).comp hA) (hx.comp hA)))
      (combine Bool.and (polyFrameLt hj hJ) (hStep hjob he hf))
  have hcount : IsPolyTime fun s => Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck
      false (indexFields (W s)) [true, true] :=
    (polyPair (hW.comp (Cslib.Complexity.PolynomialEncoding.FrameMap.polyFrameMap _ _ _))
      (polyConst [true, true])).comp
        (Cslib.Complexity.PolynomialEncoding.FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and (polyAllF hEntry (polyConst []) hW) hcount)
    (polyAll2 hLink hX (polyPack (polyConst []) hW) (polyAppend hW (polyConst (delimit []))))

private theorem polyVerify : IsPolyTime verify := polyVerifyOf polyCheckRaw

/-- **JOB SEQUENCING WITH DEADLINES, PROCESSING TIMES, AND PROFITS belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem jobSequencingWithProcessingTimes_mem_NP :
    jobSequencingWithProcessingTimesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := JobSequencingWithProcessingTimesInstance) x with
  | none => simp [jobSequencingWithProcessingTimesDec, hx, verify]
  | some i =>
    obtain ⟨jobs, K⟩ := i
    simp only [jobSequencingWithProcessingTimesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨order, hnd, hlt, hK, hdl⟩
      refine ⟨bitEncode (entries jobs 0 0 order), ?_, ?_⟩
      · simpa using length_entries_le hx hnd hlt
      · simpa [verify, hx] using checkRaw_complete hx hnd hlt hK hdl
    · rintro ⟨w, -, hv⟩
      simp only [verify, hx, Option.isSome_some, Bool.true_and] at hv
      exact checkRaw_sound hx hv

end MetaMathlibExt.Complexity.NPComplete.JobSequencingWithProcessingTimes
