/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ParallelMachinesDeadlinesDefs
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
import Mathlib.Tactic.Linarith

/-!
# PARALLEL MACHINES WITH DEADLINES belongs to NP

This module proves `parallelMachinesDeadlines_mem_NP`. A certificate for an instance with jobs
`(p₁, d₁), …, (pₙ, dₙ)` and `m` machines is a list of records `(k, μ, s, e)`, and the check
accepts it when all of the following hold.

* There are as many records as jobs.
* The record `(k, μ, s, e)` of job `(p, d)`, in the order of the jobs, has `μ < m`, `s + p = e`
  and `e ≤ d`.
* The tags `k` of the records are pairwise distinct.
* Every two records `(k, μ, s, e)` and `(k', μ', s', e')`, a record with itself included, have
  `k = k'`, `μ ≠ μ'`, `e ≤ s'` or `e' ≤ s`.

`checkRaw` makes these tests on raw bit strings with the loops over frames of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`: the SUBSET-SUM verifier
`Cslib.Complexity.Karp.SSVerify.ssCheck` with the full mask for each `s + p = e`, and the
frame-multiplicity test `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on the
canonical codes of the tags. The verifier accepts a pair of bit strings when both decode and
`checkRaw` passes. Every yes-instance `x` has a certificate of at most `11 (|x| + 1)²` bits that
passes.

The layout of the proof (a decoded check with `check_sound` and `check_complete`, a raw check with
`checkRaw_eq` and `polyCheckRaw`, and the section titles) follows
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, `length_certificateOf_le` follows
its `length_certificateOf_le_of_decode`, and the proof of `parallelMachinesDeadlines_mem_NP`
follows that of `conjunctiveBooleanQuery_mem_NP`. The helpers copied or adapted from other modules
are gathered in the first section, each with a comment naming its source: the scan helpers and
`countCheck_frames` of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`; the private
`blocks_of_decode` of `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`; and
`size_decodeNat_le`, `length_encode_pairs_le` and the verifier (`verify`, `verify_of_decode`,
`verify_of_decode_none_left`, `verify_of_decode_none_right`, `polyVerify`) of
`ConjunctiveBooleanQueryMemNP`, the verifier here for any instance type, certificate type and raw
check. Outside that section, `sumSS`, `addEq`, `addEq_eq` and `polyAddEq` adapt the private
`guardSS`, `guard`, `guard_iff` and `polyGuard` of `KAnonymityMemNP`, and the count argument of
`countCheck_tags` adapts the second half of its private `canon_iff`.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.ParallelMachinesDeadlines

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyAppend polyDelimit polyPair)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)

/-! ### Helpers copied or adapted from other modules

Each declaration of this section copies or adapts a declaration of another module, named in the
comment above it. -/

-- Copy of the private `natStep` of `KAnonymityMemNP.lean`: with `natFinish`, the scan that writes
-- a payload in canonical binary.
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

-- Copy of the private `natFinish` of `KAnonymityMemNP.lean`.
private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

-- Copy of the private `scan_nat_aux` of `KAnonymityMemNP.lean`.
private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

-- Copy of the private `scan_nat` of `KAnonymityMemNP.lean`.
private theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

-- Copy of the private `countCheck_frames` of `KAnonymityMemNP.lean`.
private theorem countCheck_frames (dir : Bool) (L : List (List Bool)) (u : List Bool) :
    countCheck dir (L.map delimit).flatten u =
      L.all fun s => decide (u.length ≤ L.count s) == dir := by
  simp [countCheck, undelimitBlocks_flatten_delimit]

-- The private `blocks_of_decode` of `FrameLoop.lean` (also the forward half of
-- `bitDecode_list_iff` of `KAnonymityMemNP.lean`), followed by the public `blocks_decode_sound`.
private theorem list_parts {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α}
    (h : bitDecode (α := List α) r = some as) :
    ∃ ps : List (List Bool), r = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode (α := α) p = some a) ps as := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

-- Copy of the private `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- Adapted from `length_encode_pairs_le` of `ConjunctiveBooleanQueryMemNP.lean`, for lists of any
-- type with a bound on the encoding of each element.
private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (T : List α) (B : ℕ)
    (h : ∀ r ∈ T, (bitEncode r).length ≤ B) : (bitEncode T).length ≤ T.length * (2 * B + 1) := by
  induction T with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons r T ih =>
    have hr := h r (by simp)
    have hT := ih fun q hq => h q (by simp [hq])
    change (delimit (bitEncode r) ++ bitEncode T).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`, for any instance type
-- `α`, certificate type `β` and raw check: the instance and the certificate decode, and the raw
-- check passes.
private def verify (α β : Type) [BitstringEncoding α] [BitstringEncoding β]
    (checkRaw : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := α) q.1).isSome && (bitDecode (α := β) q.2).isSome && checkRaw q.1 q.2

-- Adapted from the private `verify_of_decode` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem verify_of_decode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {checkRaw : List Bool → List Bool → Bool} {x w : List Bool} {i : α} {T : β}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify α β checkRaw (x, w) = checkRaw x w := by
  simp [verify, hx, hw]

-- Adapted from the private `verify_of_decode_none_left` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem verify_of_decode_none_left {α β : Type} [BitstringEncoding α]
    [BitstringEncoding β] {checkRaw : List Bool → List Bool → Bool} {x : List Bool}
    (hx : bitDecode (α := α) x = none) (w : List Bool) : verify α β checkRaw (x, w) = false := by
  simp [verify, hx]

-- Adapted from the private `verify_of_decode_none_right` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem verify_of_decode_none_right {α β : Type} [BitstringEncoding α]
    [BitstringEncoding β] {checkRaw : List Bool → List Bool → Bool} {w : List Bool}
    (hw : bitDecode (α := β) w = none) (x : List Bool) : verify α β checkRaw (x, w) = false := by
  simp [verify, hw]

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`, for instance and
-- certificate types whose decodability is polynomial-time to test and a raw check that is
-- polynomial-time on polynomial-time computed arguments.
private theorem polyVerify {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {checkRaw : List Bool → List Bool → Bool} (hα : PolyDecodable α) (hβ : PolyDecodable β)
    (hc : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => checkRaw (X s) (W s)) :
    IsPolyTime (verify α β checkRaw) := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have h := combine Bool.and (combine Bool.and (hα _ hX) (hβ _ hW)) (hc hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### Sums of two binary naturals -/

-- The SUBSET-SUM instance with the numbers `x` and `y` and the target `z`, on raw payloads.
private def sumSS (x y z : List Bool) : List Bool :=
  delimit (normalizeNat z) ++ (delimit (normalizeNat x) ++ delimit (normalizeNat y))

-- `x + y = z` for the values of the payloads, decided by the SUBSET-SUM verifier with the full
-- mask.
private def addEq (x y z : List Bool) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck (sumSS x y z) [true, true]

private theorem addEq_eq (x y z : List Bool) :
    addEq x y z = decide (decodeNat x + decodeNat y = decodeNat z) := by
  have he : sumSS x y z =
      Cslib.Complexity.Karp.encodeSS [decodeNat x, decodeNat y] (decodeNat z) := by
    simp [sumSS, Cslib.Complexity.Karp.encodeSS, normalizeNat_eq_encode_decode]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, addEq, he,
    Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

private theorem polyAddEq {x y z : List Bool → List Bool} (hx : IsPolyTime x)
    (hy : IsPolyTime y) (hz : IsPolyTime z) : IsPolyTime fun s => addEq (x s) (y s) (z s) := by
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hs : IsPolyTime fun s => sumSS (x s) (y s) (z s) :=
    polyAppend ((hz.comp hN).comp polyDelimit)
      (polyAppend ((hx.comp hN).comp polyDelimit) ((hy.comp hN).comp polyDelimit))
  exact (polyPair hs (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

/-! ### The check on decoded instances -/

/-- A record of the certificate: the tag `k`, the machine `μ`, the start time `s` and the
completion time `e` of a job. -/
private abbrev Rec := ℕ × ℕ × ℕ × ℕ

/-- The certificate: one record per job. -/
private abbrev Certificate := List Rec

/-- The record `r` of a job `(p, d)` on `m` machines: `μ < m`, `s + p = e` and `e ≤ d`. -/
private def recOk (m : ℕ) (job : ℕ × ℕ) (r : Rec) : Bool :=
  decide (r.2.1 < m) && decide (r.2.2.1 + job.1 = r.2.2.2) && decide (r.2.2.2 ≤ job.2)

/-- Two records have the same tag, different machines, or do not overlap. -/
private def apart (r r' : Rec) : Bool :=
  decide (r.1 = r'.1) || !decide (r.2.1 = r'.2.1) || decide (r.2.2.2 ≤ r'.2.2.1) ||
    decide (r'.2.2.2 ≤ r.2.2.1)

/-- The check of a certificate against a decoded instance. -/
private def check (i : ParallelMachinesDeadlinesInstance) (T : Certificate) : Bool :=
  (decide (i.1.length = T.length) && (i.1.zip T).all fun p => recOk i.2 p.1 p.2) &&
    decide (T.map Prod.fst).Nodup && T.all fun r => T.all (apart r)

/-- **Soundness.** A passing certificate gives a feasible schedule. -/
private theorem check_sound {i : ParallelMachinesDeadlinesInstance} {T : Certificate}
    (h : check i T = true) : ParallelMachinesDeadlinesFeasible i := by
  obtain ⟨jobs, m⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hlen, hrec⟩, hnd⟩, hap⟩ := h
  -- The record of job `j`.
  have hrec' : ∀ j (hj : j < T.length), T[j].2.1 < m ∧
      T[j].2.2.1 + (jobs.getD j (0, 0)).1 = T[j].2.2.2 ∧
      T[j].2.2.2 ≤ (jobs.getD j (0, 0)).2 := by
    intro j hj
    have hj' : j < jobs.length := hlen ▸ hj
    have hz : j < (jobs.zip T).length := by simp [hj, hj']
    have := hrec _ (List.getElem_mem hz)
    simp only [List.getElem_zip, recOk, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [List.getD_eq_getElem _ _ hj']
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hgetD (f : Rec → ℕ) {j : ℕ} (hj : j < T.length) : (T.map f).getD j 0 = f T[j] := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  unfold ParallelMachinesDeadlinesFeasible
  dsimp only
  refine ⟨T.map fun r => r.2.2.1, by simp [hlen], T.map fun r => r.2.1, by simp [hlen],
    fun j hj => ?_, fun j hj => ?_, fun a ha b hb hab hμ => ?_⟩
  · rw [hgetD _ (hlen ▸ hj)]
    exact (hrec' j (hlen ▸ hj)).1
  · rw [hgetD _ (hlen ▸ hj)]
    have := hrec' j (hlen ▸ hj)
    omega
  · have haT : a < T.length := hlen ▸ ha
    have hbT : b < T.length := hlen ▸ hb
    rw [hgetD _ haT, hgetD _ hbT] at hμ
    rw [hgetD _ haT, hgetD _ hbT]
    have hk : T[a].1 ≠ T[b].1 := fun he => by
      have := (hnd.getElem_inj_iff (hi := by simpa using haT) (hj := by simpa using hbT)).mp
        (by simpa using he)
      omega
    have h₁ := hap _ (List.getElem_mem haT) _ (List.getElem_mem hbT)
    simp only [apart, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at h₁
    have ra := hrec' a haT
    have rb := hrec' b hbT
    rcases h₁ with ((h₁ | h₁) | h₁) | h₁
    · exact absurd h₁ hk
    · exact absurd hμ h₁
    · left; omega
    · right; omega

/-- The certificate of a schedule: the record of job `j` has the tag `j`, the machine and start
time of job `j`, and its completion time. -/
private def certificateOf (jobs : List (ℕ × ℕ)) (start machine : List ℕ) : Certificate :=
  List.ofFn fun j : Fin jobs.length =>
    (j, machine.getD j 0, start.getD j 0, start.getD j 0 + (jobs.getD j (0, 0)).1)

private theorem length_certificateOf (jobs : List (ℕ × ℕ)) (start machine : List ℕ) :
    (certificateOf jobs start machine).length = jobs.length := by
  simp [certificateOf]

/-- **Completeness.** A feasible schedule passes its certificate. -/
private theorem check_complete {jobs : List (ℕ × ℕ)} {m : ℕ} {start machine : List ℕ}
    (hm : ∀ j < jobs.length, machine.getD j 0 < m)
    (hd : ∀ j < jobs.length, start.getD j 0 + (jobs.getD j (0, 0)).1 ≤ (jobs.getD j (0, 0)).2)
    (hdisj : ∀ a < jobs.length, ∀ b < jobs.length, a < b → machine.getD a 0 = machine.getD b 0 →
      start.getD a 0 + (jobs.getD a (0, 0)).1 ≤ start.getD b 0 ∨
        start.getD b 0 + (jobs.getD b (0, 0)).1 ≤ start.getD a 0) :
    check (jobs, m) (certificateOf jobs start machine) = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨(length_certificateOf jobs start machine).symm, fun p hp => ?_⟩, ?_⟩,
    fun r hr r' hr' => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hk₁ : k < jobs.length := by simp [length_certificateOf] at hk; omega
    simp only [List.getElem_zip, certificateOf, List.getElem_ofFn, recOk, Bool.and_eq_true,
      decide_eq_true_eq]
    rw [← List.getD_eq_getElem _ (0, 0) hk₁]
    exact ⟨⟨hm k hk₁, rfl⟩, hd k hk₁⟩
  · rw [certificateOf, List.map_ofFn]
    exact List.nodup_ofFn.mpr fun a b h => Fin.ext (by simpa using h)
  · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hr'
    simp only [apart, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]
    by_cases hab : (a : ℕ) = b
    · exact Or.inl (Or.inl (Or.inl hab))
    by_cases hμ : machine.getD a 0 = machine.getD b 0
    · rcases Nat.lt_or_gt_of_ne hab with h | h
      · rcases hdisj a a.2 b b.2 h hμ with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'
      · rcases hdisj b b.2 a a.2 h hμ.symm with h' | h'
        · exact Or.inr h'
        · exact Or.inl (Or.inr h')
    · exact Or.inl (Or.inl (Or.inr hμ))

/-! ### The check on raw bit strings -/

/-- `recOk`, read on the number of machines `M`, a job `j` and its record `r`. -/
private def recOkRaw (M j r : List Bool) : Bool :=
  decide (decodeNat (firstFrame (afterFrame r)) < decodeNat M) &&
    addEq (firstFrame (afterFrame (afterFrame r))) (firstFrame j)
      (afterFrame (afterFrame (afterFrame r))) &&
    !decide (decodeNat (afterFrame j) < decodeNat (afterFrame (afterFrame (afterFrame r))))

/-- `apart`, read on records `r` and `r'`. -/
private def apartRaw (r r' : List Bool) : Bool :=
  decide (decodeNat (firstFrame r) = decodeNat (firstFrame r')) ||
    !decide (decodeNat (firstFrame (afterFrame r)) = decodeNat (firstFrame (afterFrame r'))) ||
    !decide (decodeNat (firstFrame (afterFrame (afterFrame r'))) <
      decodeNat (afterFrame (afterFrame (afterFrame r)))) ||
    !decide (decodeNat (firstFrame (afterFrame (afterFrame r))) <
      decodeNat (afterFrame (afterFrame (afterFrame r'))))

/-- The frames of the canonical codes of the tags of the records of a raw certificate. -/
private def tagCodes (w : List Bool) : List Bool :=
  frameMap natStep natFinish none (frameMap (cutStep true false) (fun _ => []) (some false) w)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  all2 recOkRaw (afterFrame x) (firstFrame x) w && countCheck false (tagCodes w) [true, true] &&
    allF (fun W r => allF apartRaw r W) w w

/-! ### The raw check reads the decoded instance -/

private theorem recOkRaw_eq (M : List Bool) {j r : List Bool} {job : ℕ × ℕ} {R : Rec}
    (hj : bitDecode j = some job) (hr : bitDecode r = some R) :
    recOkRaw M j r = recOk (decodeNat M) job R := by
  obtain ⟨p, d⟩ := job
  obtain ⟨k, μ, s, e⟩ := R
  obtain ⟨hp, hd⟩ := decode_pair_fields hj
  obtain ⟨-, hr₁⟩ := decode_pair_fields hr
  obtain ⟨hμ, hr₂⟩ := decode_pair_fields hr₁
  obtain ⟨hs, he⟩ := decode_pair_fields hr₂
  simp only [recOkRaw, recOk, addEq_eq, Option.some.inj hp, Option.some.inj hd,
    Option.some.inj hμ, Option.some.inj hs, Option.some.inj he, ← decide_not, not_lt]

private theorem apartRaw_eq {r r' : List Bool} {R R' : Rec} (hr : bitDecode r = some R)
    (hr' : bitDecode r' = some R') : apartRaw r r' = apart R R' := by
  obtain ⟨k, μ, s, e⟩ := R
  obtain ⟨k', μ', s', e'⟩ := R'
  obtain ⟨hk, hr₁⟩ := decode_pair_fields hr
  obtain ⟨hμ, hr₂⟩ := decode_pair_fields hr₁
  obtain ⟨hs, he⟩ := decode_pair_fields hr₂
  obtain ⟨hk', hr₁'⟩ := decode_pair_fields hr'
  obtain ⟨hμ', hr₂'⟩ := decode_pair_fields hr₁'
  obtain ⟨hs', he'⟩ := decode_pair_fields hr₂'
  simp only [apartRaw, apart, Option.some.inj hk, Option.some.inj hμ, Option.some.inj hs,
    Option.some.inj he, Option.some.inj hk', Option.some.inj hμ', Option.some.inj hs',
    Option.some.inj he', ← decide_not, not_lt]

-- On a decoded certificate, the tag codes are the canonical codes of the tags.
private theorem tagCodes_eq {w : List Bool} {T : Certificate} (h : bitDecode w = some T) :
    tagCodes w = (T.map fun r => delimit (encodeNat r.1)).flatten := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  rw [tagCodes, frameMap_frames, ← firstFrame_eq,
    show (ps.map fun p => delimit (firstFrame p)) = (ps.map firstFrame).map delimit by simp,
    frameMap_frames]
  simp only [List.map_map, Function.comp_def, scan_nat, normalizeNat_eq_encode_decode]
  congr 1
  clear h
  induction hf with
  | nil => rfl
  | @cons p r ps T hp _ ih =>
    obtain ⟨k, rest⟩ := r
    simp only [List.map_cons, ih, Option.some.inj (decode_pair_fields hp).1]

-- On the canonical codes of the tags, the multiplicity check with the bound `2` says that the
-- tags are pairwise distinct. The count argument adapts the second half of the private
-- `canon_iff` of `KAnonymityMemNP.lean`.
private theorem countCheck_tags (T : Certificate) :
    countCheck false (T.map fun r => delimit (encodeNat r.1)).flatten [true, true] =
      decide (T.map Prod.fst).Nodup := by
  have hm : (T.map fun r => delimit (encodeNat r.1)) =
      ((T.map Prod.fst).map encodeNat).map delimit := by
    simp [List.map_map, Function.comp_def]
  have hinj : Function.Injective encodeNat := encodingNatBool.encode_injective
  rw [hm, countCheck_frames, Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff,
    List.nodup_iff_count_le_one, List.forall_mem_map]
  simp only [List.count_map_of_injective _ _ hinj, List.length_cons, List.length_nil]
  constructor
  · intro h a
    by_cases ha : a ∈ T.map Prod.fst
    · have := h a ha
      simp only [beq_false, Bool.not_eq_true', decide_eq_false_iff_not] at this
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    simp only [beq_false, Bool.not_eq_true', decide_eq_false_iff_not]
    omega

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : ParallelMachinesDeadlinesInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  obtain ⟨jobs, m⟩ := i
  obtain ⟨hJ, hM⟩ := decode_pair_fields hx
  simp only [checkRaw, check]
  rw [all2_decode hJ hw (fun j r job R hj hr => recOkRaw_eq _ hj hr), tagCodes_eq hw,
    countCheck_tags, allF_decode hw (fun r R hr => by
      rw [allF_decode hw (fun r' R' hr' => apartRaw_eq hr hr')]), Option.some.inj hM]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- The fields of a record `r = delimit k ++ delimit μ ++ delimit s ++ e`.
  have hμ := hA.comp hF
  have hs := (hA.comp hA).comp hF
  have he := (hA.comp hA).comp hA
  -- On `delimit M ++ delimit j ++ r`: the number of machines, the job and the record.
  have hM := hF
  have hj := hA.comp hF
  have hr := hA.comp hA
  have hRecOk : IsPolyTime fun s => recOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (polyNatLt (hr.comp hμ) hM)
      (polyAddEq (hr.comp hs) (hj.comp hF) (hr.comp he)))
      (polyNotB (polyNatLt (hj.comp hA) (hr.comp he)))
  -- On `delimit r ++ r'`: two records.
  have hApart : IsPolyTime fun s => apartRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (combine Bool.or
      (polyNatEq (hF.comp hF) (hA.comp hF))
      (polyNotB (polyNatEq (hF.comp hμ) (hA.comp hμ))))
      (polyNotB (polyNatLt (hA.comp hs) (hF.comp he))))
      (polyNotB (polyNatLt (hF.comp hs) (hA.comp he)))
  have hRow : IsPolyTime fun s => allF apartRaw (afterFrame s) (firstFrame s) :=
    polyAllF hApart hA hF
  have hTags : IsPolyTime fun s => tagCodes (W s) :=
    hW.comp ((polyFrameMap (cutStep true false) (fun _ => []) (some false)).comp
      (polyFrameMap natStep natFinish none))
  have h₁ := polyAll2 hRecOk (hX.comp hA) (hX.comp hF) hW
  have h₂ := (polyPair hTags (polyConst [true, true])).comp (isPolyTime_countCheck false)
  have h₃ := polyAllF (P := fun W r => allF apartRaw r W) hRow hW hW
  exact combine Bool.and (combine Bool.and h₁ h₂) h₃

private theorem polyDecodable_instance : PolyDecodable ParallelMachinesDeadlinesInstance :=
  polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    polyDecodable_nat

private theorem polyDecodable_certificate : PolyDecodable Certificate :=
  polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))

/-! ### The certificate is short -/

/-- **The certificate is short.** On an encoding `x` of an instance, the certificate of a schedule
whose machines are below the number of machines and whose jobs meet their deadlines is at most
`11 (|x| + 1)²` bits long. -/
private theorem length_certificateOf_le {x : List Bool} {i : ParallelMachinesDeadlinesInstance}
    (hx : bitDecode x = some i) {start machine : List ℕ}
    (hm : ∀ j < i.1.length, machine.getD j 0 < i.2)
    (hd : ∀ j < i.1.length,
      start.getD j 0 + (i.1.getD j (0, 0)).1 ≤ (i.1.getD j (0, 0)).2) :
    (bitEncode (certificateOf i.1 start machine)).length ≤ 11 * (x.length + 1) ^ 2 := by
  obtain ⟨jobs, m⟩ := i
  obtain ⟨Jp, Mp, rfl, hJp, hMp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  dsimp only at hm hd
  have hsm : m.size ≤ Mp.length + 1 := Option.some.inj hMp ▸ size_decodeNat_le Mp
  have hn : jobs.length ≤ Jp.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hJp
  -- Each deadline is no longer than the encoding of the jobs.
  have hdl : ∀ j < jobs.length, (jobs.getD j (0, 0)).2.size ≤ Jp.length := by
    intro j hj
    have hsum := sum_le_of_decode (fun job : ℕ × ℕ => job.2.size) (fun b job hb => by
      obtain ⟨p, d⟩ := job
      obtain ⟨q, r, rfl, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hb
      have := Option.some.inj hr ▸ size_decodeNat_le r
      simp only [List.length_append, length_delimit]
      omega) hJp
    have hmem : jobs.getD j (0, 0) ∈ jobs := by
      rw [List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem _
    exact (List.le_sum_of_mem (List.mem_map_of_mem hmem)).trans hsum
  set X := 2 * Jp.length + 1 + Mp.length with hX
  have hrec : ∀ r ∈ certificateOf jobs start machine, (bitEncode r).length ≤ 5 * (X + 1) := by
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    have hj := j.2
    have hk : (j : ℕ).size ≤ Jp.length :=
      Nat.size_le.mpr ((hj.trans_le hn).trans Nat.lt_two_pow_self)
    have hμ : (machine.getD j 0).size ≤ m.size := Nat.size_le_size (hm j hj).le
    have hs : (start.getD j 0).size ≤ (jobs.getD j (0, 0)).2.size :=
      Nat.size_le_size (by have := hd j hj; omega)
    have he : (start.getD j 0 + (jobs.getD j (0, 0)).1).size ≤ (jobs.getD j (0, 0)).2.size :=
      Nat.size_le_size (hd j hj)
    have hdj := hdl j hj
    change (delimit (bitEncode (j : ℕ)) ++ (delimit (bitEncode (machine.getD j 0)) ++
      (delimit (bitEncode (start.getD j 0)) ++
        bitEncode (start.getD j 0 + (jobs.getD j (0, 0)).1)))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have h := length_encode_list_le _ _ hrec
  rw [length_certificateOf] at h
  simp only [List.length_append, length_delimit]
  rw [← hX]
  have hnX : jobs.length ≤ X := by omega
  calc (bitEncode (certificateOf jobs start machine)).length ≤ _ := h
    _ ≤ X * (2 * (5 * (X + 1)) + 1) := Nat.mul_le_mul hnX le_rfl
    _ ≤ 11 * (X + 1) ^ 2 := by nlinarith

/-- **PARALLEL MACHINES WITH DEADLINES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem parallelMachinesDeadlines_mem_NP :
    parallelMachinesDeadlinesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 11 * (Polynomial.X + 1) ^ 2,
    verify ParallelMachinesDeadlinesInstance Certificate checkRaw,
    polyVerify polyDecodable_instance polyDecodable_certificate polyCheckRaw, fun x => ?_⟩
  cases hx : bitDecode (α := ParallelMachinesDeadlinesInstance) x with
  | none =>
    simp [parallelMachinesDeadlinesDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [parallelMachinesDeadlinesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨start, -, machine, -, hm, hd, hdisj⟩
      refine ⟨bitEncode (certificateOf i.1 start machine), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hm hd
      · rw [verify_of_decode hx (bitDecode_bitEncode _), checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hm hd hdisj
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.ParallelMachinesDeadlines
