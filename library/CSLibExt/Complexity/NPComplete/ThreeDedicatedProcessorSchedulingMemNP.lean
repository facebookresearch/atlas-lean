/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeDedicatedProcessorSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum

/-!
# 3-DEDICATED PROCESSOR SCHEDULING belongs to NP

A certificate for an instance `(tasks, K)` gives every task `j` its run `(s_j, f_j)`, from its
start `s_j` to its finish `f_j`, together with the number `n` of tasks and an index list of them.
The check `check i c` asks that the instance is well formed; that the finish of every task is its
length plus its start, and at most `K`; that the index list lists the `n` tasks, each once; and
that any two different tasks whose processors meet run one after the other: one finishes no later
than the other starts.

* `clashFree` and `clashFree_iff`: the test over every pair of an index list of jobs, each with a
  run and a list of processors. `clashFreeR` is the test on bit strings, a loop over the index
  list nested in another (`clashFreeR_eq`, `isPolyTime_clashFreeR`). The section that holds them
  does not depend on the problem.
* `check_sound`: the starts of a passing certificate are a schedule within the bound.
* `check_complete`: the runs of a schedule within the bound, `n` and the list `0, …, n - 1` pass
  the check; this certificate has at most `40 (|x| + 1)²` bits on an encoding `x`
  (`length_certOf_le`).
* `checkRaw`: the check on bit strings, read with the polynomial-time loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`. The index list and every list of processors
  are free of repetitions when their codes, normalized frame by frame, pass the multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`, and the SUBSET-SUM verifier
  `Cslib.Complexity.Karp.SSVerify.ssCheck` checks each finish (`polyCheckRaw`); `checkRaw_eq`
  relates `checkRaw` to `check`.
* `threeDedicatedProcessorScheduling_mem_NP`: 3-DEDICATED PROCESSOR SCHEDULING belongs to NP.

The helpers of the section on general helpers follow private declarations of other modules.
`decodeNat_eq_of_bitDecode` and `size_decodeNat_le` are copied from the private
`decodeNat_eq_of_decode` and `size_decodeNat_le` of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP` (also in
`CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP`); `verifier`, its three
decoding lemmas, `isPolyTime_verifier` and `mem_NP_of_check` are adapted from its `verify`, its
decoding lemmas, `polyVerify` and the proof of `conjunctiveBooleanQuery_mem_NP`.
`bitDecode_list_iff` is copied from the private lemma of that name in
`CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, and `normalizeStep`, `normalizeFinish`,
`scan_normalizeStep`, `scan_normalize`, `isPolyTime_normalizeFrames` and
`countCheck_flatten_delimit` from its `natStep`, `natFinish`, `scan_nat_aux`, `scan_nat`,
`polyMap2` and `countCheck_frames` (the two steps of the scan are also the private `normStep` and
`normFinish` of `CSLibExt.Complexity.NPComplete.MatchingWithConflictPairsMemNP`); the sum test
`sumAddEq` follows its SUBSET-SUM guard `guard`. `length_bitEncode_list_le` follows the private
`list_encode_le` of
`CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Certificate`, and
`length_bitEncode_pair` the private `length_encode_pair` of
`CSLibExt.Computability.Complexity.OracleNPCoNPSeparation` and `csp_s2_gen_pair` of
`CSLibExt.Computability.Complexity.Karp.BinaryCspCorrect`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDedicatedProcessorScheduling

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### General helpers

The helpers of this section do not depend on the problem; the module docstring names the modules
they follow. -/

/-- A bit string that decodes to the natural number `n` has binary value `n`. -/
private theorem decodeNat_eq_of_bitDecode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

/-- The binary value of a bit string `p` has at most `|p| + 1` binary digits. -/
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-- A bit string decodes to a list exactly when it is the concatenation of the self-delimiting
forms of bit strings that decode, in order, to its entries. -/
private theorem bitDecode_list_iff {α : Type} [BitstringEncoding α] (x : List Bool) (l : List α) :
    bitDecode x = some l ↔ ∃ bs : List (List Bool),
      x = (bs.map delimit).flatten ∧ List.Forall₂ (fun b a => bitDecode b = some a) bs l := by
  constructor
  · intro h
    have h' : (undelimitBlocks x).bind (List.mapM (bitDecode (α := α))) = some l := h
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h'
    exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
      List.mapM_eq_some_iff_forall₂.mp hm⟩
  · rintro ⟨bs, rfl, hf⟩
    change (undelimitBlocks _).bind (List.mapM bitDecode) = some l
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    exact List.mapM_eq_some_iff_forall₂.mpr hf

/-- The step of the normalizing scan: it copies a payload bit and remembers it. -/
private def normalizeStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

/-- The end of the normalizing scan: it appends `true` after a final `false`. -/
private def normalizeFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

private theorem scan_normalizeStep (p : List Bool) (q : Option Bool) :
    scan normalizeStep normalizeFinish q p = p ++ normalizeFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, normalizeStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

private theorem scan_normalize (p : List Bool) :
    scan normalizeStep normalizeFinish none p = normalizeNat p := by
  rw [scan_normalizeStep, normalizeNat]
  cases h : p.getLast? with
  | none => simp [normalizeFinish]
  | some b => cases b <;> simp [normalizeFinish]

/-- The numbers of a raw list of numbers, each normalized. -/
private def normalizeFrames : List Bool → List Bool := frameMap normalizeStep normalizeFinish none

private theorem isPolyTime_normalizeFrames : IsPolyTime normalizeFrames := polyFrameMap _ _ _

private theorem normalizeFrames_flatten_delimit (ps : List (List Bool)) :
    normalizeFrames (ps.map delimit).flatten = (ps.map fun p => delimit (normalizeNat p)).flatten :=
  by rw [normalizeFrames, frameMap_frames]; simp only [scan_normalize]

private theorem normalizeFrames_eq_bitEncode {R : List Bool} {as : List ℕ}
    (h : bitDecode R = some as) : normalizeFrames R = bitEncode as := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs,
    normalizeFrames_flatten_delimit, Cslib.Complexity.PolynomialEncoding.encode_decoded_nat_blocks]

/-- The self-delimiting form of a normalized number is the encoding of the one-entry list of its
value. -/
private theorem delimit_normalizeNat_eq_bitEncode (r : List Bool) :
    delimit (normalizeNat r) = bitEncode [decodeNat r] := by
  change _ = delimit (bitEncode (decodeNat r)) ++ []
  rw [List.append_nil, normalizeNat_eq_encode_decode, BinaryNatEncoding.bitEncode_nat]

private theorem countCheck_flatten_delimit (dir : Bool) (L : List (List Bool)) (u : List Bool) :
    countCheck dir (L.map delimit).flatten u =
      L.all fun s => decide (u.length ≤ L.count s) == dir := by
  simp [countCheck, undelimitBlocks_flatten_delimit]

private theorem countCheck_normalizeFrames {R : List Bool} {as : List ℕ}
    (h : bitDecode R = some as) :
    countCheck false (normalizeFrames R) [true, true] = decide as.Nodup := by
  rw [normalizeFrames_eq_bitEncode h]
  change countCheck false (((as.map bitEncode).map delimit).flatten) [true, true] = _
  rw [countCheck_flatten_delimit]
  have hinj : Function.Injective (bitEncode : ℕ → List Bool) :=
    (BitstringEncoding.toEncoding (α := ℕ)).encode_injective
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← List.nodup_map_iff hinj,
    List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ as.map bitEncode
    · have := h a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    omega

/-- `Σ items + s = t`, decided by the SUBSET-SUM verifier with the full mask. -/
private def sumAddEq (items slack target : List Bool) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck
    (delimit (normalizeNat target) ++ (items ++ delimit (normalizeNat slack)))
    (items.map (fun _ => true) ++ [true])

private theorem sumAddEq_eq (as : List ℕ) (slack target : List Bool) :
    sumAddEq (bitEncode as) slack target =
      decide (as.sum + decodeNat slack = decodeNat target) := by
  have hb : bitEncode as = as.flatMap fun a => delimit (encodeNat a) := by
    simpa [BinaryNatEncoding.bitEncode_nat] using
      Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap as
  have he : delimit (normalizeNat target) ++ (bitEncode as ++ delimit (normalizeNat slack)) =
      Cslib.Complexity.Karp.encodeSS (as ++ [decodeNat slack]) (decodeNat target) := by
    simp [hb, Cslib.Complexity.Karp.encodeSS, normalizeNat_eq_encode_decode]
  have hm : (bitEncode as).map (fun _ => true) ++ [true] =
      List.replicate ((bitEncode as).length + 1) true := by
    rw [List.map_const', List.replicate_succ']
  have hl : (as ++ [decodeNat slack]).length ≤ (bitEncode as).length + 1 := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le (bitDecode_bitEncode as)
    simp only [List.length_append, List.length_singleton]
    omega
  rw [sumAddEq, he, hm, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    Cslib.Complexity.SSVerifierSum.pick_all _ _ hl]
  simp

private theorem isPolyTime_sumAddEq {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) : IsPolyTime fun s => sumAddEq (a s) (b s) (c s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have mask (u : List Bool) :
      scan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => [true]) () u =
        u.map (fun _ => true) ++ [true] := by
    induction u <;> simp_all [scan]
  have hinst : IsPolyTime fun s =>
      delimit (normalizeNat (c s)) ++ (a s ++ delimit (normalizeNat (b s))) :=
    polyPack (hc.comp hn) (polyAppend ha ((hb.comp hn).comp polyDelimit))
  have hmask : IsPolyTime fun s => (a s).map (fun _ => true) ++ [true] := by
    have := ha.comp (polyScan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => [true]) ())
    simpa [Function.comp_def, mask] using this
  have h := (polyPair hinst hmask).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  simpa [Function.comp_def, sumAddEq] using h

private theorem length_bitEncode_list_le {α : Type} [BitstringEncoding α] (x : List α) (m : ℕ)
    (h : ∀ a ∈ x, (bitEncode a).length ≤ m) : (bitEncode x).length ≤ x.length * (2 * m + 1) := by
  induction x with
  | nil =>
    change 0 ≤ 0 * (2 * m + 1)
    omega
  | cons a x ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    change (delimit (bitEncode a) ++ bitEncode x).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem length_bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

/-- The verifier of a raw check `R`: both components decode, and `R` accepts. -/
private def verifier (α β : Type) [BitstringEncoding α] [BitstringEncoding β]
    (R : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := α) q.1).isSome && (bitDecode (α := β) q.2).isSome && R q.1 q.2

private theorem verifier_of_decode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (R : List Bool → List Bool → Bool) {x w : List Bool} {i : α} {c : β}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verifier α β R (x, w) = R x w := by
  simp [verifier, hx, hw]

private theorem verifier_of_decode_none_left {α : Type} (β : Type) [BitstringEncoding α]
    [BitstringEncoding β] (R : List Bool → List Bool → Bool) {x : List Bool}
    (hx : bitDecode (α := α) x = none) (w : List Bool) : verifier α β R (x, w) = false := by
  simp [verifier, hx]

private theorem verifier_of_decode_none_right (α : Type) {β : Type} [BitstringEncoding α]
    [BitstringEncoding β] (R : List Bool → List Bool → Bool) {w : List Bool}
    (hw : bitDecode (α := β) w = none) (x : List Bool) : verifier α β R (x, w) = false := by
  simp [verifier, hw]

private theorem isPolyTime_verifier {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {R : List Bool → List Bool → Bool} (hα : PolyDecodable α) (hβ : PolyDecodable β)
    (hR : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => R (X s) (W s)) :
    IsPolyTime (verifier α β R) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have h := combine Bool.and (combine Bool.and (hα _ hX) (hβ _ hW)) (hR hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verifier]

private theorem mem_NP_of_check {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {L : DecisionProblem} {P : α → Prop}
    (hL : ∀ x, L x = true ↔ ∃ i, bitDecode (α := α) x = some i ∧ P i)
    {check : α → β → Bool} {R : List Bool → List Bool → Bool}
    (hR : ∀ {x w : List Bool} {i : α} {c : β}, bitDecode x = some i → bitDecode w = some c →
      R x w = check i c)
    (hα : PolyDecodable α) (hβ : PolyDecodable β)
    (hpoly : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => R (X s) (W s))
    (q : Polynomial ℕ) (hsound : ∀ i c, check i c = true → P i)
    (hcomplete : ∀ x i, bitDecode x = some i → P i →
      ∃ c : β, check i c = true ∧ (bitEncode c).length ≤ q.eval x.length) :
    L ∈ Cslib.Complexity.NP := by
  refine ⟨q, verifier α β R, isPolyTime_verifier hα hβ hpoly, fun x => ?_⟩
  rw [hL]
  constructor
  · rintro ⟨i, hx, hP⟩
    obtain ⟨c, hc, hlen⟩ := hcomplete x i hx hP
    refine ⟨bitEncode c, hlen, ?_⟩
    rw [verifier_of_decode R hx (bitDecode_bitEncode c), hR hx (bitDecode_bitEncode c)]
    exact hc
  · rintro ⟨w, -, hv⟩
    cases hx : bitDecode (α := α) x with
    | none =>
      rw [verifier_of_decode_none_left β R hx] at hv
      exact absurd hv Bool.false_ne_true
    | some i =>
      cases hw : bitDecode (α := β) w with
      | none =>
        rw [verifier_of_decode_none_right α R hw] at hv
        exact absurd hv Bool.false_ne_true
      | some c =>
        rw [verifier_of_decode R hx hw, hR hx hw] at hv
        exact ⟨i, rfl, hsound i c hv⟩


/-! ### Jobs that share a processor run one after the other

The declarations of this section do not depend on the problem. Job `j` runs from its start
`runs[j].1` to its finish `runs[j].2` on the processors `procs[j]`, and an index list names the
jobs to compare. -/

/-- Two lists of processors meet when they have an entry in common. -/
private def meets (p q : List ℕ) : Bool := p.any fun a => q.any fun b => decide (a = b)

private theorem meets_eq_true {p q : List ℕ} : meets p q = true ↔ ∃ k ∈ p, k ∈ q := by
  simp [meets]

/-- Jobs `a` and `b` are apart when they are the same job, when their processors do not meet, or
when one finishes no later than the other starts. -/
private def apart (runs : List (ℕ × ℕ)) (procs : List (List ℕ)) (a b : ℕ) : Bool :=
  decide (a = b) || !meets (procs.getD a []) (procs.getD b []) ||
    decide ((runs.getD a (0, 0)).2 ≤ (runs.getD b (0, 0)).1) ||
    decide ((runs.getD b (0, 0)).2 ≤ (runs.getD a (0, 0)).1)

/-- Every two jobs of the index list `idx` are apart. -/
private def clashFree (runs : List (ℕ × ℕ)) (procs : List (List ℕ)) (idx : List ℕ) : Bool :=
  idx.all fun a => idx.all fun b => apart runs procs a b

/-- When the index list holds exactly the jobs below `n`, the jobs are clash-free exactly when
any two different jobs below `n` whose processors meet run one after the other. -/
private theorem clashFree_iff {runs : List (ℕ × ℕ)} {procs : List (List ℕ)} {idx : List ℕ}
    {n : ℕ} (hidx : ∀ a, a ∈ idx ↔ a < n) :
    clashFree runs procs idx = true ↔ ∀ a b, a < n → b < n → a ≠ b →
      (∃ k ∈ procs.getD a [], k ∈ procs.getD b []) →
      (runs.getD a (0, 0)).2 ≤ (runs.getD b (0, 0)).1 ∨
        (runs.getD b (0, 0)).2 ≤ (runs.getD a (0, 0)).1 := by
  simp only [clashFree, apart, List.all_eq_true, hidx, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true']
  constructor
  · intro h a b ha hb hab hm
    rcases h a ha b hb with ((h | h) | h) | h
    · exact absurd h hab
    · rw [← Bool.not_eq_true, meets_eq_true] at h
      exact absurd hm h
    · exact Or.inl h
    · exact Or.inr h
  · intro h a ha b hb
    by_cases hab : a = b
    · exact Or.inl (Or.inl (Or.inl hab))
    by_cases hm : ∃ k ∈ procs.getD a [], k ∈ procs.getD b []
    · rcases h a b ha hb hab hm with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
    · refine Or.inl (Or.inl (Or.inr ?_))
      rw [← Bool.not_eq_true, meets_eq_true]
      exact hm

/-- A list of `n` distinct numbers below `n` holds every number below `n`. -/
private theorem mem_iff_lt_of_nodup {idx : List ℕ} {n : ℕ} (hnd : idx.Nodup)
    (hlt : ∀ a ∈ idx, a < n) (hlen : idx.length = n) : ∀ a, a ∈ idx ↔ a < n := by
  intro a
  refine ⟨hlt a, fun ha => ?_⟩
  by_contra hna
  -- Otherwise the `n` distinct entries would lie among the `n - 1` numbers below `n` but `a`.
  have hsub : idx.toFinset ⊆ (Finset.range n).erase a := fun b hb => by
    rw [List.mem_toFinset] at hb
    exact Finset.mem_erase.2 ⟨fun h => hna (h ▸ hb), Finset.mem_range.2 (hlt b hb)⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_erase_of_mem (Finset.mem_range.2 ha),
    Finset.card_range] at hcard
  omega

/-- Past its last frame, a raw list has the empty frame. -/
private theorem frameAt_eq_nil_of_length_le {α : Type} [BitstringEncoding α] {x j : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) (hj : as.length ≤ decodeNat j) :
    frameAt j x = [] := by
  obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff x as).1 h
  simp only [frameAt, undelimitBlocks_flatten_delimit]
  exact List.getD_eq_default _ _ (by rw [hf.length_eq]; omega)

-- The run of the job at a raw index in the raw runs `R`; past the last job, the run `(0, 0)`.
private theorem decodeNat_run {R : List Bool} {runs : List (ℕ × ℕ)} (h : bitDecode R = some runs)
    (j : List Bool) :
    decodeNat (firstFrame (frameAt j R)) = (runs.getD (decodeNat j) (0, 0)).1 ∧
      decodeNat (afterFrame (frameAt j R)) = (runs.getD (decodeNat j) (0, 0)).2 := by
  by_cases hj : decodeNat j < runs.length
  · obtain ⟨h₁, h₂⟩ := decode_pair_fields (frameAt_decode h hj)
    rw [List.getD_eq_getElem _ _ hj]
    exact ⟨decodeNat_eq_of_bitDecode h₁, decodeNat_eq_of_bitDecode h₂⟩
  · rw [frameAt_eq_nil_of_length_le h (by omega), List.getD_eq_default _ _ (by omega)]
    exact ⟨(decodeNat_eq_zero_iff _).2 rfl, (decodeNat_eq_zero_iff _).2 rfl⟩

-- The processors of the job at a raw index, read from its raw task by `procsOf`; past the last
-- job, no processors.
private theorem bitDecode_procs {α : Type} [BitstringEncoding α] {procsOf : List Bool → List Bool}
    {procs : α → List ℕ}
    (hp : ∀ b t, bitDecode b = some t → bitDecode (α := List ℕ) (procsOf b) = some (procs t))
    (hp₀ : bitDecode (α := List ℕ) (procsOf []) = some []) {T : List Bool} {ts : List α}
    (hT : bitDecode (α := List α) T = some ts) (j : List Bool) :
    bitDecode (α := List ℕ) (procsOf (frameAt j T)) =
      some ((ts.map procs).getD (decodeNat j) []) := by
  by_cases hj : decodeNat j < ts.length
  · rw [hp _ _ (frameAt_decode hT hj), List.getD_eq_getElem _ _ (by simpa using hj),
      List.getElem_map]
  · rw [frameAt_eq_nil_of_length_le hT (by omega), List.getD_eq_default _ _ (by simp; omega), hp₀]

/-- The raw test of `apart`: jobs at the raw indices `a` and `b`, with the raw tasks `T`, whose
processors `procsOf` reads, and the raw runs `R`. -/
private def apartR (procsOf : List Bool → List Bool) (T R a b : List Bool) : Bool :=
  decide (decodeNat a = decodeNat b) ||
    !anyF (fun pb q => anyF (fun q q' => decide (decodeNat q = decodeNat q')) q pb)
      (procsOf (frameAt b T)) (procsOf (frameAt a T)) ||
    !decide (decodeNat (firstFrame (frameAt b R)) < decodeNat (afterFrame (frameAt a R))) ||
    !decide (decodeNat (firstFrame (frameAt a R)) < decodeNat (afterFrame (frameAt b R)))

/-- The raw test of `clashFree`, over every pair of entries of the raw index list `I`. -/
private def clashFreeR (procsOf : List Bool → List Bool) (T R I : List Bool) : Bool :=
  allF (fun c a => allF
      (fun c' b => apartR procsOf (firstFrame c') (firstFrame (afterFrame c'))
        (afterFrame (afterFrame c')) b)
      (delimit (firstFrame c) ++ (delimit (firstFrame (afterFrame c)) ++ a))
      (afterFrame (afterFrame c)))
    (delimit T ++ (delimit R ++ I)) I

private theorem apartR_eq {α : Type} [BitstringEncoding α] {procsOf : List Bool → List Bool}
    {procs : α → List ℕ}
    (hp : ∀ b t, bitDecode b = some t → bitDecode (α := List ℕ) (procsOf b) = some (procs t))
    (hp₀ : bitDecode (α := List ℕ) (procsOf []) = some []) {T R a b : List Bool} {ts : List α}
    {runs : List (ℕ × ℕ)} {a' b' : ℕ} (hT : bitDecode (α := List α) T = some ts)
    (hR : bitDecode R = some runs) (ha : bitDecode a = some a') (hb : bitDecode b = some b') :
    apartR procsOf T R a b = apart runs (ts.map procs) a' b' := by
  have ea := decodeNat_eq_of_bitDecode ha
  have eb := decodeNat_eq_of_bitDecode hb
  obtain ⟨ra₁, ra₂⟩ := decodeNat_run hR a
  obtain ⟨rb₁, rb₂⟩ := decodeNat_run hR b
  have hm : anyF (fun pb q => anyF (fun q q' => decide (decodeNat q = decodeNat q')) q pb)
      (procsOf (frameAt b T)) (procsOf (frameAt a T)) =
      meets ((ts.map procs).getD a' []) ((ts.map procs).getD b' []) := by
    rw [meets, ← ea, ← eb]
    refine anyF_decode (bitDecode_procs hp hp₀ hT a) fun q k hq => ?_
    refine anyF_decode (bitDecode_procs hp hp₀ hT b) fun q' k' hq' => ?_
    rw [decodeNat_eq_of_bitDecode hq, decodeNat_eq_of_bitDecode hq']
  rw [apartR, apart, hm, ra₁, ra₂, rb₁, rb₂, ea, eb]
  simp only [← Nat.not_lt, decide_not]

private theorem clashFreeR_eq {α : Type} [BitstringEncoding α] {procsOf : List Bool → List Bool}
    {procs : α → List ℕ}
    (hp : ∀ b t, bitDecode b = some t → bitDecode (α := List ℕ) (procsOf b) = some (procs t))
    (hp₀ : bitDecode (α := List ℕ) (procsOf []) = some []) {T R I : List Bool} {ts : List α}
    {runs : List (ℕ × ℕ)} {idx : List ℕ} (hT : bitDecode (α := List α) T = some ts)
    (hR : bitDecode R = some runs) (hI : bitDecode I = some idx) :
    clashFreeR procsOf T R I = clashFree runs (ts.map procs) idx := by
  rw [clashFreeR, clashFree]
  refine allF_decode hI fun a a' ha => ?_
  simp only [firstFrame_delimit, afterFrame_delimit]
  exact allF_decode hI fun b b' hb => by
    simp only [firstFrame_delimit, afterFrame_delimit]
    exact apartR_eq hp hp₀ hT hR ha hb

private theorem isPolyTime_apartR {procsOf : List Bool → List Bool} (hpo : IsPolyTime procsOf) :
    IsPolyTime fun s => apartR procsOf (firstFrame (firstFrame s))
      (firstFrame (afterFrame (firstFrame s))) (afterFrame (afterFrame (firstFrame s)))
      (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hT : IsPolyTime fun s => firstFrame (firstFrame s) := hF.comp hF
  have hR : IsPolyTime fun s => firstFrame (afterFrame (firstFrame s)) := (hF.comp hA).comp hF
  have ha : IsPolyTime fun s => afterFrame (afterFrame (firstFrame s)) := (hF.comp hA).comp hA
  have hmem : IsPolyTime fun s =>
      anyF (fun q q' => decide (decodeNat q = decodeNat q')) (afterFrame s) (firstFrame s) :=
    polyAnyF (polyNatEq hF hA) hA hF
  exact combine Bool.or (combine Bool.or (combine Bool.or (polyNatEq ha hA)
    (polyNotB (polyAnyF hmem ((polyFrameAt hA hT).comp hpo) ((polyFrameAt ha hT).comp hpo))))
    (polyNotB (polyNatLt ((polyFrameAt hA hR).comp hF) ((polyFrameAt ha hR).comp hA))))
    (polyNotB (polyNatLt ((polyFrameAt ha hR).comp hF) ((polyFrameAt hA hR).comp hA)))

private theorem isPolyTime_clashFreeR {procsOf : List Bool → List Bool} (hpo : IsPolyTime procsOf)
    {T R I : List Bool → List Bool} (hT : IsPolyTime T) (hR : IsPolyTime R) (hI : IsPolyTime I) :
    IsPolyTime fun s => clashFreeR procsOf (T s) (R s) (I s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hin := polyAllF (P := fun c' b => apartR procsOf (firstFrame c')
      (firstFrame (afterFrame c')) (afterFrame (afterFrame c')) b) (isPolyTime_apartR hpo)
    (polyPack (hF.comp hF) (polyPack ((hF.comp hA).comp hF) hA)) ((hF.comp hA).comp hA)
  exact polyAllF (P := fun c a => allF
      (fun c' b => apartR procsOf (firstFrame c') (firstFrame (afterFrame c'))
        (afterFrame (afterFrame c')) b)
      (delimit (firstFrame c) ++ (delimit (firstFrame (afterFrame c)) ++ a))
      (afterFrame (afterFrame c))) hin (polyPack hT (polyPack hR hI)) hI

/-- The raw index list `I` lists `n` distinct jobs below `n`, where `Nb` holds `n`. -/
private def indexR (Nb I : List Bool) : Bool :=
  frameCountEq Nb I && allF (fun Nb a => decide (decodeNat a < decodeNat Nb)) Nb I &&
    countCheck false (normalizeFrames I) [true, true]

private theorem indexR_eq {Nb I : List Bool} {n : ℕ} {idx : List ℕ} (hN : bitDecode Nb = some n)
    (hI : bitDecode I = some idx) :
    indexR Nb I = (decide (idx.length = n) && idx.all (fun a => decide (a < n)) &&
      decide idx.Nodup) := by
  rw [indexR, frameCountEq_decode hI, decodeNat_eq_of_bitDecode hN,
    allF_decode hI (Q := fun a => decide (a < n)) fun b a hb => by
      rw [decodeNat_eq_of_bitDecode hb, decodeNat_eq_of_bitDecode hN],
    countCheck_normalizeFrames hI]

private theorem isPolyTime_indexR {Nb I : List Bool → List Bool} (hN : IsPolyTime Nb)
    (hI : IsPolyTime I) : IsPolyTime fun s => indexR (Nb s) (I s) :=
  combine Bool.and (combine Bool.and (polyFrameCountEq hN hI)
    (polyAllF (polyNatLt polyAfterFrame polyFirstFrame) hN hI))
    ((polyPair (hI.comp isPolyTime_normalizeFrames) (polyConst [true, true])).comp
      (isPolyTime_countCheck false))

/-! ### The certificate and its check -/

/-- A certificate: the run `(s, f)` of every task, from its start `s` to its finish `f`; the
number of tasks; and an index list of the tasks. -/
private abbrev Certificate := List (ℕ × ℕ) × ℕ × List ℕ

/-- A task passes when its length is positive and its processors are a nonempty list without
repetitions of processors below `3`. -/
private def taskOk (t : ℕ × List ℕ) : Bool :=
  decide (0 < t.1) && decide (0 < t.2.length) && decide t.2.Nodup &&
    t.2.all fun k => decide (k < 3)

/-- The check of a certificate `(runs, N, idx)` against a decoded instance `(tasks, K)`: the tasks
pass and `0 < K`; `N` is the number of tasks; the finish of every task is its length plus its
start, and at most `K`; `idx` lists `N` distinct tasks below `N`; and the tasks are clash-free. -/
private def check (i : ThreeDedicatedProcessorSchedulingInstance) (c : Certificate) : Bool :=
  i.1.all taskOk && decide (0 < i.2) && decide (i.1.length = c.2.1) &&
    (decide (i.1.length = c.1.length) &&
      (i.1.zip c.1).all fun p => decide ([p.1.1].sum + p.2.1 = p.2.2) && !decide (i.2 < p.2.2)) &&
    (decide (c.2.2.length = c.2.1) && c.2.2.all (fun a => decide (a < c.2.1)) &&
      decide c.2.2.Nodup) &&
    clashFree c.1 (i.1.map Prod.snd) c.2.2

/-- **Soundness.** A passing certificate gives a well-formed instance with a schedule: the starts
of the runs. -/
private theorem check_sound {i : ThreeDedicatedProcessorSchedulingInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ ThreeDedicatedProcessorSchedulingFeasible i := by
  obtain ⟨tasks, K⟩ := i
  obtain ⟨runs, N, idx⟩ := c
  simp only [check] at h
  obtain ⟨h, hclash⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h, hidx⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h, hruns⟩ := Bool.and_eq_true_iff.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, taskOk, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.sum_cons, List.sum_nil, Nat.add_zero] at h hidx hruns
  obtain ⟨⟨htasks, hK⟩, rfl⟩ := h
  obtain ⟨⟨hlenI, hltI⟩, hndI⟩ := hidx
  obtain ⟨hlenR, hzip⟩ := hruns
  have hcl := (clashFree_iff (mem_iff_lt_of_nodup hndI hltI hlenI)).1 hclash
  have hrun (j : ℕ) (hj : j < tasks.length) :
      (runs.getD j (0, 0)).1 + tasks[j].1 = (runs.getD j (0, 0)).2 ∧
        (runs.getD j (0, 0)).2 ≤ K := by
    have hj' : j < runs.length := hlenR ▸ hj
    have hmem : (tasks[j], runs[j]) ∈ tasks.zip runs := by
      have := List.getElem_mem (l := tasks.zip runs) (n := j) (by simp [hj, hj'])
      simpa [List.getElem_zip] using this
    have := hzip _ hmem
    dsimp only at this
    rw [List.getD_eq_getElem _ _ hj']
    exact ⟨by have := of_decide_eq_true this.1; omega, this.2⟩
  refine ⟨⟨fun t ht => ?_, hK⟩, fun j => (runs.getD j (0, 0)).1, fun j => ?_,
    fun j j' hne hshare => ?_⟩
  · obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := htasks t ht
    exact ⟨h₁, List.ne_nil_of_length_pos h₂, h₃, h₄⟩
  · have := hrun j j.2
    simp only [List.get_eq_getElem]
    omega
  · have ej (j : Fin tasks.length) : (tasks.map Prod.snd).getD j [] = (tasks.get j).2 := by
      rw [List.getD_eq_getElem _ _ (by simp : (j : ℕ) < (tasks.map Prod.snd).length)]
      simp
    have hm : ∃ k ∈ (tasks.map Prod.snd).getD j [], k ∈ (tasks.map Prod.snd).getD j' [] := by
      rw [ej j, ej j']
      exact hshare
    have h₁ := hrun j j.2
    have h₂ := hrun j' j'.2
    have := hcl j j' j.2 j'.2 (Fin.val_ne_of_ne hne) hm
    simp only [List.get_eq_getElem]
    omega

/-- The certificate of the start times `s`. -/
private def certOf (i : ThreeDedicatedProcessorSchedulingInstance) (s : Fin i.1.length → ℕ) :
    Certificate :=
  (List.ofFn fun j => (s j, s j + (i.1.get j).1), i.1.length, List.range i.1.length)

/-- **Completeness.** The start times of a schedule within the bound give a passing
certificate. -/
private theorem check_complete {i : ThreeDedicatedProcessorSchedulingInstance} (hw : WellFormed i)
    {s : Fin i.1.length → ℕ} (hK : ∀ j, s j + (i.1.get j).1 ≤ i.2)
    (hdis : ∀ j j', j ≠ j' → (∃ k ∈ (i.1.get j).2, k ∈ (i.1.get j').2) →
      s j + (i.1.get j).1 ≤ s j' ∨ s j' + (i.1.get j').1 ≤ s j) :
    check i (certOf i s) = true := by
  obtain ⟨tasks, K⟩ := i
  obtain ⟨htasks, hK₀⟩ := hw
  have e₁ : tasks.all taskOk = true := List.all_eq_true.2 fun t ht => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := htasks t ht
    simpa [taskOk, h₁, List.length_pos_of_ne_nil h₂, h₃] using h₄
  have e₂ : decide (0 < K) = true := decide_eq_true hK₀
  have e₃ : decide (tasks.length = tasks.length) = true := decide_eq_true rfl
  have e₄ : (decide (tasks.length = (List.ofFn fun j => (s j, s j + (tasks.get j).1)).length) &&
      (tasks.zip (List.ofFn fun j => (s j, s j + (tasks.get j).1))).all
        fun p => decide ([p.1.1].sum + p.2.1 = p.2.2) && !decide (K < p.2.2)) = true := by
    rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
    refine ⟨by simp, fun p hp => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    simp only [List.length_zip, List.length_ofFn, min_self] at hk
    have := hK ⟨k, hk⟩
    simp only [List.get_eq_getElem] at this
    rw [List.getElem_zip, List.getElem_ofFn]
    simp only [List.get_eq_getElem, List.sum_cons, List.sum_nil, Nat.add_zero, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    exact ⟨decide_eq_true (Nat.add_comm _ _), this⟩
  have e₅ : (decide ((List.range tasks.length).length = tasks.length) &&
      (List.range tasks.length).all (fun a => decide (a < tasks.length)) &&
      decide (List.range tasks.length).Nodup) = true := by
    simp [List.nodup_range]
  have e₆ : clashFree (List.ofFn fun j => (s j, s j + (tasks.get j).1)) (tasks.map Prod.snd)
      (List.range tasks.length) = true := by
    rw [clashFree_iff (n := tasks.length) fun a => List.mem_range]
    intro a b ha hb hab hm
    have ej (j : ℕ) (hj : j < tasks.length) :
        (tasks.map Prod.snd).getD j [] = (tasks.get ⟨j, hj⟩).2 := by
      rw [List.getD_eq_getElem _ _ (by simpa using hj : j < (tasks.map Prod.snd).length)]
      simp
    have hm' : ∃ k ∈ (tasks.get ⟨a, ha⟩).2, k ∈ (tasks.get ⟨b, hb⟩).2 := by
      rw [← ej a ha, ← ej b hb]
      exact hm
    have := hdis ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (Fin.val_eq_of_eq h)) hm'
    rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getD_eq_getElem _ _ (by simpa using hb)]
    simpa [List.getElem_ofFn] using this
  unfold check
  exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2
    ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨e₁, e₂⟩, e₃⟩, e₄⟩, e₅⟩, e₆⟩

/-! ### The check on raw bit strings -/

/-- A raw task `t = (l, procs)` passes: `0 < l`, and `procs` is a nonempty list without
repetitions of numbers below `3`, the value of `[true, true]`. -/
private def taskR (_c t : List Bool) : Bool :=
  decide (decodeNat [] < decodeNat (firstFrame t)) && frameLt [] (afterFrame t) &&
    countCheck false (normalizeFrames (afterFrame t)) [true, true] &&
    allF (fun c k => decide (decodeNat k < decodeNat c)) [true, true] (afterFrame t)

/-- A raw task `t = (l, procs)` against its raw run `r = (s, f)`: `l + s = f` and `f ≤ K`, where
`Kb` holds `K`. -/
private def runR (Kb t r : List Bool) : Bool :=
  sumAddEq (delimit (normalizeNat (firstFrame t))) (firstFrame r) (afterFrame r) &&
    !decide (decodeNat Kb < decodeNat (afterFrame r))

/-- The check on a raw instance `x = (T, K)` and a raw certificate `w = (R, N, I)`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF taskR [] (firstFrame x) && decide (decodeNat [] < decodeNat (afterFrame x)) &&
    frameCountEq (firstFrame (afterFrame w)) (firstFrame x) &&
    all2 runR (afterFrame x) (firstFrame x) (firstFrame w) &&
    indexR (firstFrame (afterFrame w)) (afterFrame (afterFrame w)) &&
    clashFreeR afterFrame (firstFrame x) (firstFrame w) (afterFrame (afterFrame w))

private theorem taskR_eq {t : List Bool} {τ : ℕ × List ℕ} (ht : bitDecode t = some τ) :
    taskR [] t = taskOk τ := by
  obtain ⟨l, ps⟩ := τ
  obtain ⟨hl, hps⟩ := decode_pair_fields ht
  rw [taskR, taskOk, decodeNat_eq_of_bitDecode hl, frameLt_decode hps,
    countCheck_normalizeFrames hps,
    allF_decode hps (Q := fun k => decide (k < 3)) fun b k hb => by
      rw [decodeNat_eq_of_bitDecode hb]
      rfl,
    (decodeNat_eq_zero_iff []).2 rfl]

private theorem runR_eq {Kb t r : List Bool} {K : ℕ} {τ : ℕ × List ℕ} {ρ : ℕ × ℕ}
    (hK : bitDecode Kb = some K) (ht : bitDecode t = some τ) (hr : bitDecode r = some ρ) :
    runR Kb t r = (decide ([τ.1].sum + ρ.1 = ρ.2) && !decide (K < ρ.2)) := by
  have el := decodeNat_eq_of_bitDecode (decode_pair_fields ht).1
  have es := decodeNat_eq_of_bitDecode (decode_pair_fields hr).1
  have ef := decodeNat_eq_of_bitDecode (decode_pair_fields hr).2
  simp only [runR, delimit_normalizeNat_eq_bitEncode, sumAddEq_eq, el, es, ef,
    decodeNat_eq_of_bitDecode hK]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : ThreeDedicatedProcessorSchedulingInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨tasks, K⟩ := i
  obtain ⟨runs, N, idx⟩ := c
  obtain ⟨hT, hK⟩ := decode_pair_fields hx
  obtain ⟨hR, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hN, hI⟩ := decode_pair_fields hw₁
  rw [checkRaw, check, allF_decode hT (Q := taskOk) fun b τ hb => taskR_eq hb,
    decodeNat_eq_of_bitDecode hK, (decodeNat_eq_zero_iff []).2 rfl, frameCountEq_decode hT,
    decodeNat_eq_of_bitDecode hN,
    all2_decode hT hR (Q := fun τ ρ => decide ([τ.1].sum + ρ.1 = ρ.2) && !decide (K < ρ.2))
      fun _ _ _ _ h₁ h₂ => runR_eq hK h₁ h₂,
    indexR_eq hN hI,
    clashFreeR_eq (procs := Prod.snd) (fun b τ hb => (decode_pair_fields hb).2) rfl hT hR hI]

/-! ### The raw check is polynomial-time -/

private theorem isPolyTime_taskR : IsPolyTime fun s => taskR (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hp : IsPolyTime fun s => afterFrame (afterFrame s) := hA.comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatLt (polyConst []) (hA.comp hF)) (polyFrameLt (polyConst []) hp))
    ((polyPair (hp.comp isPolyTime_normalizeFrames) (polyConst [true, true])).comp
      (isPolyTime_countCheck false)))
    (polyAllF (polyNatLt hA hF) (polyConst [true, true]) hp)

private theorem isPolyTime_runR :
    IsPolyTime fun s => runR (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  exact combine Bool.and
    (isPolyTime_sumAddEq ((((hA.comp hF).comp hF).comp hn).comp polyDelimit)
      ((hA.comp hA).comp hF) ((hA.comp hA).comp hA))
    (polyNotB (polyNatLt hF ((hA.comp hA).comp hA)))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hT : IsPolyTime fun s => firstFrame (X s) := hX.comp hF
  have hK : IsPolyTime fun s => afterFrame (X s) := hX.comp hA
  have hR : IsPolyTime fun s => firstFrame (W s) := hW.comp hF
  have hN : IsPolyTime fun s => firstFrame (afterFrame (W s)) := (hW.comp hA).comp hF
  have hI : IsPolyTime fun s => afterFrame (afterFrame (W s)) := (hW.comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyAllF isPolyTime_taskR (polyConst []) hT)
      (polyNatLt (polyConst []) hK)) (polyFrameCountEq hN hT))
    (polyAll2 isPolyTime_runR hK hT hR)) (isPolyTime_indexR hN hI))
    (isPolyTime_clashFreeR hA hT hR hI)

/-! ### The certificate is short -/

/-- **The certificate is short.** On an encoding `x` of an instance, the certificate of start
times within the bound has at most `40 (|x| + 1)²` bits. -/
private theorem length_certOf_le {x : List Bool} {i : ThreeDedicatedProcessorSchedulingInstance}
    (hx : bitDecode x = some i) {s : Fin i.1.length → ℕ} (hK : ∀ j, s j + (i.1.get j).1 ≤ i.2) :
    (bitEncode (certOf i s)).length ≤ 40 * (x.length + 1) ^ 2 := by
  obtain ⟨tasks, K⟩ := i
  obtain ⟨Tp, Kp, rfl, hTp, hKp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  generalize hX : (delimit Tp ++ Kp).length = X
  have hlen : Tp.length + Kp.length + 1 ≤ X := by
    rw [← hX]
    simp only [List.length_append, length_delimit]
    omega
  have hn : tasks.length ≤ X := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hTp
    omega
  have hKs : K.size ≤ X := by
    have := size_decodeNat_le Kp
    rw [decodeNat_eq_of_bitDecode hKp] at this
    omega
  have hsmall (v : ℕ) (hv : v ≤ X) : v.size ≤ X := by
    have h₁ := Cslib.Complexity.Karp.EmitSS.encodeNat_length_le v
    rw [BinaryNatEncoding.length_encodeNat] at h₁
    omega
  have hle (v : ℕ) (hv : v ≤ K) : v.size ≤ X := (Nat.size_le_size hv).trans hKs
  set Y := X + 1 with hY
  have hruns : (bitEncode (List.ofFn fun j => (s j, s j + (tasks.get j).1))).length ≤
      Y * (2 * (4 * Y + 1) + 1) := by
    refine (length_bitEncode_list_le _ (4 * Y + 1) fun p hp => ?_).trans
      (Nat.mul_le_mul_right _ (by simp only [List.length_ofFn]; omega))
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
    have h₁ := BinaryNatEncoding.bitEncode_pair_nat_length_le (s j, s j + (tasks.get j).1)
    have h₂ := hle (s j) (by have := hK j; omega)
    have h₃ := hle (s j + (tasks.get j).1) (hK j)
    simp only at h₁
    omega
  have hidx : (bitEncode (List.range tasks.length)).length ≤ Y * (2 * Y + 1) := by
    refine (Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ Y
      fun v hv => ?_).trans (Nat.mul_le_mul_right _ (by simp only [List.length_range]; omega))
    have := hsmall v (by have := List.mem_range.1 hv; omega)
    omega
  have hN : (bitEncode tasks.length).length ≤ Y := by
    rw [BinaryNatEncoding.length_bitEncode]
    have := hsmall _ hn
    omega
  have hY1 : 1 ≤ Y := by omega
  simp only [certOf, length_bitEncode_pair]
  nlinarith [hruns, hidx, hN, hY1]

/-- **3-DEDICATED PROCESSOR SCHEDULING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem threeDedicatedProcessorScheduling_mem_NP :
    threeDedicatedProcessorSchedulingDec ∈ Cslib.Complexity.NP := by
  classical
  have hNN : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hL : PolyDecodable (List ℕ) := polyDecodable_list polyDecodable_nat
  have hinst : PolyDecodable ThreeDedicatedProcessorSchedulingInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat hL))
      polyDecodable_nat
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list hNN) (polyDecodable_prod polyDecodable_nat hL)
  refine mem_NP_of_check
    (P := fun i => WellFormed i ∧ ThreeDedicatedProcessorSchedulingFeasible i) (fun x => ?_)
    checkRaw_eq hinst hcert polyCheckRaw (Polynomial.C 40 * (Polynomial.X + 1) ^ 2)
    (fun _ _ h => check_sound h) ?_
  · cases hx : bitDecode (α := ThreeDedicatedProcessorSchedulingInstance) x <;>
      simp [threeDedicatedProcessorSchedulingDec, hx]
  · rintro x i hx ⟨hw, s, hK, hdis⟩
    exact ⟨certOf i s, check_complete hw hK hdis, by simpa using length_certOf_le hx hK⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeDedicatedProcessorScheduling
