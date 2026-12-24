/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopMeanFlowTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.FlowShopScheduling.Membership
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
import CSLibExt.Computability.Complexity.SSVerifierSum

/-!
# TWO-PROCESSOR FLOW-SHOP MEAN FLOW TIME belongs to NP

A certificate is a pair `(S, s)`: one row `[σ₀(j), σ₁(j)]` of start times per job `j`, in the
format of the schedules of FLOW-SHOP SCHEDULING, and a slack `s`. The check `accepts` asks:

* that the schedule passes the public verifier of FLOW-SHOP SCHEDULING with the bound `K` as its
  deadline (`FlowShopScheduling.Verification.outerD`): `0 < m`, `0 < K`, every job and every row
  has `m` entries, every task ends by `K`, each job's tasks run in processor order, and the tasks
  of two jobs do not overlap on a processor;
* that `m = 2`;
* that the start times on each processor are pairwise distinct;
* that the completion times on processor `1` add up to `K - s`: the start times there plus the
  lengths of the jobs' second tasks plus `s` make `K`.

The sum bound puts every completion time on processor `1` below `K`, and the processor order puts
every completion time on processor `0` below those, so the feasible schedules pass the deadline
`K` (`accepts_complete`); a passing certificate gives a feasible schedule (`accepts_sound`).

The raw check `acceptsRaw` runs the verifier `FlowShopScheduling.Verification.check` of
`CSLibExt.Complexity.NPComplete.FlowShopScheduling.Membership` on the instance and the schedule,
reads the two columns of a table of rows with the frame map of `firstFrame` and `afterFrame`
(`firstEntries`, `afterEntries`), tests the columns for repeated entries with the
frame-multiplicity test `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` after
normalizing them, and adds with the SUBSET-SUM verifier.

The helpers copied from other modules, in the first section, come from these modules:

* `normalizeStep`, `normalizeFinish`, `scan_normalizeStep`, `scan_normalize` and
  `countCheck_flatten_delimit` are the private `natStep`, `natFinish`, `scan_nat_aux`, `scan_nat`
  and `countCheck_frames` of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, renamed;
  `normalizeFrames`, its two equations and `countCheck_normalizeFrames` are adapted from its
  `canonRows` and `canon_iff`, and `sumAddEq` with its two lemmas from its `guard`, `guard_iff`
  and `polyGuard`;
* the decoding and polynomial-time frame of the verifier (`verifier`, its three decoding lemmas,
  `isPolyTime_verifier`, `mem_NP_of_check`) and `size_decodeNat_le` are adapted from the private
  declarations of `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`;
* `length_bitEncode_list_le` is the private `list_encode_le` of
  `CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Certificate`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMeanFlowTime

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open FlowShopScheduling (FlowShopSchedulingInstance len)

/-! ### Helpers copied from other modules -/

-- From `ConjunctiveBooleanQueryMemNP` (`size_decodeNat_le`).
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- From `KAnonymityMemNP` (`bitDecode_list_iff`), with the private `blocks_of_decode` of
-- `Cslib.Complexity.PolynomialEncoding.FrameLoop` inlined.
private theorem bitDecode_list_iff {α : Type} [BitstringEncoding α] (x : List Bool) (l : List α) :
    bitDecode x = some l ↔ ∃ bs : List (List Bool),
      x = (bs.map delimit).flatten ∧ List.Forall₂ (fun b a => bitDecode b = some a) bs l := by
  constructor
  · intro h
    have h' : (undelimitBlocks x).bind (List.mapM bitDecode) = some l := h
    obtain ⟨bs, hb, hf⟩ := Option.bind_eq_some_iff.1 h'
    exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
      List.mapM_eq_some_iff_forall₂.1 hf⟩
  · rintro ⟨bs, rfl, hf⟩
    change (undelimitBlocks _).bind (List.mapM bitDecode) = some l
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    exact List.mapM_eq_some_iff_forall₂.mpr hf

-- From `KAnonymityMemNP` (`natStep`).
private def normalizeStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

-- From `KAnonymityMemNP` (`natFinish`).
private def normalizeFinish (q : Option Bool) : List Bool :=
  if q = some false then [true] else []

-- From `KAnonymityMemNP` (`scan_nat_aux`).
private theorem scan_normalizeStep (p : List Bool) (q : Option Bool) :
    scan normalizeStep normalizeFinish q p = p ++ normalizeFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, normalizeStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

-- From `KAnonymityMemNP` (`scan_nat`).
private theorem scan_normalize (p : List Bool) :
    scan normalizeStep normalizeFinish none p = normalizeNat p := by
  rw [scan_normalizeStep, normalizeNat]
  cases h : p.getLast? with
  | none => simp [normalizeFinish]
  | some b => cases b <;> simp [normalizeFinish]

-- The one-level form of `canonRows` of `KAnonymityMemNP`.
private def normalizeFrames : List Bool → List Bool := frameMap normalizeStep normalizeFinish none

-- Adapted from `KAnonymityMemNP` (`polyMap2`).
private theorem isPolyTime_normalizeFrames : IsPolyTime normalizeFrames := polyFrameMap _ _ _

-- Adapted from `KAnonymityMemNP` (`map2_enc2`).
private theorem normalizeFrames_flatten_delimit (ps : List (List Bool)) :
    normalizeFrames (ps.map delimit).flatten = (ps.map fun p => delimit (normalizeNat p)).flatten :=
  by rw [normalizeFrames, frameMap_frames]; simp only [scan_normalize]

-- Adapted from `KAnonymityMemNP` (`canon_iff`).
private theorem normalizeFrames_eq_bitEncode {R : List Bool} {as : List ℕ}
    (h : bitDecode R = some as) : normalizeFrames R = bitEncode as := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs,
    normalizeFrames_flatten_delimit, Cslib.Complexity.PolynomialEncoding.encode_decoded_nat_blocks]

-- From `KAnonymityMemNP` (`countCheck_frames`).
private theorem countCheck_flatten_delimit (dir : Bool) (L : List (List Bool)) (u : List Bool) :
    countCheck dir (L.map delimit).flatten u =
      L.all fun s => decide (u.length ≤ L.count s) == dir := by
  simp [countCheck, undelimitBlocks_flatten_delimit]

-- Adapted from `KAnonymityMemNP` (`canon_iff`).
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

-- Adapted from `KAnonymityMemNP` (`guard`).
private def sumAddEq (items slack target : List Bool) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck
    (delimit (normalizeNat target) ++ (items ++ delimit (normalizeNat slack)))
    (items.map (fun _ => true) ++ [true])

-- Adapted from `KAnonymityMemNP` (`guard_iff`).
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

-- Adapted from `KAnonymityMemNP` (`polyGuard`).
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

-- From `PermutationConsensusBlockMedian/Internal/Certificate` (`list_encode_le`).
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

-- Adapted from `ConjunctiveBooleanQueryMemNP` (`verify`).
private def verifier (α β : Type) [BitstringEncoding α] [BitstringEncoding β]
    (R : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := α) q.1).isSome && (bitDecode (α := β) q.2).isSome && R q.1 q.2

-- Adapted from `ConjunctiveBooleanQueryMemNP` (`verify_of_decode`).
private theorem verifier_of_decode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (R : List Bool → List Bool → Bool) {x w : List Bool} {i : α} {c : β}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verifier α β R (x, w) = R x w := by
  simp [verifier, hx, hw]

-- Adapted from `ConjunctiveBooleanQueryMemNP` (`verify_of_decode_none_left`).
private theorem verifier_of_decode_none_left {α : Type} (β : Type) [BitstringEncoding α]
    [BitstringEncoding β] (R : List Bool → List Bool → Bool) {x : List Bool}
    (hx : bitDecode (α := α) x = none) (w : List Bool) : verifier α β R (x, w) = false := by
  simp [verifier, hx]

-- Adapted from `ConjunctiveBooleanQueryMemNP` (`verify_of_decode_none_right`).
private theorem verifier_of_decode_none_right (α : Type) {β : Type} [BitstringEncoding α]
    [BitstringEncoding β] (R : List Bool → List Bool → Bool) {w : List Bool}
    (hw : bitDecode (α := β) w = none) (x : List Bool) : verifier α β R (x, w) = false := by
  simp [verifier, hw]

-- Adapted from `ConjunctiveBooleanQueryMemNP` (`polyVerify`).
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

-- Adapted from the proof of `conjunctiveBooleanQuery_mem_NP` (`ConjunctiveBooleanQueryMemNP`).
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

/-! ### The columns of a raw table -/

/-- The first frame of every frame: on `δ(r₁) ⋯ δ(rₙ)` it gives `δ(first r₁) ⋯ δ(first rₙ)`, with
the step map of `firstFrame`. -/
private def firstEntries : List Bool → List Bool :=
  frameMap (fun q b => match q with
    | none => (none, [])
    | some false => (if b then some true else none, [])
    | some true => (some false, [b])) (fun _ => []) (some false)

/-- What follows the first frame of every frame: on `δ(r₁) ⋯ δ(rₙ)` it gives
`δ(after r₁) ⋯ δ(after rₙ)`, with the step map of `afterFrame`. -/
private def afterEntries : List Bool → List Bool :=
  frameMap (fun q b => match q with
    | none => (none, [b])
    | some false => (if b then some true else none, [])
    | some true => (some false, [])) (fun _ => []) (some false)

private theorem firstEntries_flatten (rs : List (List Bool)) :
    firstEntries (rs.map delimit).flatten = ((rs.map firstFrame).map delimit).flatten := by
  rw [firstEntries, frameMap_frames, List.map_map]
  rfl

private theorem afterEntries_flatten (rs : List (List Bool)) :
    afterEntries (rs.map delimit).flatten = ((rs.map afterFrame).map delimit).flatten := by
  rw [afterEntries, frameMap_frames, List.map_map]
  rfl

private theorem firstFrame_flatten (cs : List (List Bool)) :
    firstFrame (cs.map delimit).flatten = cs.headD [] := by
  cases cs <;> simp

private theorem afterFrame_flatten (cs : List (List Bool)) :
    afterFrame (cs.map delimit).flatten = (cs.tail.map delimit).flatten := by
  cases cs <;> simp

/-- A bit string that decodes to a list `l` of numbers is the concatenation of the frames of
payloads whose values are the entries of `l`. -/
private theorem frames_of_decode {r : List Bool} {l : List ℕ} (h : bitDecode r = some l) :
    ∃ cs : List (List Bool), r = (cs.map delimit).flatten ∧ l = cs.map decodeNat := by
  obtain ⟨cs, rfl, hf⟩ := (bitDecode_list_iff r l).1 h
  refine ⟨cs, rfl, ?_⟩
  clear h
  induction hf with
  | nil => rfl
  | cons hb _ ih => rw [List.map_cons, ← ih, Option.some.inj hb]

private theorem decodeNat_firstFrame {r : List Bool} {l : List ℕ} (h : bitDecode r = some l) :
    decodeNat (firstFrame r) = l.getD 0 0 := by
  obtain ⟨cs, rfl, rfl⟩ := frames_of_decode h
  rw [firstFrame_flatten]
  cases cs with
  | nil => simpa using (decodeNat_eq_zero_iff []).2 rfl
  | cons c cs => rfl

private theorem decodeNat_firstFrame_afterFrame {r : List Bool} {l : List ℕ}
    (h : bitDecode r = some l) : decodeNat (firstFrame (afterFrame r)) = l.getD 1 0 := by
  obtain ⟨cs, rfl, rfl⟩ := frames_of_decode h
  rw [afterFrame_flatten, firstFrame_flatten]
  rcases cs with _ | ⟨c, _ | ⟨d, cs⟩⟩
  · simpa using (decodeNat_eq_zero_iff []).2 rfl
  · simpa using (decodeNat_eq_zero_iff []).2 rfl
  · rfl

/-- The first column of a table: the first entries of its rows, `0` for an empty row. -/
private theorem bitDecode_firstEntries {r : List Bool} {S : List (List ℕ)}
    (h : bitDecode r = some S) : bitDecode (firstEntries r) = some (S.map (·.getD 0 0)) := by
  obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff r S).1 h
  clear h
  rw [firstEntries_flatten, Cslib.Complexity.PolynomialEncoding.decode_list_nat,
    undelimitBlocks_flatten_delimit, Option.map_some, List.map_map]
  congr 1
  induction hf with
  | nil => rfl
  | cons hb _ ih =>
    rw [List.map_cons, List.map_cons, ih, Function.comp_apply, decodeNat_firstFrame hb]

/-- The second column of a table: the second entries of its rows, `0` for a shorter row. -/
private theorem bitDecode_secondEntries {r : List Bool} {S : List (List ℕ)}
    (h : bitDecode r = some S) :
    bitDecode (firstEntries (afterEntries r)) = some (S.map (·.getD 1 0)) := by
  obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff r S).1 h
  clear h
  rw [afterEntries_flatten, firstEntries_flatten,
    Cslib.Complexity.PolynomialEncoding.decode_list_nat, undelimitBlocks_flatten_delimit,
    Option.map_some, List.map_map, List.map_map]
  congr 1
  induction hf with
  | nil => rfl
  | cons hb _ ih =>
    rw [List.map_cons, List.map_cons, ih, Function.comp_apply, Function.comp_apply,
      decodeNat_firstFrame_afterFrame hb]

/-- A sum over the jobs of an entry of each row is the sum of that column. -/
private theorem sum_fin_getD (L : List (List ℕ)) (p : ℕ) {n : ℕ} (hn : L.length = n) :
    ∑ j : Fin n, (L.getD j []).getD p 0 = (L.map (·.getD p 0)).sum := by
  subst hn
  induction L with
  | nil => simp
  | cons a L ih =>
    change ∑ j : Fin (L.length + 1), ((a :: L).getD j []).getD p 0 = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ, ih,
      List.map_cons, List.sum_cons]

/-! ### The check on decoded instances -/

/-- The certificate: the start times `[σ₀(j), σ₁(j)]` of every job `j`, and the slack of the
bound. -/
private abbrev Certificate := List (List ℕ) × ℕ

/-- The check: the schedule meets the deadline `K` in FLOW-SHOP SCHEDULING, `m = 2`, the start
times on each processor are distinct, and the completion times on processor `1` add up to `K`
minus the slack. -/
private def accepts (i : FlowShopSchedulingInstance) (c : Certificate) : Bool :=
  decide (0 < i.1) && decide (0 < i.2.2) &&
    FlowShopScheduling.Verification.outerD i.1 i.2.2 i.2.1 c.1 && decide (i.1 = 2) &&
    decide (c.1.map (·.getD 0 0)).Nodup && decide (c.1.map (·.getD 1 0)).Nodup &&
    decide ((c.1.map (·.getD 1 0) ++ i.2.1.map (·.getD 1 0)).sum + c.2 = i.2.2)

/-- A passing certificate gives a well-formed instance with a feasible schedule. -/
private theorem accepts_sound {i : FlowShopSchedulingInstance} {c : Certificate}
    (h : accepts i c = true) : WellFormed i ∧ TwoProcessorFlowShopMeanFlowTimeFeasible i := by
  obtain ⟨m, jobs, K⟩ := i
  obtain ⟨S, s⟩ := c
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hm, hK⟩, ho⟩, h2⟩, hnd0⟩, hnd1⟩, hsum⟩ := h
  subst h2
  rw [FlowShopScheduling.Verification.outerD_iff] at ho
  obtain ⟨hlen, hloc, hpair⟩ := ho
  have hloc' := fun j hj =>
    (FlowShopScheduling.Verification.localD_iff K none _ _ 2).1 (hloc j hj)
  have hjob : ∀ j < jobs.length, (jobs.getD j []).length = 2 := fun j hj => (hloc' j hj).1
  have hwf : WellFormed (2, jobs, K) := by
    refine ⟨⟨hm, fun job hj => ?_, hK⟩, rfl⟩
    obtain ⟨j, hj', rfl⟩ := List.mem_iff_getElem.mp hj
    have := hjob j hj'
    rwa [List.getD_eq_getElem _ _ hj'] at this
  refine ⟨hwf, fun p j => (S.getD j []).getD p 0, ?_, ?_, ?_, ?_⟩
  · intro p j k hjk
    have hj : j.1 < S.length := by rw [hlen]; exact j.isLt
    have hk : k.1 < S.length := by rw [hlen]; exact k.isLt
    simp only [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at hjk
    apply Fin.ext
    have hnd : (S.map (·.getD p.1 0)).Nodup := by
      rcases p with ⟨_ | _ | p, hp⟩
      · exact hnd0
      · exact hnd1
      · omega
    exact (List.Nodup.getElem_inj_iff hnd (hi := by simpa using hj) (hj := by simpa using hk)).1
      (by simpa using hjk)
  · intro p j k hjk
    have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hp : p.1 < (jobs.getD j []).length := by rw [hjob j j.isLt]; exact p.isLt
      exact ((FlowShopScheduling.Verification.pairD_iff _ _ _ _).1
        (hpair j k hlt k.isLt)).2.2.2 p hp
    · have hp : p.1 < (jobs.getD k []).length := by rw [hjob k k.isLt]; exact p.isLt
      exact (((FlowShopScheduling.Verification.pairD_iff _ _ _ _).1
        (hpair k j hgt j.isLt)).2.2.2 p hp).symm
  · intro p hp j
    exact (hloc' j j.isLt).2.2.2.1 p hp
  · intro p hp
    have hp1 : p.1 = 1 := by simpa using hp
    change ∑ j : Fin jobs.length, ((S.getD j []).getD p.1 0 + (jobs.getD j []).getD p.1 0) ≤ K
    rw [Finset.sum_add_distrib, hp1, sum_fin_getD S 1 hlen, sum_fin_getD jobs 1 rfl]
    rw [List.sum_append] at hsum
    omega

/-! ### Completeness -/

/-- A well-formed instance with a feasible schedule passes the certificate of its start times and
of the slack of its bound, which has at most `20 (|x| + 1)²` bits on an encoding `x`. -/
private theorem accepts_complete {x : List Bool} {i : FlowShopSchedulingInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : TwoProcessorFlowShopMeanFlowTimeFeasible i) :
    ∃ c : Certificate, accepts i c = true ∧ (bitEncode c).length ≤ 20 * (x.length + 1) ^ 2 := by
  obtain ⟨m, jobs, K⟩ := i
  obtain ⟨⟨hm, hjobs, hK⟩, h2⟩ := hw
  change m = 2 at h2
  subst h2
  obtain ⟨σ, hinj, hsep, hflow, hsum⟩ := hf
  have hsum1 := hsum 1 rfl
  -- The schedule rows and their entries.
  set S : List (List ℕ) := List.ofFn fun j : Fin jobs.length => [σ 0 j, σ 1 j] with hS
  have hSlen : S.length = jobs.length := List.length_ofFn
  have hrow : ∀ j : Fin jobs.length, S.getD j [] = [σ 0 j, σ 1 j] := by
    intro j
    rw [List.getD_eq_getElem _ _ (by rw [hSlen]; exact j.isLt)]
    simp [hS]
  have hσ : ∀ (p : Fin 2) (j : Fin jobs.length), (S.getD j []).getD p 0 = σ p j := by
    intro p j
    rw [hrow j]
    fin_cases p <;> rfl
  have hjob : ∀ j < jobs.length, (jobs.getD j []).length = 2 := fun j hj => by
    rw [List.getD_eq_getElem _ _ hj]
    exact hjobs _ (List.getElem_mem hj)
  -- Every task ends by `K`.
  have hdl1 : ∀ j, σ 1 j + len (2, jobs, K) 1 j ≤ K := fun j =>
    le_trans (Finset.single_le_sum (f := fun j => σ 1 j + len (2, jobs, K) 1 j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) hsum1
  have hdl : ∀ (p : Fin 2) j, σ p j + len (2, jobs, K) p j ≤ K := by
    intro p j
    rcases p with ⟨_ | _ | p, hp⟩
    · have h01 := hflow ⟨0, by simp⟩ (by simp) j
      exact le_trans (le_trans h01 (Nat.le_add_right _ _)) (hdl1 j)
    · exact hdl1 j
    · simp at hp
  -- The column sums.
  have hcol : (S.map (·.getD 1 0)).sum + (jobs.map (·.getD 1 0)).sum ≤ K := by
    rw [← sum_fin_getD S 1 hSlen, ← sum_fin_getD jobs 1 rfl, ← Finset.sum_add_distrib]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hsum1
    rw [hrow j]
    rfl
  refine ⟨(S, K - (S.map (·.getD 1 0) ++ jobs.map (·.getD 1 0)).sum), ?_, ?_⟩
  · simp only [accepts, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨hm, hK⟩, ?_⟩, trivial⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [FlowShopScheduling.Verification.outerD_iff]
      refine ⟨hSlen, fun j hj => ?_, fun j k hjk hk => ?_⟩
      · rw [FlowShopScheduling.Verification.localD_iff]
        have hS2 : (S.getD j []).length = 2 := by rw [hrow ⟨j, hj⟩]; rfl
        refine ⟨hjob j hj, hS2, fun p hp => ?_, fun p hp => ?_, fun v hv => by cases hv⟩
        · have := hdl ⟨p, hp⟩ ⟨j, hj⟩
          rw [← hσ ⟨p, hp⟩ ⟨j, hj⟩] at this
          exact this
        · have hp0 : p = 0 := by omega
          subst hp0
          have := hflow ⟨0, by simp⟩ (by simp) ⟨j, hj⟩
          rw [show S.getD j [] = [σ 0 ⟨j, hj⟩, σ 1 ⟨j, hj⟩] from hrow ⟨j, hj⟩]
          exact this
      · have hjl : j < jobs.length := by omega
        rw [FlowShopScheduling.Verification.pairD_iff]
        have hSj : (S.getD j []).length = 2 := by rw [hrow ⟨j, hjl⟩]; rfl
        have hSk : (S.getD k []).length = 2 := by rw [hrow ⟨k, hk⟩]; rfl
        refine ⟨by rw [hSj, hjob j hjl], by rw [hjob k hk, hjob j hjl],
          by rw [hSk, hjob j hjl], fun p hp => ?_⟩
        rw [hjob j hjl] at hp
        have hne : (⟨j, hjl⟩ : Fin jobs.length) ≠ ⟨k, hk⟩ := fun h => by
          simp only [Fin.mk.injEq] at h
          omega
        have := hsep ⟨p, hp⟩ ⟨j, hjl⟩ ⟨k, hk⟩ hne
        rw [← hσ ⟨p, hp⟩ ⟨j, hjl⟩, ← hσ ⟨p, hp⟩ ⟨k, hk⟩] at this
        exact this
    · have : S.map (·.getD 0 0) = List.ofFn (σ 0) := by
        rw [hS, List.map_ofFn]
        rfl
      rw [this]
      exact List.nodup_ofFn.2 (hinj 0)
    · have : S.map (·.getD 1 0) = List.ofFn (σ 1) := by
        rw [hS, List.map_ofFn]
        rfl
      rw [this]
      exact List.nodup_ofFn.2 (hinj 1)
    · rw [List.sum_append]
      omega
  · -- The size of the certificate.
    have hxi := hx
    obtain ⟨-, hrest⟩ := decode_pair_fields hx
    obtain ⟨-, hKx⟩ := decode_pair_fields hrest
    have hKval : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hKx
    have hKsize : K.size ≤ x.length + 1 := by
      have h1 := size_decodeNat_le (afterFrame (afterFrame x))
      have h2 := length_afterFrame_le (afterFrame x)
      have h3 := length_afterFrame_le x
      rw [hKval] at h1
      omega
    have hn : jobs.length ≤ x.length :=
      Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hxi
    have hrowlen : ∀ row ∈ S, (bitEncode row).length ≤ 2 * (2 * (x.length + 1) + 1) := by
      intro row hr
      rw [hS] at hr
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      have hb := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le [σ 0 j, σ 1 j]
        (x.length + 1) (by
          intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact le_trans (Nat.size_le_size (by have := hdl 0 j; omega)) hKsize
          · exact le_trans (Nat.size_le_size (by have := hdl 1 j; omega)) hKsize)
      simpa using hb
    have hSb := length_bitEncode_list_le S _ hrowlen
    have hslack : (bitEncode (K - (S.map (·.getD 1 0) ++ jobs.map (·.getD 1 0)).sum)).length ≤
        x.length + 1 := by
      rw [BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.length_encodeNat]
      exact le_trans (Nat.size_le_size (Nat.sub_le _ _)) hKsize
    change (delimit (bitEncode S) ++ bitEncode _).length ≤ _
    rw [List.length_append, length_delimit]
    rw [hSlen] at hSb
    have hmul : jobs.length * (2 * (2 * (2 * (x.length + 1) + 1)) + 1) ≤
        x.length * (2 * (2 * (2 * (x.length + 1) + 1)) + 1) := Nat.mul_le_mul_right _ hn
    nlinarith

/-! ### The check on raw bit strings -/

/-- The check on raw bit strings: the verifier of FLOW-SHOP SCHEDULING on the instance and the
schedule, `m = 2`, no repeated entry in either normalized column of the schedule, and the
SUBSET-SUM test of the second column of the schedule, the second column of the jobs and the
slack against the bound. -/
private def acceptsRaw (x w : List Bool) : Bool :=
  FlowShopScheduling.Verification.check x (firstFrame w) &&
    decide (decodeNat (firstFrame x) = decodeNat [false, true]) &&
    countCheck false (normalizeFrames (firstEntries (firstFrame w))) [true, true] &&
    countCheck false (normalizeFrames (firstEntries (afterEntries (firstFrame w)))) [true, true] &&
    sumAddEq (normalizeFrames (firstEntries (afterEntries (firstFrame w))) ++
        normalizeFrames (firstEntries (afterEntries (firstFrame (afterFrame x)))))
      (afterFrame w) (afterFrame (afterFrame x))

/-- On components that decode, the raw check reads the decoded check. -/
private theorem acceptsRaw_eq {x w : List Bool} {i : FlowShopSchedulingInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : acceptsRaw x w = accepts i c := by
  obtain ⟨m, jobs, K⟩ := i
  obtain ⟨S, s⟩ := c
  obtain ⟨hmx, hrest⟩ := decode_pair_fields hx
  obtain ⟨hJx, hKx⟩ := decode_pair_fields hrest
  obtain ⟨hSw, hsw⟩ := decode_pair_fields hw
  have hm : decodeNat (firstFrame x) = m := Option.some.inj hmx
  have hK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hKx
  have hs : decodeNat (afterFrame w) = s := Option.some.inj hsw
  have hA : FlowShopScheduling.Verification.check x (firstFrame w) =
      (decide (0 < m) && decide (0 < K) && FlowShopScheduling.Verification.outerD m K jobs S) := by
    rw [Bool.eq_iff_iff, FlowShopScheduling.Verification.check_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨m', jobs', D', S', hx', hS', hm', hD', ho⟩
      rw [hx] at hx'
      simp only [Option.some.injEq, Prod.mk.injEq] at hx'
      obtain ⟨rfl, rfl, rfl⟩ := hx'
      obtain rfl : S' = S := Option.some.inj (hS'.symm.trans hSw)
      exact ⟨⟨hm', hD'⟩, ho⟩
    · rintro ⟨⟨hm', hD'⟩, ho⟩
      exact ⟨m, jobs, K, S, hx, hSw, hm', hD', ho⟩
  have hB : decide (decodeNat (firstFrame x) = decodeNat [false, true]) = decide (m = 2) := by
    have h2 : decodeNat [false, true] = 2 := by decide
    rw [hm, h2]
  have hC := countCheck_normalizeFrames (bitDecode_firstEntries hSw)
  have hD := countCheck_normalizeFrames (bitDecode_secondEntries hSw)
  have hE : sumAddEq (normalizeFrames (firstEntries (afterEntries (firstFrame w))) ++
        normalizeFrames (firstEntries (afterEntries (firstFrame (afterFrame x)))))
      (afterFrame w) (afterFrame (afterFrame x)) =
      decide ((S.map (·.getD 1 0) ++ jobs.map (·.getD 1 0)).sum + s = K) := by
    rw [normalizeFrames_eq_bitEncode (bitDecode_secondEntries hSw),
      normalizeFrames_eq_bitEncode (bitDecode_secondEntries hJx),
      Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap (S.map (·.getD 1 0)),
      Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap (jobs.map (·.getD 1 0)),
      ← List.flatMap_append, ← Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
      sumAddEq_eq, hs, hK]
  rw [acceptsRaw, hA, hB, hC, hD, hE]
  rfl

/-- The raw check is polynomial-time on polynomial-time arguments. -/
private theorem polyAcceptsRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => acceptsRaw (X s) (W s) := by
  have hS := hW.comp polyFirstFrame
  have hJ := (hX.comp polyAfterFrame).comp polyFirstFrame
  have hfe : IsPolyTime firstEntries := polyFrameMap _ _ _
  have hae : IsPolyTime afterEntries := polyFrameMap _ _ _
  have hcol0 := (hS.comp hfe).comp isPolyTime_normalizeFrames
  have hcol1 := ((hS.comp hae).comp hfe).comp isPolyTime_normalizeFrames
  have hjob1 := ((hJ.comp hae).comp hfe).comp isPolyTime_normalizeFrames
  have h1 := (polyPair hX hS).comp FlowShopScheduling.Verification.isPolyTime_check
  have h2 := polyNatEq (hX.comp polyFirstFrame) (polyConst [false, true])
  have h3 := (polyPair hcol0 (polyConst [true, true])).comp (isPolyTime_countCheck false)
  have h4 := (polyPair hcol1 (polyConst [true, true])).comp (isPolyTime_countCheck false)
  have h5 := isPolyTime_sumAddEq (polyAppend hcol1 hjob1) (hW.comp polyAfterFrame)
    ((hX.comp polyAfterFrame).comp polyAfterFrame)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and h1 h2) h3) h4) h5

/-! ### Membership in NP -/

/-- **TWO-PROCESSOR FLOW-SHOP MEAN FLOW TIME belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
theorem twoProcessorFlowShopMeanFlowTime_mem_NP :
    twoProcessorFlowShopMeanFlowTimeDec ∈ Cslib.Complexity.NP := by
  have hrows : PolyDecodable (List (List ℕ)) :=
    polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_check (P := fun i => WellFormed i ∧ TwoProcessorFlowShopMeanFlowTimeFeasible i)
    (fun x => ?_) acceptsRaw_eq
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hrows polyDecodable_nat))
    (polyDecodable_prod hrows polyDecodable_nat) polyAcceptsRaw
    (Polynomial.C 20 * (Polynomial.X + 1) ^ 2) (fun _ _ h => accepts_sound h) ?_
  · cases hx : bitDecode (α := FlowShopSchedulingInstance) x <;>
      simp [twoProcessorFlowShopMeanFlowTimeDec, hx]
  · intro x i hx hP
    obtain ⟨c, hc, hlen⟩ := accepts_complete hx hP.1 hP.2
    exact ⟨c, hc, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMeanFlowTime
