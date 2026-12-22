/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CVRPDefs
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
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum

/-!
# CAPACITATED VEHICLE ROUTING belongs to NP

A certificate for an instance `(n, d, D, m, C, K)` lists the routes of a solution, all nonempty
and each once. For every route it carries the steps `(a, b)` from the depot `n` through the route
back to `n`, the distances `D[a][b]` of the steps, the demands of the customers and the capacity
left over; it also carries the length of every route, the number `n + 1` of rows of `D`, and the
length bound left over. The check `check i c` asks that the instance is well formed; that there
are at most `m` routes; that their customers are distinct and `n` in number, so that every customer
is served exactly once; that the steps, distances and demands of every route are those of the
instance, and that its demands with the capacity left over sum to `C`; that the length of every
route is the sum of its distances, which is its `RouteLength` (`routeLength_eq`); and that the
lengths with the bound left over sum to `K`.

* `check_sound`: the routes of a passing certificate serve every customer exactly once, within the
  capacity and the length bound.
* `check_complete`: the nonempty routes of a solution, each once, pass the check, and their
  certificate has at most `300 (|x| + 1)³` bits on an encoding `x` (`length_certOf_le`).
* `checkRaw`: the check on bit strings, read with the polynomial-time loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`. The customers are distinct when their codes,
  normalized frame by frame, pass the multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`, and the SUBSET-SUM verifier
  `Cslib.Complexity.Karp.SSVerify.ssCheck` checks the sums (`polyCheckRaw`); `checkRaw_eq` relates
  `checkRaw` to `check`.
* `cvrp_mem_NP`: CAPACITATED VEHICLE ROUTING belongs to NP.

The helpers of the section on general helpers follow private declarations of other modules.
`decodeNat_eq_of_bitDecode` and `size_decodeNat_le` are copied from the private
`decodeNat_eq_of_decode` and `size_decodeNat_le` of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP` (also in
`CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP`), and
`map_eq_of_forall_mem_zip` and `of_mem_zip_map_self` from its `map_eq_of_zip` and
`mem_zip_map_self`; `verifier`, its three decoding lemmas, `isPolyTime_verifier` and
`mem_NP_of_check` are adapted from its `verify`, its decoding lemmas, `polyVerify` and the proof of
`conjunctiveBooleanQuery_mem_NP`. `bitDecode_list_iff` is copied from the private lemma of that
name in `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, and `unframeBits_flatten_delimit`,
`normalizeStep`, `normalizeFinish`, `scan_normalizeStep`, `scan_normalize`,
`isPolyTime_normalizeFrames` and `countCheck_flatten_delimit` from its `unframeBits_frames`,
`natStep`, `natFinish`, `scan_nat_aux`, `scan_nat`, `polyMap2` and `countCheck_frames` (the two
steps of the scan are also the private `normStep` and `normFinish` of
`CSLibExt.Complexity.NPComplete.MatchingWithConflictPairsMemNP`); the sum test `sumAddEq` follows
its SUBSET-SUM guard `guard`. `length_bitEncode_list_le` follows the private `list_encode_le` of
`CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Certificate`, and
`length_bitEncode_pair` the private `length_encode_pair` of
`CSLibExt.Computability.Complexity.OracleNPCoNPSeparation` and `csp_s2_gen_pair` of
`CSLibExt.Computability.Complexity.Karp.BinaryCspCorrect`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CVRP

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

/-- The frame of a raw list of numbers at a raw index has the value of the decoded list at that
index, and `0` beyond its end. -/
private theorem decodeNat_frameAt {r : List Bool} {row : List ℕ} (hr : bitDecode r = some row)
    (j : List Bool) : decodeNat (frameAt j r) = row.getD (decodeNat j) 0 := by
  by_cases hj : decodeNat j < row.length
  · rw [decodeNat_eq_of_bitDecode (frameAt_decode hr hj), List.getD_eq_getElem _ _ hj]
  · rw [List.getD_eq_default _ _ (by omega)]
    obtain ⟨bs, hbs, hf⟩ := (bitDecode_list_iff r row).1 hr
    subst hbs
    simp only [frameAt, undelimitBlocks_flatten_delimit]
    rw [List.getD_eq_default _ _ (by rw [hf.length_eq]; omega)]
    exact (decodeNat_eq_zero_iff []).2 rfl

/-- Unframing the concatenated self-delimiting forms of bit strings gives their concatenation. -/
private theorem unframeBits_flatten_delimit (zs : List (List Bool)) :
    unframeBits (zs.map delimit).flatten = zs.flatten := by
  induction zs with
  | nil => simp [unframeBits]
  | cons z zs ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold unframeBits at ih ⊢
    rw [blocks_frame, ih]
    simp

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

private theorem map_eq_of_forall_mem_zip {X Y : Type} (f : X → Y) :
    ∀ (us : List X) (t : List Y), us.length = t.length → (∀ p ∈ us.zip t, f p.1 = p.2) →
      us.map f = t
  | [], [], _, _ => rfl
  | u :: us, e :: t, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at h
    simp [h.1, map_eq_of_forall_mem_zip f us t hl h.2]

private theorem of_mem_zip_map_self {X Y : Type} (f : X → Y) :
    ∀ (us : List X) (p : X × Y), p ∈ us.zip (us.map f) → p.1 ∈ us ∧ p.2 = f p.1
  | [], _, h => by simp at h
  | u :: us, p, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := of_mem_zip_map_self f us p h
      exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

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

/-! ### The certificate and its check -/

/-- The data of a route: its steps `(a, b)` from the depot through the route back to the depot,
the lengths `D[a][b]` of the steps, the demands of its customers, and the capacity left over. -/
private abbrev RouteData := List (ℕ × ℕ) × List ℕ × List ℕ × ℕ

/-- A certificate: the routes, the data of each route, the length of each route, the number of
rows of the distance matrix, and the length bound left over. -/
private abbrev Certificate := List (List ℕ) × List RouteData × List ℕ × ℕ × ℕ

/-- A route and its data pass when the route is nonempty with customers below `n`, its steps go
from the depot `n` through the route back to `n`, the step lengths are the distances, the demands
are those of the customers, and the demands with the capacity left over sum to `C`. -/
private def routeOk (i : CVRPInstance) (route : List ℕ) (r : RouteData) : Bool :=
  decide (0 < route.length) && route.all (fun v => decide (v < i.1)) &&
    decide (r.1.map Prod.fst = i.1 :: route) && decide (r.1.map Prod.snd = route ++ [i.1]) &&
    decide (r.1.map (fun p => (i.2.2.1.getD p.1 []).getD p.2 0) = r.2.1) &&
    decide (route.map (fun v => i.2.1.getD v 0) = r.2.2.1) &&
    decide (r.2.2.1.sum + r.2.2.2 = i.2.2.2.2.1)

/-- The check of a certificate `(R, data, lens, N, s)` against a decoded instance
`(n, d, D, m, C, K)`: `N = 1 + n` and the instance is well formed; there are at most `m` routes;
their customers are distinct and `n` in number; every route passes with its data; the length of
every route is the sum of the lengths of its steps; and the lengths with `s` sum to `K`. -/
private def check (i : CVRPInstance) (c : Certificate) : Bool :=
  decide (1 + i.1 = c.2.2.2.1) && decide (i.2.1.length = i.1) &&
    decide (i.2.2.1.length = c.2.2.2.1) &&
    i.2.2.1.all (fun row => decide (row.length = c.2.2.2.1)) &&
    !decide (i.2.2.2.1 < c.1.length) && decide c.1.flatten.Nodup &&
    decide (c.1.flatten.length = i.1) &&
    (decide (c.1.length = c.2.1.length) && (c.1.zip c.2.1).all fun p => routeOk i p.1 p.2) &&
    (decide (c.2.1.length = c.2.2.1.length) &&
      (c.2.1.zip c.2.2.1).all fun p => decide (p.1.2.1.sum = p.2)) &&
    decide (c.2.2.1.sum + c.2.2.2.2 = i.2.2.2.2.2)

/-! ### Facts about lists -/

-- A lockstep test of two lists, entry by entry.
private theorem lockstep_eq_true {α β : Type} {f : α × β → Bool} {l₁ : List α} {l₂ : List β} :
    (decide (l₁.length = l₂.length) && (l₁.zip l₂).all f) = true ↔
      ∃ h : l₁.length = l₂.length, ∀ k (hk : k < l₁.length), f (l₁[k], l₂[k]'(h ▸ hk)) = true := by
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun k hk => h _ ?_⟩
    have := List.getElem_mem (l := l₁.zip l₂) (n := k) (by simp [hk, ← hl])
    simpa [List.getElem_zip] using this
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun p hp => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    simp only [List.length_zip, lt_min_iff] at hk
    rw [List.getElem_zip]
    exact h k hk.1

-- The lockstep test of a list against the image of another.
private theorem lockstep_eq_decide_map {α β : Type} [DecidableEq β] (f : α → β) (l : List α)
    (t : List β) :
    (decide (l.length = t.length) && (l.zip t).all fun p => decide (f p.1 = p.2)) =
      decide (l.map f = t) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
    List.all_eq_true]
  constructor
  · rintro ⟨hl, h⟩
    exact map_eq_of_forall_mem_zip f l t hl fun p hp => of_decide_eq_true (h p hp)
  · rintro rfl
    exact ⟨by simp, fun p hp => decide_eq_true (of_mem_zip_map_self f l p hp).2.symm⟩

-- The consecutive pairs of a nonempty list followed by one more entry.
private theorem zip_tail_append {α : Type} :
    ∀ (l : List α) (x : α), l ≠ [] →
      l.zip (l.tail ++ [x]) = l.zip l.tail ++ [(l.getLast?.getD x, x)]
  | [], _, h => absurd rfl h
  | [a], x, _ => rfl
  | a :: b :: t, x, _ => by
    have ih := zip_tail_append (b :: t) x (by simp)
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons] at ih ⊢
    rw [ih]
    simp [List.getLast?_cons_cons]

/-- The length of a nonempty route is the sum of the distances of its steps from the depot through
the route back to the depot. -/
private theorem routeLength_eq (D : List (List ℕ)) (o : ℕ) {route : List ℕ} (h : route ≠ []) :
    RouteLength D o route =
      (((o :: route).zip (route ++ [o])).map fun p => (D.getD p.1 []).getD p.2 0).sum := by
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil h
  have hz := zip_tail_append (first :: rest) o (by simp)
  simp only [List.tail_cons] at hz
  rw [RouteLength, List.cons_append, List.zip_cons_cons, hz]
  simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.map_nil,
    List.sum_nil, List.tail_cons]
  ring

/-- A route that passes with its data is nonempty, has customers below `n` and demands at most
`C`, and its length is the sum of the lengths of its steps. -/
private theorem routeOk_props {i : CVRPInstance} {route : List ℕ} {r : RouteData}
    (h : routeOk i route r = true) :
    route ≠ [] ∧ (∀ v ∈ route, v < i.1) ∧
      (route.map fun v => i.2.1.getD v 0).sum ≤ i.2.2.2.2.1 ∧
      RouteLength i.2.2.1 i.1 route = r.2.1.sum := by
  simp only [routeOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hpos, hlt⟩, hfst⟩, hsnd⟩, hlegs⟩, hdems⟩, hcap⟩ := h
  have hne := List.ne_nil_of_length_pos hpos
  have hsteps : r.1 = (i.1 :: route).zip (route ++ [i.1]) := by
    rw [← hfst, ← hsnd, ← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
  refine ⟨hne, hlt, by rw [hdems]; omega, ?_⟩
  rw [routeLength_eq _ _ hne, ← hlegs, hsteps]

/-! ### Soundness -/

/-- **Soundness.** A passing certificate gives a well-formed instance whose customers are served by
its routes. -/
private theorem check_sound {i : CVRPInstance} {c : Certificate} (h : check i c = true) :
    WellFormed i ∧ CVRPFeasible i := by
  obtain ⟨n, d, D, m, C, K⟩ := i
  obtain ⟨R, dat, lens, N, s⟩ := c
  simp only [check] at h
  obtain ⟨h, hK⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h, hL₂⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h, hL₁⟩ := Bool.and_eq_true_iff.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt] at h hK
  obtain ⟨⟨⟨⟨⟨⟨hN, hd⟩, hD⟩, hrows⟩, hm⟩, hnd⟩, hlen⟩ := h
  obtain ⟨hRD, hRD'⟩ := lockstep_eq_true.1 hL₁
  obtain ⟨hDL, hDL'⟩ := lockstep_eq_true.1 hL₂
  have hprops (route : List ℕ) (hr : route ∈ R) :
      ∃ k, ∃ hk : k < R.length, R[k] = route ∧
        routeOk (n, d, D, m, C, K) R[k] (dat[k]'(hRD ▸ hk)) = true := by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    exact ⟨k, hk, rfl, hRD' k hk⟩
  have hlt : ∀ v ∈ R.flatten, v < n := by
    intro v hv
    obtain ⟨route, hr, hvr⟩ := List.mem_flatten.1 hv
    obtain ⟨k, hk, rfl, hok⟩ := hprops route hr
    exact (routeOk_props hok).2.1 v hvr
  have hcov : ∀ v < n, v ∈ R.flatten := by
    have hsub : R.flatten.Subperm (List.range n) :=
      hnd.subperm fun v hv => List.mem_range.2 (hlt v hv)
    have hperm := hsub.perm_of_length_le (by simp [hlen])
    intro v hv
    exact hperm.mem_iff.2 (List.mem_range.2 hv)
  refine ⟨⟨hd, by dsimp only; omega, fun row hrow => (hrows row hrow).trans (by omega)⟩, R, hm,
    fun route hr => ?_, fun v hv => ?_, fun route hr => ?_, ?_⟩
  · obtain ⟨k, hk, rfl, hok⟩ := hprops route hr
    exact ⟨(List.nodup_flatten.1 hnd).1 _ hr, (routeOk_props hok).2.1⟩
  · obtain ⟨route, hr, hvr⟩ := List.mem_flatten.1 (hcov v hv)
    refine ⟨route, hr, hvr, fun route' hr' hvr' => ?_⟩
    by_contra hne
    exact (List.nodup_flatten.1 hnd).2.forall hr' hr hne hvr' hvr
  · obtain ⟨k, hk, rfl, hok⟩ := hprops route hr
    exact (routeOk_props hok).2.2.1
  · have hmap : R.map (RouteLength D n) = lens := by
      apply List.ext_getElem (by simp [hRD, hDL])
      intro k h₁ h₂
      have hk : k < R.length := by simpa using h₁
      rw [List.getElem_map, (routeOk_props (hRD' k hk)).2.2.2]
      simpa using hDL' k (hRD ▸ hk)
    dsimp only
    rw [hmap]
    omega

/-! ### Completeness -/

/-- The steps of a route from the depot `o` through the route back to `o`. -/
private def stepsOf (o : ℕ) (route : List ℕ) : List (ℕ × ℕ) := (o :: route).zip (route ++ [o])

/-- The data of a route. -/
private def dataOf (i : CVRPInstance) (route : List ℕ) : RouteData :=
  (stepsOf i.1 route, (stepsOf i.1 route).map (fun p => (i.2.2.1.getD p.1 []).getD p.2 0),
    route.map (fun v => i.2.1.getD v 0), i.2.2.2.2.1 - (route.map fun v => i.2.1.getD v 0).sum)

/-- The certificate of a list of routes. -/
private def certOf (i : CVRPInstance) (R : List (List ℕ)) : Certificate :=
  (R, R.map (dataOf i), R.map (RouteLength i.2.2.1 i.1), 1 + i.1,
    i.2.2.2.2.2 - (R.map (RouteLength i.2.2.1 i.1)).sum)

/-- **Completeness.** A well-formed feasible instance has a passing certificate: the nonempty
routes of a solution, each once. -/
private theorem check_complete {i : CVRPInstance} (hw : WellFormed i) (hf : CVRPFeasible i) :
    ∃ R : List (List ℕ), (∀ r ∈ R, r ≠ []) ∧ R.flatten.Nodup ∧ R.flatten.length = i.1 ∧
      (∀ v ∈ R.flatten, v < i.1) ∧ check i (certOf i R) = true := by
  obtain ⟨n, d, D, m, C, K⟩ := i
  obtain ⟨hd, hD, hrows⟩ := hw
  obtain ⟨routes, hlen, hroutes, hcov, hdem, hsum⟩ := hf
  dsimp only at hd hD hrows hlen hroutes hcov hdem hsum ⊢
  set R := (routes.filter fun r => decide (r ≠ [])).dedup with hR
  have hsub : R.Sublist routes := (List.dedup_sublist _).trans List.filter_sublist
  have hmemR (r : List ℕ) : r ∈ R ↔ r ∈ routes ∧ r ≠ [] := by
    simp [hR, List.mem_dedup, List.mem_filter]
  have hlt : ∀ v ∈ R.flatten, v < n := by
    intro v hv
    obtain ⟨r, hr, hvr⟩ := List.mem_flatten.1 hv
    exact (hroutes r ((hmemR r).1 hr).1).2 v hvr
  have hnd : R.flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun r hr => (hroutes r ((hmemR r).1 hr).1).1,
      (List.nodup_dedup _).pairwise_of_forall_ne fun a ha b hb hne => ?_⟩
    intro v hva hvb
    have hv : v < n := (hroutes a ((hmemR a).1 ha).1).2 v hva
    obtain ⟨r, -, -, huniq⟩ := hcov v hv
    exact hne ((huniq a ((hmemR a).1 ha).1 hva).trans (huniq b ((hmemR b).1 hb).1 hvb).symm)
  have hflen : R.flatten.length = n := by
    have hperm : List.Perm R.flatten (List.range n) := by
      rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
      intro v
      rw [List.mem_range]
      refine ⟨hlt v, fun hv => ?_⟩
      obtain ⟨r, hr, hvr, -⟩ := hcov v hv
      exact List.mem_flatten.2 ⟨r, (hmemR r).2 ⟨hr, List.ne_nil_of_mem hvr⟩, hvr⟩
    rw [hperm.length_eq, List.length_range]
  have hRL : (R.map (RouteLength D n)).sum ≤ K :=
    ((hsub.map _).sum_le_sum fun _ _ => Nat.zero_le _).trans hsum
  refine ⟨R, fun r hr => ((hmemR r).1 hr).2, hnd, hflen, hlt, ?_⟩
  have hL₁ : (decide (R.length = (R.map (dataOf (n, d, D, m, C, K))).length) &&
      (R.zip (R.map (dataOf (n, d, D, m, C, K)))).all
        fun p => routeOk (n, d, D, m, C, K) p.1 p.2) = true := by
    rw [lockstep_eq_true]
    refine ⟨by simp, fun k hk => ?_⟩
    have hr := (hmemR _).1 (List.getElem_mem hk)
    simp only [List.getElem_map, routeOk, dataOf, stepsOf, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨List.length_pos_of_ne_nil hr.2, (hroutes _ hr.1).2⟩,
      List.map_fst_zip (by simp)⟩, List.map_snd_zip (by simp)⟩, trivial⟩, trivial⟩, ?_⟩
    have := hdem _ hr.1
    omega
  have hL₂ : (decide ((R.map (dataOf (n, d, D, m, C, K))).length =
      (R.map (RouteLength D n)).length) &&
      ((R.map (dataOf (n, d, D, m, C, K))).zip (R.map (RouteLength D n))).all
        fun p => decide (p.1.2.1.sum = p.2)) = true := by
    rw [lockstep_eq_true]
    refine ⟨by simp, fun k hk => ?_⟩
    have hk' : k < R.length := by simpa using hk
    have hr := (hmemR _).1 (List.getElem_mem hk')
    simp only [List.getElem_map, dataOf, stepsOf, decide_eq_true_eq]
    exact (routeLength_eq D n hr.2).symm
  have e₁ : decide (1 + n = 1 + n) = true := decide_eq_true rfl
  have e₂ : decide (d.length = n) = true := decide_eq_true hd
  have e₃ : decide (D.length = 1 + n) = true := decide_eq_true (by omega)
  have e₄ : D.all (fun row => decide (row.length = 1 + n)) = true :=
    List.all_eq_true.2 fun row hrow => decide_eq_true (by rw [hrows row hrow]; omega)
  have e₅ : (!decide (m < R.length)) = true := by
    simpa using hsub.length_le.trans hlen
  have e₆ : decide R.flatten.Nodup = true := decide_eq_true hnd
  have e₇ : decide (R.flatten.length = n) = true := decide_eq_true hflen
  have e₈ : decide ((R.map (RouteLength D n)).sum + (K - (R.map (RouteLength D n)).sum) = K) =
      true := decide_eq_true (by omega)
  unfold check
  exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2
    ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2
    ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨e₁, e₂⟩, e₃⟩, e₄⟩, e₅⟩, e₆⟩, e₇⟩, hL₁⟩, hL₂⟩,
    e₈⟩

/-! ### The check on raw bit strings -/

-- A step `st` whose first entry is the number `v`.
private def stepFstR (_c st v : List Bool) : Bool :=
  decide (decodeNat (firstFrame st) = decodeNat v)

-- A step `st` whose second entry is the number `v`.
private def stepSndR (_c st v : List Bool) : Bool :=
  decide (decodeNat (afterFrame st) = decodeNat v)

-- A step `st = (a, b)` against its length `leg`, where `Dr` holds the distance matrix.
private def stepLenR (Dr st leg : List Bool) : Bool :=
  decide (decodeNat (frameAt (afterFrame st) (frameAt (firstFrame st) Dr)) = decodeNat leg)

-- A customer `v` against its demand `dem`, where `dr` holds the demands.
private def demandR (dr v dem : List Bool) : Bool :=
  decide (decodeNat (frameAt v dr) = decodeNat dem)

/-- A raw route `route` against its raw data `rd`, with the raw instance `x` as context. Its
customers are below `n`, which is read from `x`. -/
private def routeR (x route rd : List Bool) : Bool :=
  let n := firstFrame x
  let d := firstFrame (afterFrame x)
  let D := firstFrame (afterFrame (afterFrame x))
  let C := firstFrame (afterFrame (afterFrame (afterFrame (afterFrame x))))
  let steps := firstFrame rd
  let legs := firstFrame (afterFrame rd)
  let dems := firstFrame (afterFrame (afterFrame rd))
  let slack := afterFrame (afterFrame (afterFrame rd))
  frameLt [] route && allF (fun nb v => decide (decodeNat v < decodeNat nb)) n route &&
    all2 stepFstR [] steps (delimit n ++ route) && all2 stepSndR [] steps (route ++ delimit n) &&
    all2 stepLenR D steps legs && all2 demandR d route dems &&
    sumAddEq (normalizeFrames dems) slack C

-- The raw data `rd` of a route against its raw length `len`.
private def routeLenR (_c rd len : List Bool) : Bool :=
  sumAddEq (normalizeFrames (firstFrame (afterFrame rd))) [] len

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  let n := firstFrame x
  let d := firstFrame (afterFrame x)
  let D := firstFrame (afterFrame (afterFrame x))
  let m := firstFrame (afterFrame (afterFrame (afterFrame x)))
  let K := afterFrame (afterFrame (afterFrame (afterFrame (afterFrame x))))
  let R := firstFrame w
  let dat := firstFrame (afterFrame w)
  let lens := firstFrame (afterFrame (afterFrame w))
  let N := firstFrame (afterFrame (afterFrame (afterFrame w)))
  let s := afterFrame (afterFrame (afterFrame (afterFrame w)))
  sumAddEq (delimit [true]) n N && frameCountEq n d && frameCountEq N D && allF frameCountEq N D &&
    !frameLt m R && countCheck false (normalizeFrames (unframeBits R)) [true, true] &&
    frameCountEq n (unframeBits R) && all2 routeR x R dat && all2 routeLenR [] dat lens &&
    sumAddEq (normalizeFrames lens) s K

/-! ### The raw check reads the decoded instance -/

-- Decoding a raw list with one more frame at the end.
private theorem bitDecode_append_delimit {α : Type} [BitstringEncoding α] {r : List Bool}
    {as : List α} (h : bitDecode (α := List α) r = some as) {p : List Bool} {a : α}
    (hp : bitDecode p = some a) : bitDecode (α := List α) (r ++ delimit p) = some (as ++ [a]) := by
  obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff r as).1 h
  exact (bitDecode_list_iff _ _).2 ⟨bs ++ [p], by simp,
    List.rel_append hf (List.Forall₂.cons hp List.Forall₂.nil)⟩

-- The row of a raw matrix at a raw index, empty past the last row.
private theorem bitDecode_frameAt_row {Dr : List Bool} {D : List (List ℕ)}
    (h : bitDecode Dr = some D) (a : List Bool) :
    bitDecode (α := List ℕ) (frameAt a Dr) = some (D.getD (decodeNat a) []) := by
  by_cases ha : decodeNat a < D.length
  · rw [frameAt_decode h ha, List.getD_eq_getElem _ _ ha]
  · obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff Dr D).1 h
    simp only [frameAt, undelimitBlocks_flatten_delimit]
    rw [List.getD_eq_default _ _ (by rw [hf.length_eq]; omega), List.getD_eq_default _ _ (by omega)]
    rfl

-- Unframing a raw list of lists of numbers gives the raw concatenation of the lists.
private theorem bitDecode_unframeBits {w : List Bool} {R : List (List ℕ)}
    (h : bitDecode (α := List (List ℕ)) w = some R) :
    bitDecode (α := List ℕ) (unframeBits w) = some R.flatten := by
  obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff w R).1 h
  clear h
  rw [unframeBits_flatten_delimit]
  induction hf with
  | nil => rfl
  | @cons b route bs R hb _ ih =>
    obtain ⟨cs, rfl, hc⟩ := (bitDecode_list_iff b route).1 hb
    obtain ⟨ds, hds, hd⟩ := (bitDecode_list_iff _ R.flatten).1 ih
    rw [List.flatten_cons, List.flatten_cons, hds]
    exact (bitDecode_list_iff _ _).2 ⟨cs ++ ds, by simp, List.rel_append hc hd⟩

private theorem routeR_eq {x route rd : List Bool} {i : CVRPInstance} {rt : List ℕ}
    {r : RouteData} (hx : bitDecode x = some i) (hroute : bitDecode route = some rt)
    (hrd : bitDecode rd = some r) : routeR x route rd = routeOk i rt r := by
  obtain ⟨n, d, D, m, C, K⟩ := i
  obtain ⟨steps, legs, dems, slack⟩ := r
  obtain ⟨hn, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hd, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hD, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨-, hx₄⟩ := decode_pair_fields hx₃
  obtain ⟨hC, -⟩ := decode_pair_fields hx₄
  obtain ⟨hsteps, hr₁⟩ := decode_pair_fields hrd
  obtain ⟨hlegs, hr₂⟩ := decode_pair_fields hr₁
  obtain ⟨hdems, hslack⟩ := decode_pair_fields hr₂
  have en := decodeNat_eq_of_bitDecode hn
  simp only [routeR, routeOk]
  rw [frameLt_decode hroute, allF_decode hroute (Q := fun v => decide (v < n)) fun b v hb => by
      rw [decodeNat_eq_of_bitDecode hb, en],
    all2_decode hsteps
      (by rw [Cslib.Complexity.PolynomialEncoding.decode_list_delimit, hn, hroute]; rfl)
      (Q := fun st v => decide (st.1 = v))
      fun st v a b hst hv => by
        rw [stepFstR, decodeNat_eq_of_bitDecode (decode_pair_fields hst).1,
          decodeNat_eq_of_bitDecode hv],
    all2_decode hsteps (bitDecode_append_delimit hroute hn) (Q := fun st v => decide (st.2 = v))
      fun st v a b hst hv => by
        rw [stepSndR, decodeNat_eq_of_bitDecode (decode_pair_fields hst).2,
          decodeNat_eq_of_bitDecode hv],
    all2_decode hsteps hlegs (Q := fun st leg => decide ((D.getD st.1 []).getD st.2 0 = leg))
      fun st leg a b hst hleg => by
        rw [stepLenR, decodeNat_frameAt (bitDecode_frameAt_row hD _),
          decodeNat_eq_of_bitDecode (decode_pair_fields hst).1,
          decodeNat_eq_of_bitDecode (decode_pair_fields hst).2, decodeNat_eq_of_bitDecode hleg],
    all2_decode hroute hdems (Q := fun v dem => decide (d.getD v 0 = dem))
      fun v dem a b hv hdem => by
        rw [demandR, decodeNat_frameAt hd, decodeNat_eq_of_bitDecode hv,
          decodeNat_eq_of_bitDecode hdem],
    lockstep_eq_decide_map Prod.fst, lockstep_eq_decide_map Prod.snd,
    lockstep_eq_decide_map (fun p : ℕ × ℕ => (D.getD p.1 []).getD p.2 0),
    lockstep_eq_decide_map (fun v : ℕ => d.getD v 0), normalizeFrames_eq_bitEncode hdems,
    sumAddEq_eq, decodeNat_eq_of_bitDecode hslack, decodeNat_eq_of_bitDecode hC,
    (decodeNat_eq_zero_iff []).2 rfl]

private theorem routeLenR_eq {rd len : List Bool} {r : RouteData} {l : ℕ}
    (hrd : bitDecode rd = some r) (hlen : bitDecode len = some l) :
    routeLenR [] rd len = decide (r.2.1.sum = l) := by
  obtain ⟨steps, legs, dems, slack⟩ := r
  obtain ⟨-, hr₁⟩ := decode_pair_fields hrd
  obtain ⟨hlegs, -⟩ := decode_pair_fields hr₁
  rw [routeLenR, normalizeFrames_eq_bitEncode hlegs, sumAddEq_eq, decodeNat_eq_of_bitDecode hlen,
    (decodeNat_eq_zero_iff []).2 rfl, Nat.add_zero]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : CVRPInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, d, D, m, C, K⟩ := i
  obtain ⟨R, dat, lens, N, s⟩ := c
  obtain ⟨hn, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hd, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hD, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hm, hx₄⟩ := decode_pair_fields hx₃
  obtain ⟨-, hK⟩ := decode_pair_fields hx₄
  obtain ⟨hR, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hdat, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hlens, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨hN, hs⟩ := decode_pair_fields hw₃
  have hU := bitDecode_unframeBits hR
  simp only [checkRaw, check]
  rw [show delimit [true] = bitEncode ([1] : List ℕ) from rfl, sumAddEq_eq, frameCountEq_decode hd,
    frameCountEq_decode hD,
    allF_decode hD (Q := fun row => decide (row.length = N)) fun b row hb => by
      rw [frameCountEq_decode hb, decodeNat_eq_of_bitDecode hN],
    frameLt_decode hR, countCheck_normalizeFrames hU, frameCountEq_decode hU,
    all2_decode hR hdat (Q := fun route r => routeOk (n, d, D, m, C, K) route r)
      fun _ _ _ _ h₁ h₂ => routeR_eq hx h₁ h₂,
    all2_decode hdat hlens (Q := fun r l => decide (r.2.1.sum = l)) fun _ _ _ _ h₁ h₂ =>
      routeLenR_eq h₁ h₂,
    normalizeFrames_eq_bitEncode hlens, sumAddEq_eq, decodeNat_eq_of_bitDecode hn,
    decodeNat_eq_of_bitDecode hm, decodeNat_eq_of_bitDecode hK, decodeNat_eq_of_bitDecode hN,
    decodeNat_eq_of_bitDecode hs, List.sum_singleton]

/-! ### The raw check is polynomial-time -/

private theorem polyRouteR :
    IsPolyTime fun s => routeR (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hn : IsPolyTime fun s => firstFrame (firstFrame s) := hF.comp hF
  have hd : IsPolyTime fun s => firstFrame (afterFrame (firstFrame s)) := (hF.comp hA).comp hF
  have hD : IsPolyTime fun s => firstFrame (afterFrame (afterFrame (firstFrame s))) :=
    ((hF.comp hA).comp hA).comp hF
  have hC : IsPolyTime fun s =>
      firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (firstFrame s))))) :=
    ((((hF.comp hA).comp hA).comp hA).comp hA).comp hF
  have hroute : IsPolyTime fun s => firstFrame (afterFrame s) := hA.comp hF
  have hsteps : IsPolyTime fun s => firstFrame (afterFrame (afterFrame s)) := (hA.comp hA).comp hF
  have hlegs : IsPolyTime fun s => firstFrame (afterFrame (afterFrame (afterFrame s))) :=
    ((hA.comp hA).comp hA).comp hF
  have hdems : IsPolyTime fun s =>
      firstFrame (afterFrame (afterFrame (afterFrame (afterFrame s)))) :=
    (((hA.comp hA).comp hA).comp hA).comp hF
  have hslack : IsPolyTime fun s =>
      afterFrame (afterFrame (afterFrame (afterFrame (afterFrame s)))) :=
    (((hA.comp hA).comp hA).comp hA).comp hA
  have hFst : IsPolyTime fun s => stepFstR (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatEq ((hA.comp hF).comp hF) (hA.comp hA)
  have hSnd : IsPolyTime fun s => stepSndR (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatEq ((hA.comp hF).comp hA) (hA.comp hA)
  have hLen : IsPolyTime fun s => stepLenR (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatEq (polyFrameAt ((hA.comp hF).comp hA) (polyFrameAt ((hA.comp hF).comp hF) hF))
      (hA.comp hA)
  have hDem : IsPolyTime fun s => demandR (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatEq (polyFrameAt (hA.comp hF) hF) (hA.comp hA)
  have hBelow : IsPolyTime fun s => decide (decodeNat (afterFrame s) < decodeNat (firstFrame s)) :=
    polyNatLt hA hF
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyFrameLt (polyConst []) hroute) (polyAllF hBelow hn hroute))
    (polyAll2 hFst (polyConst []) hsteps (polyPack hn hroute)))
    (polyAll2 hSnd (polyConst []) hsteps (polyAppend hroute (hn.comp polyDelimit))))
    (polyAll2 hLen hD hsteps hlegs)) (polyAll2 hDem hd hroute hdems))
    (isPolyTime_sumAddEq (hdems.comp isPolyTime_normalizeFrames) hslack hC)

private theorem polyRouteLenR :
    IsPolyTime fun s => routeLenR (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact isPolyTime_sumAddEq ((((hA.comp hF).comp hA).comp hF).comp isPolyTime_normalizeFrames)
    (polyConst []) (hA.comp hA)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hn : IsPolyTime fun s => firstFrame (X s) := hX.comp hF
  have hd : IsPolyTime fun s => firstFrame (afterFrame (X s)) := (hX.comp hA).comp hF
  have hD : IsPolyTime fun s => firstFrame (afterFrame (afterFrame (X s))) :=
    ((hX.comp hA).comp hA).comp hF
  have hm : IsPolyTime fun s => firstFrame (afterFrame (afterFrame (afterFrame (X s)))) :=
    (((hX.comp hA).comp hA).comp hA).comp hF
  have hK : IsPolyTime fun s =>
      afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (X s))))) :=
    ((((hX.comp hA).comp hA).comp hA).comp hA).comp hA
  have hR : IsPolyTime fun s => firstFrame (W s) := hW.comp hF
  have hdat : IsPolyTime fun s => firstFrame (afterFrame (W s)) := (hW.comp hA).comp hF
  have hlens : IsPolyTime fun s => firstFrame (afterFrame (afterFrame (W s))) :=
    ((hW.comp hA).comp hA).comp hF
  have hN : IsPolyTime fun s => firstFrame (afterFrame (afterFrame (afterFrame (W s)))) :=
    (((hW.comp hA).comp hA).comp hA).comp hF
  have hs : IsPolyTime fun s => afterFrame (afterFrame (afterFrame (afterFrame (W s)))) :=
    (((hW.comp hA).comp hA).comp hA).comp hA
  have hU : IsPolyTime fun s => unframeBits (firstFrame (W s)) := hR.comp (polyBlocks _ _ _)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (isPolyTime_sumAddEq (polyConst (delimit [true])) hn hN) (polyFrameCountEq hn hd))
    (polyFrameCountEq hN hD)) (polyAllF (polyFrameCountEq hF hA) hN hD))
    (polyNotB (polyFrameLt hm hR)))
    ((polyPair (hU.comp isPolyTime_normalizeFrames) (polyConst [true, true])).comp
      (isPolyTime_countCheck false)))
    (polyFrameCountEq hn hU)) (polyAll2 polyRouteR hX hR hdat))
    (polyAll2 polyRouteLenR (polyConst []) hdat hlens))
    (isPolyTime_sumAddEq (hlens.comp isPolyTime_normalizeFrames) hs hK)

/-! ### The certificate is short -/

-- A sum of numbers of at most `B` binary digits has at most `B` plus its number of terms digits.
private theorem size_sum_le (l : List ℕ) (B : ℕ) (h : ∀ v ∈ l, v.size ≤ B) :
    l.sum.size ≤ B + l.length := by
  rw [Nat.size_le]
  have hle : l.sum ≤ l.length * 2 ^ B := by
    simpa using List.sum_le_length_nsmul l (2 ^ B) fun v hv => (Nat.size_le.1 (h v hv)).le
  calc l.sum ≤ l.length * 2 ^ B := hle
    _ < 2 ^ l.length * 2 ^ B := (Nat.mul_lt_mul_right (by positivity)).2 Nat.lt_two_pow_self
    _ = 2 ^ (B + l.length) := by rw [pow_add, mul_comm]

-- An entry of a decoded list of numbers has at most one binary digit more than the list has bits.
private theorem size_getD_le {r : List Bool} {row : List ℕ} (h : bitDecode r = some row)
    (j : ℕ) : (row.getD j 0).size ≤ r.length + 1 := by
  have hsum := sum_le_of_decode (fun v : ℕ => v.size - 1) (fun b v hb => by
    have := size_decodeNat_le b
    rw [decodeNat_eq_of_bitDecode hb] at this
    omega) h
  by_cases hj : j < row.length
  · rw [List.getD_eq_getElem _ _ hj]
    have := List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem hj, rfl⟩ :
      row[j].size - 1 ∈ row.map fun v : ℕ => v.size - 1)
    omega
  · rw [List.getD_eq_default _ _ (by omega)]
    simp

-- An entry of a decoded matrix of numbers has at most one binary digit more than the matrix has
-- bits.
private theorem size_getD_getD_le {Dr : List Bool} {D : List (List ℕ)} (h : bitDecode Dr = some D)
    (a b : ℕ) : ((D.getD a []).getD b 0).size ≤ Dr.length + 1 := by
  have hsum := sum_le_of_decode (α := List ℕ) (fun row => (row.map fun v : ℕ => v.size - 1).sum)
    (fun br row hb => sum_le_of_decode (fun v : ℕ => v.size - 1) (fun b' v hb' => by
      have := size_decodeNat_le b'
      rw [decodeNat_eq_of_bitDecode hb'] at this
      omega) hb) h
  by_cases ha : a < D.length
  · rw [List.getD_eq_getElem _ _ ha]
    by_cases hb : b < D[a].length
    · rw [List.getD_eq_getElem _ _ hb]
      have h₁ := List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem hb, rfl⟩ :
        D[a][b].size - 1 ∈ D[a].map fun v : ℕ => v.size - 1)
      have h₂ := List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem ha, rfl⟩ :
        (D[a].map fun v : ℕ => v.size - 1).sum ∈
          D.map fun row => (row.map fun v : ℕ => v.size - 1).sum)
      omega
    · rw [List.getD_eq_default _ _ (by omega)]
      simp
  · rw [List.getD_eq_default D [] (by omega)]
    simp

/-- **The certificate is short.** On an encoding `x` of a well-formed instance, the certificate of
nonempty routes whose customers are the `n` customers, each once, has at most `300 (|x| + 1)³`
bits. -/
private theorem length_certOf_le {x : List Bool} {i : CVRPInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) {R : List (List ℕ)} (hne : ∀ r ∈ R, r ≠ []) (hflen : R.flatten.length = i.1)
    (hlt : ∀ v ∈ R.flatten, v < i.1) :
    (bitEncode (certOf i R)).length ≤ 300 * (x.length + 1) ^ 3 := by
  obtain ⟨n, d, D, m, C, K⟩ := i
  obtain ⟨-, hD, -⟩ := hw
  dsimp only at hD hflen hlt ⊢
  obtain ⟨np, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨dp, r₂, rfl, hdp, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨Dp, r₃, rfl, hDp, hr₃⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  obtain ⟨mp, r₄, rfl, -, hr₄⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₃
  obtain ⟨Cp, Kp, rfl, hCp, hKp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₄
  generalize hX :
    (delimit np ++ (delimit dp ++ (delimit Dp ++ (delimit mp ++ (delimit Cp ++ Kp))))).length = X
  have hlen : dp.length + Dp.length + Cp.length + Kp.length + 4 ≤ X := by
    rw [← hX]
    simp only [List.length_append, length_delimit]
    omega
  have hDlen : D.length ≤ Dp.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hDp
  have hnX : n + 1 ≤ X := by omega
  have hCs : C.size ≤ X := by
    have := size_decodeNat_le Cp
    rw [decodeNat_eq_of_bitDecode hCp] at this
    omega
  have hKs : K.size ≤ X := by
    have := size_decodeNat_le Kp
    rw [decodeNat_eq_of_bitDecode hKp] at this
    omega
  have hDs (a b : ℕ) : ((D.getD a []).getD b 0).size ≤ X :=
    (size_getD_getD_le hDp a b).trans (by omega)
  have hds (v : ℕ) : (d.getD v 0).size ≤ X := (size_getD_le hdp v).trans (by omega)
  have hsmall (v : ℕ) (hv : v ≤ X) : v.size ≤ X := by
    have h₁ := Cslib.Complexity.Karp.EmitSS.encodeNat_length_le v
    rw [BinaryNatEncoding.length_encodeNat] at h₁
    omega
  have hRlen : R.length ≤ n := by
    have := List.length_le_sum_of_one_le (R.map List.length) fun l hl => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hl
      exact List.length_pos_of_ne_nil (hne r hr)
    rw [← hflen, List.length_flatten]
    simpa using this
  have hrlen (r : List ℕ) (hr : r ∈ R) : r.length ≤ n :=
    hflen ▸ (List.sublist_flatten_of_mem hr).length_le
  have hrlt (r : List ℕ) (hr : r ∈ R) (v : ℕ) (hv : v ∈ r) : v < n :=
    hlt v (List.mem_flatten.2 ⟨r, hr, hv⟩)
  set Y := X + 1 with hY
  -- the routes
  have hroute (r : List ℕ) (hr : r ∈ R) : (bitEncode r).length ≤ Y * (2 * Y + 1) := by
    refine (Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le r Y fun v hv => ?_).trans
      (Nat.mul_le_mul_right _ (by have := hrlen r hr; omega))
    have := hsmall v (by have := hrlt r hr v hv; omega)
    omega
  have hRenc : (bitEncode R).length ≤ Y * (2 * (Y * (2 * Y + 1)) + 1) :=
    (length_bitEncode_list_le R _ hroute).trans (Nat.mul_le_mul_right _ (by omega))
  -- the data of the routes
  have hdata (r : List ℕ) (hr : r ∈ R) :
      (bitEncode (dataOf (n, d, D, m, C, K) r)).length ≤ 38 * Y ^ 2 := by
    have hsteps : (bitEncode (stepsOf n r)).length ≤ Y * (2 * (4 * Y + 1) + 1) := by
      refine (length_bitEncode_list_le _ (4 * Y + 1) fun p hp => ?_).trans
        (Nat.mul_le_mul_right _ (by simp [stepsOf]; have := hrlen r hr; omega))
      have hp₁ : p.1 ≤ n := by
        have := (List.of_mem_zip hp).1
        rcases List.mem_cons.1 this with h | h
        · omega
        · exact (hrlt r hr _ h).le
      have hp₂ : p.2 ≤ n := by
        have := (List.of_mem_zip hp).2
        rcases List.mem_append.1 this with h | h
        · exact (hrlt r hr _ h).le
        · rw [List.mem_singleton.1 h]
      have := BinaryNatEncoding.bitEncode_pair_nat_length_le p
      have := hsmall _ (by omega : p.1 ≤ X)
      have := hsmall _ (by omega : p.2 ≤ X)
      omega
    have hlegs : (bitEncode ((stepsOf n r).map fun p => (D.getD p.1 []).getD p.2 0)).length ≤
        Y * (2 * Y + 1) := by
      refine (Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ Y
        fun v hv => ?_).trans (Nat.mul_le_mul_right _ ?_)
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hv
        have := hDs p.1 p.2
        omega
      · simp [stepsOf]
        have := hrlen r hr
        omega
    have hdems : (bitEncode (r.map fun v => d.getD v 0)).length ≤ Y * (2 * Y + 1) := by
      refine (Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ Y
        fun v hv => ?_).trans (Nat.mul_le_mul_right _ ?_)
      · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv
        have := hds u
        omega
      · simp only [List.length_map]
        have := hrlen r hr
        omega
    have hslack : (bitEncode (C - (r.map fun v => d.getD v 0).sum)).length ≤ Y := by
      rw [BinaryNatEncoding.length_bitEncode]
      have := Nat.size_le_size (Nat.sub_le C (r.map fun v => d.getD v 0).sum)
      omega
    simp only [dataOf, length_bitEncode_pair]
    nlinarith
  have hdat : (bitEncode (R.map (dataOf (n, d, D, m, C, K)))).length ≤
      Y * (2 * (38 * Y ^ 2) + 1) := by
    refine (length_bitEncode_list_le _ _ fun rd hrd => ?_).trans
      (Nat.mul_le_mul_right _ (by simp only [List.length_map]; omega))
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hrd
    exact hdata r hr
  -- the lengths of the routes
  have hlens : (bitEncode (R.map (RouteLength D n))).length ≤ Y * (2 * (2 * Y) + 1) := by
    refine (Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ (2 * Y)
      fun v hv => ?_).trans (Nat.mul_le_mul_right _ (by simp only [List.length_map]; omega))
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
    rw [routeLength_eq D n (hne r hr)]
    refine (size_sum_le _ X fun v hv => ?_).trans ?_
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hv
      exact hDs p.1 p.2
    · simp only [List.length_map, List.length_zip, List.length_cons, List.length_append]
      have := hrlen r hr
      omega
  have hN : (bitEncode (1 + n)).length ≤ Y := by
    rw [BinaryNatEncoding.length_bitEncode]
    have := hsmall (1 + n) (by omega)
    omega
  have hs : (bitEncode (K - (R.map (RouteLength D n)).sum)).length ≤ Y := by
    rw [BinaryNatEncoding.length_bitEncode]
    have := Nat.size_le_size (Nat.sub_le K (R.map (RouteLength D n)).sum)
    omega
  have hY1 : 1 ≤ Y := by omega
  simp only [certOf, length_bitEncode_pair]
  nlinarith [hRenc, hdat, hlens, hN, hs, hY1]

/-- **CAPACITATED VEHICLE ROUTING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem cvrp_mem_NP :
    cvrpDec ∈ Cslib.Complexity.NP := by
  classical
  have hNN : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hL : PolyDecodable (List ℕ) := polyDecodable_list polyDecodable_nat
  have hinst : PolyDecodable CVRPInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hL
      (polyDecodable_prod (polyDecodable_list hL) (polyDecodable_prod polyDecodable_nat hNN)))
  have hdata : PolyDecodable RouteData :=
    polyDecodable_prod (polyDecodable_list hNN) (polyDecodable_prod hL
      (polyDecodable_prod hL polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list hL) (polyDecodable_prod (polyDecodable_list hdata)
      (polyDecodable_prod hL hNN))
  refine mem_NP_of_check (P := fun i => WellFormed i ∧ CVRPFeasible i) (fun x => ?_) checkRaw_eq
    hinst hcert polyCheckRaw (Polynomial.C 300 * (Polynomial.X + 1) ^ 3)
    (fun _ _ h => check_sound h) ?_
  · cases hx : bitDecode (α := CVRPInstance) x <;> simp [cvrpDec, hx]
  · rintro x i hx ⟨hw, hf⟩
    obtain ⟨R, hne, -, hflen, hlt, hc⟩ := check_complete hw hf
    exact ⟨certOf i R, hc, by simpa using length_certOf_le hx hw hne hflen hlt⟩

end MetaMathlibExt.Complexity.NPComplete.CVRP
