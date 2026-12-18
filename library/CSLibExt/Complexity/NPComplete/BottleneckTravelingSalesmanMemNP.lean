/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BottleneckTravelingSalesmanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# BOTTLENECK TRAVELING SALESMAN belongs to NP

A certificate is a tour `T`, the list of the cities in the order of the visit. The check
`check i T` asks that:

* `m ≥ 1`, `B ≥ 1`, and the distances form a list of `m` rows of `m` entries each;
* `T` lists `m` distinct cities below `m`, so that `T` is a permutation of `0, …, m - 1`;
* any two cities `a` and `b` of `T` satisfy `d(a, b) = d(b, a)`, and `d(a, b) = 0` exactly when
  `a = b`;
* `d(T[j], T[(j + 1) mod m]) ≤ B` for each position `j` of `T`, read on `T` and on `T` rotated
  by one position.

When `T` is a permutation of `0, …, m - 1`, the third condition says that the matrix is symmetric,
with zero diagonal and positive entries off the diagonal; with the first condition, the instance is
then well formed.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a tour
  whose edges, the return edge included, have length at most `B`; and a well-formed instance
  passes each such tour, which has at most `2 (|x| + 1)²` bits on an encoding `x`
  (`length_bitEncode_tour_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`; distinctness is the
  frame-multiplicity check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on the
  certificate's entries written in canonical binary form. `checkRaw_eq` relates it to `check`.
* `bottleneckTravelingSalesman_mem_NP`: BOTTLENECK TRAVELING SALESMAN belongs to NP.

The verifier on bit strings (`verify`, `checkRaw`), `checkRaw_eq`, `verify_of_decode`,
`polyCheckRaw`, `polyVerify` and the proof of `bottleneckTravelingSalesman_mem_NP` follow
`ConjunctiveBooleanQueryMemNP`; `verify_of_decode` is a copy of its private lemma of that name,
for this module's types. `natStep`, `natFinish`, `scan_nat_aux` and `scan_nat` are copies of the
private declarations of the same names in `KAnonymityMemNP`, `canonRaw` is the one-level form of
its private `canonRows`, and `countCheck_canonRaw` is adapted from its private `canon_iff`.
`decode_frameAt` extends `Cslib.Complexity.PolynomialEncoding.FrameLoop.frameAt_decode` past the
end of the list.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BottleneckTravelingSalesman

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.FrameCount Cslib.Complexity.FramedCNF
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- Whether the cities `a` and `b` are at the same distance both ways, and at distance `0` exactly
when they are equal. -/
private def pairOk (d : List (List ℕ)) (a b : ℕ) : Bool :=
  decide (dist d a b = dist d b a) && (decide (a = b) == decide (dist d a b = 0))

/-- The check of a tour `T` against a decoded instance. -/
private def check (i : BottleneckTravelingSalesmanInstance) (T : List ℕ) : Bool :=
  decide (0 < i.1) && decide (i.2.1.length = i.1) &&
    i.2.1.all (fun row => decide (row.length = i.1)) && decide (0 < i.2.2) &&
    decide (T.length = i.1) && T.all (fun a => decide (a < i.1)) && decide T.Nodup &&
    T.all (fun a => T.all (pairOk i.2.1 a)) &&
    (decide (T.length = (T.rotate 1).length) &&
      (T.zip (T.rotate 1)).all fun p => !decide (i.2.2 < dist i.2.1 p.1 p.2))

/-- **Soundness.** A passing tour gives a well-formed instance with a tour whose edges, the return
edge included, have length at most `B`. -/
private theorem check_sound {i : BottleneckTravelingSalesmanInstance} {T : List ℕ}
    (h : check i T = true) : WellFormed i ∧ BottleneckTravelingSalesmanFeasible i := by
  obtain ⟨m, d, B⟩ := i
  simp only [check, pairOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    decide_eq_decide, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm, hd⟩, hrows⟩, hB⟩, hl⟩, hlt⟩, hnd⟩, hpairs⟩, -, hsteps⟩ := h
  -- `m` distinct cities below `m` are a permutation of `0, …, m - 1`.
  have hp : T.Perm (List.range m) :=
    (List.subperm_of_subset hnd fun a ha => List.mem_range.2 (hlt a ha)).perm_of_length_le
      (by simp [hl])
  have hmem : ∀ a, a < m → a ∈ T := fun a ha => hp.mem_iff.2 (List.mem_range.2 ha)
  refine ⟨⟨hm, hd, hrows, fun a ha b hb => (hpairs a (hmem a ha) b (hmem b hb)).1,
    fun a ha => (hpairs a (hmem a ha) a (hmem a ha)).2.1 rfl,
    fun a ha b hb hab => Nat.pos_of_ne_zero fun h0 =>
      hab ((hpairs a (hmem a ha) b (hmem b hb)).2.2 h0), hB⟩, T, hp, fun j hj => ?_⟩
  have hj' : j < T.length := by omega
  have hk : (j + 1) % T.length < T.length := Nat.mod_lt _ (by omega)
  have := hsteps _ (List.getElem_mem (l := T.zip (T.rotate 1)) (n := j) (by simpa using hj'))
  rw [List.getElem_zip, List.getElem_rotate] at this
  rw [← hl, List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hk]
  exact this

/-- **Completeness.** A well-formed instance passes each of its tours whose edges, the return edge
included, have length at most `B`. -/
private theorem check_complete {i : BottleneckTravelingSalesmanInstance} (hw : WellFormed i)
    {T : List ℕ} (hp : T.Perm (List.range i.1))
    (hT : ∀ j < i.1, dist i.2.1 (T.getD j 0) (T.getD ((j + 1) % i.1) 0) ≤ i.2.2) :
    check i T = true := by
  obtain ⟨m, d, B⟩ := i
  obtain ⟨hm, hd, hrows, hsymm, hdiag, hoff, hB⟩ := hw
  dsimp only at hp hT hm hd hrows hsymm hdiag hoff hB ⊢
  have hl : T.length = m := by simpa using hp.length_eq
  have hlt : ∀ a ∈ T, a < m := fun a ha => List.mem_range.1 (hp.subset ha)
  simp only [check, pairOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    decide_eq_decide, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hm, hd⟩, hrows⟩, hB⟩, hl⟩, hlt⟩, hp.nodup_iff.2 List.nodup_range⟩,
    fun a ha b hb => ⟨hsymm a (hlt a ha) b (hlt b hb), ?_⟩⟩, by simp, ?_⟩
  · constructor
    · rintro rfl
      exact hdiag a (hlt a ha)
    · intro h0
      by_contra hab
      exact absurd h0 (hoff a (hlt a ha) b (hlt b hb) hab).ne'
  · intro p hpz
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hpz
    have hj' : j < T.length := by simpa using hj
    have hk : (j + 1) % T.length < T.length := Nat.mod_lt _ (by omega)
    have := hT j (hl ▸ hj')
    rw [← hl, List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hk] at this
    simpa [List.getElem_zip, List.getElem_rotate] using this

/-! ### The check on raw bit strings -/

/-- The distance from the city `a` to the city `b`, read on a raw matrix `D`. -/
private def distRaw (D a b : List Bool) : List Bool := frameAt b (frameAt a D)

/-- `pairOk` for the cities `a` and `b`, read on `delimit D ++ a` and `b`. -/
private def pairOkRaw (c b : List Bool) : Bool :=
  decide (decodeNat (distRaw (firstFrame c) (afterFrame c) b) =
      decodeNat (distRaw (firstFrame c) b (afterFrame c))) &&
    (decide (decodeNat (afterFrame c) = decodeNat b) ==
      decide (decodeNat (distRaw (firstFrame c) (afterFrame c) b) = decodeNat []))

/-- `pairOk` for the city `a` and each city of a certificate `w`, read on `delimit D ++ w` and
`a`. -/
private def rowOkRaw (c a : List Bool) : Bool :=
  allF pairOkRaw (delimit (firstFrame c) ++ a) (afterFrame c)

/-- Whether the edge from the city `a` to the city `b` is no longer than the bound, read on
`delimit D ++ B`, `a` and `b`. -/
private def stepOkRaw (c a b : List Bool) : Bool :=
  !decide (decodeNat (afterFrame c) < decodeNat (distRaw (firstFrame c) a b))

/-- On a sequence of frames `w`, the same frames with the first one moved to the end. -/
private def rotateRaw (w : List Bool) : List Bool :=
  if w.isEmpty then [] else afterFrame w ++ delimit (firstFrame w)

/-- One step of the scan that writes a binary payload in canonical form: copy the bit and
remember it. -/
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

/-- The end of that scan: append `true` when the last bit is `false`. -/
private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

-- The one-level form of the private `canonRows` of `KAnonymityMemNP.lean`.
/-- On a sequence of frames `w`, the same frames with each payload written in canonical binary
form. -/
private def canonRaw (w : List Bool) : List Bool := frameMap natStep natFinish none w

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  decide (decodeNat [] < decodeNat (firstFrame x)) &&
    frameCountEq (firstFrame x) (firstFrame (afterFrame x)) &&
    allF frameCountEq (firstFrame x) (firstFrame (afterFrame x)) &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    frameCountEq (firstFrame x) w &&
    allF (fun N a => decide (decodeNat a < decodeNat N)) (firstFrame x) w &&
    countCheck false (canonRaw w) [true, true] &&
    allF rowOkRaw (delimit (firstFrame (afterFrame x)) ++ w) w &&
    all2 stepOkRaw (delimit (firstFrame (afterFrame x)) ++ afterFrame (afterFrame x)) w
      (rotateRaw w)

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := BottleneckTravelingSalesmanInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

/-- The payload at a binary index of a decoded list decodes to the entry at that index, or to
the value of the empty payload past the end. -/
private theorem decode_frameAt {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) (j : List Bool) {e : α}
    (he : bitDecode (α := α) [] = some e) :
    bitDecode (α := α) (frameAt j x) = some (as.getD (decodeNat j) e) := by
  by_cases hj : decodeNat j < as.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact frameAt_decode h hj
  · have hx : frameAt j x = [] := by
      change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
      obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
      have hlen := length_eq_of_mapM_eq_some bitDecode hm
      simp only [frameAt, hb]
      exact List.getD_eq_default _ _ (by omega)
    rw [hx, List.getD_eq_default _ _ (by omega)]
    exact he

private theorem distRaw_eq {D : List Bool} {d : List (List ℕ)} (hD : bitDecode D = some d)
    (a b : List Bool) : decodeNat (distRaw D a b) = dist d (decodeNat a) (decodeNat b) :=
  Option.some.inj (decode_frameAt (decode_frameAt hD a rfl) b rfl)

private theorem pairOkRaw_eq {D : List Bool} {d : List (List ℕ)} (hD : bitDecode D = some d)
    (a b : List Bool) : pairOkRaw (delimit D ++ a) b = pairOk d (decodeNat a) (decodeNat b) := by
  simp only [pairOkRaw, pairOk, firstFrame_delimit, afterFrame_delimit, distRaw_eq hD]
  rfl

private theorem rowOkRaw_eq {D w : List Bool} {d : List (List ℕ)} {T : List ℕ}
    (hD : bitDecode D = some d) (hw : bitDecode w = some T) (a : List Bool) :
    rowOkRaw (delimit D ++ w) a = T.all (pairOk d (decodeNat a)) := by
  simp only [rowOkRaw, firstFrame_delimit, afterFrame_delimit]
  rw [allF_decode hw]
  intro b v hb
  rw [pairOkRaw_eq hD, Option.some.inj hb]

private theorem stepOkRaw_eq {D Bp : List Bool} {d : List (List ℕ)} (hD : bitDecode D = some d)
    (a b : List Bool) : stepOkRaw (delimit D ++ Bp) a b =
      !decide (decodeNat Bp < dist d (decodeNat a) (decodeNat b)) := by
  simp only [stepOkRaw, firstFrame_delimit, afterFrame_delimit, distRaw_eq hD]

/-- A decoded list of naturals is the concatenation of the frames of its raw payloads. The private
`eq_frames_of_bitDecode` of `MultiprocessorScheduling` states the same. -/
private theorem frames_of_decode {w : List Bool} {T : List ℕ} (hw : bitDecode w = some T) :
    ∃ bs : List (List Bool), w = (bs.map delimit).flatten ∧ T = bs.map decodeNat := by
  rw [decode_list_nat] at hw
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hw
  exact ⟨bs, blocks_decode_sound hb, rfl⟩

private theorem rotateRaw_delimit (p r : List Bool) :
    rotateRaw (delimit p ++ r) = r ++ delimit p := by
  have h : (delimit p ++ r).isEmpty = false := by cases p <;> rfl
  simp only [rotateRaw, h, Bool.false_eq_true, ite_false, firstFrame_delimit, afterFrame_delimit]

private theorem decode_rotateRaw {w : List Bool} {T : List ℕ} (hw : bitDecode w = some T) :
    bitDecode (α := List ℕ) (rotateRaw w) = some (T.rotate 1) := by
  obtain ⟨bs, rfl, rfl⟩ := frames_of_decode hw
  cases bs with
  | nil => rfl
  | cons p bs =>
    have he : (bs.map delimit).flatten ++ delimit p = ((bs ++ [p]).map delimit).flatten := by
      simp
    rw [List.map_cons, List.flatten_cons, rotateRaw_delimit, he, decode_list_nat,
      undelimitBlocks_flatten_delimit]
    simp

private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

private theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

private theorem countCheck_canonRaw {w : List Bool} {T : List ℕ} (hw : bitDecode w = some T) :
    countCheck false (canonRaw w) [true, true] = decide T.Nodup := by
  obtain ⟨bs, rfl, rfl⟩ := frames_of_decode hw
  have he : canonRaw (bs.map delimit).flatten =
      (((bs.map decodeNat).map encodeNat).map delimit).flatten := by
    rw [canonRaw, frameMap_frames]
    simp only [scan_nat]
    rw [← encode_decoded_nat_blocks]
    rfl
  rw [he]
  generalize bs.map decodeNat = T
  have hinj : Function.Injective encodeNat := encodingNatBool.encode_injective
  rw [countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_map, Function.comp_def, List.count_map_of_injective _ _ hinj]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one]
  simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ T
    · have := h a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    omega

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : BottleneckTravelingSalesmanInstance}
    {T : List ℕ} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  obtain ⟨m, d, B⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hD, hB⟩ := decode_pair_fields hx₁
  have em : decodeNat (firstFrame x) = m := Option.some.inj hN
  have eB : decodeNat (afterFrame (afterFrame x)) = B := Option.some.inj hB
  have e0 : decodeNat [] = 0 := rfl
  simp only [checkRaw, check]
  rw [e0, frameCountEq_decode hD, frameCountEq_decode hw, countCheck_canonRaw hw, em, eB,
    allF_decode hD (Q := fun row => decide (row.length = m)) fun r row hr => by
      rw [frameCountEq_decode hr, em],
    allF_decode hw (Q := fun a => decide (a < m)) fun a v ha => by
      rw [← Option.some.inj ha, em],
    allF_decode hw (Q := fun a => T.all (pairOk d a)) fun a v ha => by
      rw [rowOkRaw_eq hD hw, Option.some.inj ha],
    all2_decode hw (decode_rotateRaw hw) (Q := fun a b => !decide (B < dist d a b))
      fun a b u v ha hb => by
        rw [stepOkRaw_eq hD, eB, Option.some.inj ha, Option.some.inj hb]]

-- Copy of the private lemma `verify_of_decode` of `ConjunctiveBooleanQueryMemNP.lean`, for this
-- module's types.
private theorem verify_of_decode {x w : List Bool} {i : BottleneckTravelingSalesmanInstance}
    {T : List ℕ} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hDist {a b c : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
      (hc : IsPolyTime c) : IsPolyTime fun s => distRaw (a s) (b s) (c s) :=
    polyFrameAt hc (polyFrameAt hb ha)
  have h0 := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  have hPair : IsPolyTime fun s => pairOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (polyNatEq (hDist (hF.comp hF) (hF.comp hA) hA) (hDist (hF.comp hF) hA (hF.comp hA)))
      (combine (· == ·) (polyNatEq (hF.comp hA) hA)
        (polyNatEq (hDist (hF.comp hF) (hF.comp hA) hA) h0))
  have hRow : IsPolyTime fun s => rowOkRaw (firstFrame s) (afterFrame s) :=
    polyAllF hPair (polyPack (hF.comp hF) hA) (hF.comp hA)
  have hStep : IsPolyTime fun s =>
      stepOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNotB (polyNatLt (hF.comp hA) (hDist (hF.comp hF) (hA.comp hF) (hA.comp hA)))
  have hRot : IsPolyTime rotateRaw := polyIte polyIsEmpty h0 (polyAppend hA (hF.comp polyDelimit))
  have hCanon : IsPolyTime canonRaw := polyFrameMap _ _ _
  have hN := hX.comp hF
  have hD := (hX.comp hA).comp hF
  have hB := (hX.comp hA).comp hA
  have hCount : IsPolyTime fun s => countCheck false (canonRaw (W s)) [true, true] :=
    (polyPair (hW.comp hCanon)
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
      (isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt h0 hN) (polyFrameCountEq hN hD))
      (polyAllF (polyFrameCountEq hF hA) hN hD)) (polyNatLt h0 hB))
      (polyFrameCountEq hN hW))
      (polyAllF (P := fun N a => decide (decodeNat a < decodeNat N)) (polyNatLt hA hF) hN hW))
      hCount) (polyAllF hRow (polyPack hD hW) hW))
    (polyAll2 hStep (polyPack hD hB) hW (hW.comp hRot))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable BottleneckTravelingSalesmanInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat)
  have hcert : PolyDecodable (List ℕ) := polyDecodable_list polyDecodable_nat
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### The certificate is short -/

/-- **The certificate is short.** A tour of the cities of a well-formed instance has at most
`2 (|x| + 1)²` bits on an encoding `x`. -/
private theorem length_bitEncode_tour_le {x : List Bool} {i : BottleneckTravelingSalesmanInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {T : List ℕ}
    (hp : T.Perm (List.range i.1)) : (bitEncode T).length ≤ 2 * (x.length + 1) ^ 2 := by
  obtain ⟨m, d, B⟩ := i
  have hd : d.length = m := hw.2.1
  have hm : m ≤ x.length := by
    have := decoded_middle_list_length_le hx
    omega
  have h := bounded_nat_list_encode_length_le T m (by simp [hp.length_eq])
    fun a ha => List.mem_range.1 (hp.subset ha)
  calc (bitEncode T).length ≤ m * (2 * m + 1) := h
    _ ≤ 2 * (x.length + 1) ^ 2 := by nlinarith

/-- **BOTTLENECK TRAVELING SALESMAN belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem bottleneckTravelingSalesman_mem_NP :
    bottleneckTravelingSalesmanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 2 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BottleneckTravelingSalesmanInstance) x with
  | none => simp [bottleneckTravelingSalesmanDec, hx, verify]
  | some i =>
    simp only [bottleneckTravelingSalesmanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, T, hp, hT⟩
      refine ⟨bitEncode T, ?_, ?_⟩
      · simpa using length_bitEncode_tour_le hx hw hp
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hp hT
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.BottleneckTravelingSalesman
