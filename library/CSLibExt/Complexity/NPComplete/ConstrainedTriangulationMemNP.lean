/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConstrainedTriangulationDefs
import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesmanDefs
import CSLibExt.Complexity.NPComplete.IrredundanceNumberBipartiteMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import Mathlib.Tactic.NormNum

/-!
# CONSTRAINED TRIANGULATION belongs to NP

The certificate lists the selected edges. The verifier checks that these are edges of the
input graph, their segments meet only at common endpoints, and every omitted segment between
distinct input points is incompatible with at least one selected segment.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Algorithms.Lean.Geometry (direction cross Straddles onSegment
  onSegment_of_mem direction_eq_zero_of_mem mem_segment_of_direction_eq_zero
  straddles_or_endpoint_mem inter_nonempty_of_straddles)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyDecode polyEncode)

private abbrev Edge := ℕ × ℕ
private abbrev Coord := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Word := List Bool

private theorem segment_eq (a b : ℝ × ℝ) : SimpleGraph.Segment a b = segment ℝ a b := by
  rw [segment_eq_image']
  ext z
  simp only [SimpleGraph.Segment, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul]
  aesop

private theorem outer_mem {a b d z : ℝ × ℝ} (hz : z ≠ a)
    (hb : z ∈ segment ℝ a b) (hd : z ∈ segment ℝ a d) :
    b ∈ segment ℝ a d ∨ d ∈ segment ℝ a b := by
  rw [segment_eq_image'] at hb hd
  obtain ⟨t, ht, ht_eq⟩ := hb
  obtain ⟨u, hu, hu_eq⟩ := hd
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun h => hz (by simpa [← h] using ht_eq.symm))
  have hu0 : 0 < u := lt_of_le_of_ne hu.1 (fun h => hz (by simpa [← h] using hu_eq.symm))
  have he : t • (b - a) = u • (d - a) := add_left_cancel (ht_eq.trans hu_eq.symm)
  have step (p q : ℝ × ℝ) (r s : ℝ) (hr : 0 < r) (hs : 0 ≤ s) (hle : s ≤ r)
      (h : r • (p - a) = s • (q - a)) : p ∈ segment ℝ a q := by
    rw [segment_eq_image']
    refine ⟨s / r, ⟨div_nonneg hs hr.le, (div_le_one hr).2 hle⟩, ?_⟩
    change a + (s / r) • (q - a) = p
    rw [div_eq_inv_mul, ← smul_smul, ← h, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    abel
  rcases le_total u t with h | h
  · exact Or.inl (step b d t u ht0 hu.1 h he)
  · exact Or.inr (step d b u t hu0 ht.1 h he.symm)

private def EndOnly (a b c d : ℝ × ℝ) : Prop :=
  segment ℝ a b ∩ segment ℝ c d ⊆ ({a, b} : Set (ℝ × ℝ)) ∩ {c, d}

private theorem endOnly_iff {a b c d : ℝ × ℝ} (hne : s(a, b) ≠ s(c, d)) :
    EndOnly a b c d ↔
      ¬ (Straddles (direction c d a) (direction c d b) ∧
        Straddles (direction a b c) (direction a b d)) ∧
      (a ∈ segment ℝ c d → a = c ∨ a = d) ∧
      (b ∈ segment ℝ c d → b = c ∨ b = d) ∧
      (c ∈ segment ℝ a b → c = a ∨ c = b) ∧
      (d ∈ segment ℝ a b → d = a ∨ d = b) := by
  have nz {x y : ℝ} (h : Straddles x y) : x ≠ 0 ∧ y ≠ 0 := by
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨hx.ne', hy.ne⟩
    · exact ⟨hx.ne, hy.ne'⟩
  constructor
  · intro h
    refine ⟨?_, fun ha => ?_, fun hb => ?_, fun hc => ?_, fun hd => ?_⟩
    · rintro ⟨hab, hcd⟩
      obtain ⟨z, hz⟩ := inter_nonempty_of_straddles hab hcd
      rcases (show z = a ∨ z = b from by simpa using (h hz).1) with rfl | rfl
      · exact (nz hab).1 (direction_eq_zero_of_mem hz.2)
      · exact (nz hab).2 (direction_eq_zero_of_mem hz.2)
    · simpa using (h ⟨left_mem_segment _ _ _, ha⟩).2
    · simpa using (h ⟨right_mem_segment _ _ _, hb⟩).2
    · simpa using (h ⟨hc, left_mem_segment _ _ _⟩).1
    · simpa using (h ⟨hd, right_mem_segment _ _ _⟩).1
  · rintro ⟨hs, ha, hb, hc, hd⟩ z ⟨hza, hzc⟩
    have share {o p q : ℝ × ℝ} (hpq : p ≠ q)
        (hp : p ∈ segment ℝ o q → p = o ∨ p = q)
        (hq : q ∈ segment ℝ o p → q = o ∨ q = p)
        (hzp : z ∈ segment ℝ o p) (hzq : z ∈ segment ℝ o q) : z = o := by
      by_contra hz
      rcases outer_mem hz hzp hzq with h | h
      · rcases hp h with he | he
        · exact hz (by simpa [he] using hzp)
        · exact hpq he
      · rcases hq h with he | he
        · exact hz (by simpa [he] using hzq)
        · exact hpq he.symm
    have shared : a = c ∨ a = d ∨ b = c ∨ b = d := by
      rcases straddles_or_endpoint_mem hza hzc with h | h | h | h | h
      · exact (hs h).elim
      · exact (ha h).elim Or.inl (fun he => Or.inr (Or.inl he))
      · exact Or.inr (Or.inr (hb h))
      · exact (hc h).elim (fun he => Or.inl he.symm) (fun he => Or.inr (Or.inr (Or.inl he.symm)))
      · exact (hd h).elim (fun he => Or.inr (Or.inl he.symm))
          (fun he => Or.inr (Or.inr (Or.inr he.symm)))
    rcases shared with rfl | rfl | rfl | rfl
    · have hz := share (show b ≠ d from fun h => hne (by rw [h])) hb hd hza hzc
      simp [hz]
    · rw [segment_symm ℝ c a] at hzc hb
      have hz := share (show b ≠ c from fun h => hne (by rw [h, Sym2.eq_swap]))
        (fun h => (hb h).symm) hc hza hzc
      simp [hz]
    · rw [segment_symm ℝ a b] at hza hd
      have hz := share (show a ≠ d from fun h => hne (by rw [h, Sym2.eq_swap])) ha
        (fun h => (hd h).symm) hza hzc
      simp [hz]
    · rw [segment_symm ℝ a b] at hza hc
      rw [segment_symm ℝ c b] at hzc ha
      have hz := share (show a ≠ c from fun h => hne (by rw [h])) (fun h => (ha h).symm)
        (fun h => (hc h).symm) hza hzc
      simp [hz]

/-! ### The integer tests on coordinate payloads -/

private def readPair (x : Word) : Edge :=
  (decodeNat (firstFrame x), decodeNat (afterFrame x))

private theorem readPair_decode {x : Word} {e : Edge} (h : bitDecode x = some e) :
    readPair x = e :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (Option.some.inj (decode_pair_fields h).2)

private def readPoint (x : Word) : ℤ × ℤ :=
  GeometricTravelingSalesman.point (readPair (firstFrame x), readPair (afterFrame x))

private theorem readPoint_decode {x : Word} {p : Coord} (h : bitDecode x = some p) :
    readPoint x = GeometricTravelingSalesman.point p := by
  obtain ⟨hx, hy⟩ := decode_pair_fields h
  cases p
  simp [readPoint, readPair_decode hx, readPair_decode hy]

private def cmp (o : Ordering) (a b : ℤ) : Bool :=
  match o with
  | .lt => decide (a < b)
  | .eq => decide (a = b)
  | .gt => decide (b < a)

private theorem polyDifferenceCmp (o : Ordering) {p n : Word → Word} (hp : IsPolyTime p)
    (hn : IsPolyTime n) :
    IsPolyTime fun x => cmp o ((decodeNat (p x) : ℤ) - decodeNat (n x)) 0 := by
  cases o
  · simpa [cmp, sub_neg, Int.ofNat_lt] using polyNatLt hp hn
  · simpa [cmp, sub_eq_zero, Int.ofNat_inj] using polyNatEq hp hn
  · simpa [cmp, sub_pos, Int.ofNat_lt] using polyNatLt hn hp

private def coordCmp (o : Ordering) (a b : Word) : Bool :=
  cmp o (GeometricTravelingSalesman.toInt (readPair a) -
    GeometricTravelingSalesman.toInt (readPair b)) 0

private theorem polyCoordCmp (o : Ordering) {a b : Word → Word} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun x => coordCmp o (a x) (b x) := by
  have hp := polyEncodeAdd (ha.comp polyFirstFrame) (hb.comp polyAfterFrame)
  have hn := polyEncodeAdd (ha.comp polyAfterFrame) (hb.comp polyFirstFrame)
  convert polyDifferenceCmp o hp hn using 2 with x
  simp only [coordCmp, GeometricTravelingSalesman.toInt, readPair, Function.comp_apply,
    decode_encodeNat, Nat.cast_add]
  congr 1
  ring

private theorem polyPointEq {a b : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun x => decide (readPoint (a x) = readPoint (b x)) := by
  convert combine Bool.and (polyCoordCmp .eq (ha.comp polyFirstFrame) (hb.comp polyFirstFrame))
    (polyCoordCmp .eq (ha.comp polyAfterFrame) (hb.comp polyAfterFrame)) using 2 with x
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, coordCmp, cmp, sub_eq_zero,
    Function.comp_apply, readPoint, GeometricTravelingSalesman.point, Prod.ext_iff]

private def dirZ (a b c : ℤ × ℤ) : ℤ :=
  (c.1 - a.1) * (b.2 - a.2) - (b.1 - a.1) * (c.2 - a.2)

-- Translate all three points by the same offset in each coordinate, so each
-- shifted coordinate is a sum of naturals. Translation preserves the determinant.
private theorem polyDirCmp (o : Ordering) {a b c : Word → Word} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun x => cmp o (dirZ (readPoint (a x)) (readPoint (b x)) (readPoint (c x))) 0 := by
  let shift (u v w : Word → Word) (x : Word) :=
    encodeNat (decodeNat (firstFrame (u x)) + decodeNat (afterFrame (v x)) +
      decodeNat (afterFrame (w x)))
  have hshift {u v w : Word → Word} (hu : IsPolyTime u) (hv : IsPolyTime v) (hw : IsPolyTime w) :
      IsPolyTime (shift u v w) := by
    have ht := polyEncodeAdd (polyEncodeAdd (hu.comp polyFirstFrame) (hv.comp polyAfterFrame))
      (hw.comp polyAfterFrame)
    simpa [shift, Function.comp_def, decode_encodeNat] using ht
  have sum {u v w : Word → Word} (hu : IsPolyTime u) (hv : IsPolyTime v) (hw : IsPolyTime w) :
      IsPolyTime fun x => encodeNat (decodeNat (u x) + decodeNat (v x) + decodeNat (w x)) := by
    simpa [decode_encodeNat] using polyEncodeAdd (polyEncodeAdd hu hv) hw
  have ax := hshift (ha.comp polyFirstFrame) (hb.comp polyFirstFrame) (hc.comp polyFirstFrame)
  have bx := hshift (hb.comp polyFirstFrame) (hc.comp polyFirstFrame) (ha.comp polyFirstFrame)
  have cx := hshift (hc.comp polyFirstFrame) (ha.comp polyFirstFrame) (hb.comp polyFirstFrame)
  have ay := hshift (ha.comp polyAfterFrame) (hb.comp polyAfterFrame) (hc.comp polyAfterFrame)
  have by' := hshift (hb.comp polyAfterFrame) (hc.comp polyAfterFrame) (ha.comp polyAfterFrame)
  have cy := hshift (hc.comp polyAfterFrame) (ha.comp polyAfterFrame) (hb.comp polyAfterFrame)
  have hp := sum (polyEncodeMul cx by') (polyEncodeMul ax cy) (polyEncodeMul bx ay)
  have hn := sum (polyEncodeMul bx cy) (polyEncodeMul cx ay) (polyEncodeMul ax by')
  convert polyDifferenceCmp o hp hn using 2 with x
  simp only [dirZ, shift, readPoint, GeometricTravelingSalesman.point,
    GeometricTravelingSalesman.toInt, readPair, Function.comp_apply, decode_encodeNat,
    Nat.cast_add, Nat.cast_mul]
  congr 1
  ring

private def straddlesZ (a b : ℤ) : Bool :=
  (cmp .lt a 0 && cmp .gt b 0) || (cmp .gt a 0 && cmp .lt b 0)

private def between (a b z : Word) : Bool :=
  (!coordCmp .lt z a && !coordCmp .lt b z) || (!coordCmp .lt z b && !coordCmp .lt a z)

private def onClosed (a b z : Word) : Bool :=
  cmp .eq (dirZ (readPoint a) (readPoint b) (readPoint z)) 0 &&
    between (firstFrame a) (firstFrame b) (firstFrame z) &&
    between (afterFrame a) (afterFrame b) (afterFrame z)

private def avoidsEndpoint (a b z : Word) : Bool :=
  !onClosed a b z || decide (readPoint z = readPoint a) || decide (readPoint z = readPoint b)

private def onlyEndpoints (a b c d : Word) : Bool :=
  !(straddlesZ (dirZ (readPoint c) (readPoint d) (readPoint a))
      (dirZ (readPoint c) (readPoint d) (readPoint b)) &&
    straddlesZ (dirZ (readPoint a) (readPoint b) (readPoint c))
      (dirZ (readPoint a) (readPoint b) (readPoint d))) &&
    (avoidsEndpoint c d a && avoidsEndpoint c d b && avoidsEndpoint a b c && avoidsEndpoint a b d)

private noncomputable def realPoint (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

private theorem realPoint_injective : Function.Injective realPoint := by
  intro a b h
  simpa [realPoint, Prod.ext_iff] using h

private theorem cast_dirZ (a b c : ℤ × ℤ) :
    (dirZ a b c : ℝ) = direction (realPoint a) (realPoint b) (realPoint c) := by
  simp [dirZ, direction, cross, realPoint]

private theorem between_iff (a b z : Word) :
    let x := GeometricTravelingSalesman.toInt (readPair a)
    let y := GeometricTravelingSalesman.toInt (readPair b)
    let t := GeometricTravelingSalesman.toInt (readPair z)
    between a b z = true ↔ min x y ≤ t ∧ t ≤ max x y := by
  dsimp only
  simp only [between, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', coordCmp, cmp,
    decide_eq_false_iff_not, sub_neg, not_lt]
  omega

private theorem onClosed_iff (a b z : Word) : onClosed a b z = true ↔
    realPoint (readPoint z) ∈ segment ℝ (realPoint (readPoint a)) (realPoint (readPoint b)) := by
  let r (w : Word) := realPoint (readPoint w)
  have hbox : (between (firstFrame a) (firstFrame b) (firstFrame z) &&
      between (afterFrame a) (afterFrame b) (afterFrame z)) = true ↔
      onSegment (r a) (r b) (r z) = true := by
    simp only [onSegment, decide_eq_true_eq, r, realPoint, readPoint,
      GeometricTravelingSalesman.point, Bool.and_eq_true, between_iff, ← Int.cast_min,
      ← Int.cast_max, Int.cast_le]
    tauto
  have hd : dirZ (readPoint a) (readPoint b) (readPoint z) = 0 ↔
      direction (r a) (r b) (r z) = 0 := by
    dsimp only [r]
    rw [← cast_dirZ]
    norm_cast
  simp only [onClosed, Bool.and_eq_true, cmp, decide_eq_true_eq]
  rw [and_assoc, ← Bool.and_eq_true, hbox, hd]
  exact ⟨fun h => mem_segment_of_direction_eq_zero h.1 h.2,
    fun h => ⟨direction_eq_zero_of_mem h, onSegment_of_mem h⟩⟩

private theorem onlyEndpoints_iff (a b c d : Word)
    (hne : s(realPoint (readPoint a), realPoint (readPoint b)) ≠
      s(realPoint (readPoint c), realPoint (readPoint d))) :
    onlyEndpoints a b c d = true ↔
      EndOnly (realPoint (readPoint a)) (realPoint (readPoint b))
        (realPoint (readPoint c)) (realPoint (readPoint d)) := by
  have hn (p q z : Word) : avoidsEndpoint p q z = true ↔
      (realPoint (readPoint z) ∈ segment ℝ (realPoint (readPoint p)) (realPoint (readPoint q)) →
        realPoint (readPoint z) = realPoint (readPoint p) ∨
        realPoint (readPoint z) = realPoint (readPoint q)) := by
    simp only [avoidsEndpoint, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      onClosed_iff, decide_eq_true_eq, realPoint_injective.eq_iff]
    tauto
  let r (p : Word) := realPoint (readPoint p)
  have hs (p q z w : Word) :
      straddlesZ (dirZ (readPoint p) (readPoint q) (readPoint z))
        (dirZ (readPoint p) (readPoint q) (readPoint w)) = true ↔
      Straddles (direction (r p) (r q) (r z)) (direction (r p) (r q) (r w)) := by
    simp [straddlesZ, r, cmp, Straddles, ← cast_dirZ]
    tauto
  rw [endOnly_iff hne]
  simp only [onlyEndpoints, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, hs, hn]
  tauto

private theorem polyOnlyEndpoints {a b c d : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) (hd : IsPolyTime d) :
    IsPolyTime fun s => onlyEndpoints (a s) (b s) (c s) (d s) := by
  have hbetween {p q z : Word → Word} (hp : IsPolyTime p) (hq : IsPolyTime q) (hz : IsPolyTime z) :
      IsPolyTime fun s => between (p s) (q s) (z s) := by
    have notLt {u v : Word → Word} (hu : IsPolyTime u) (hv : IsPolyTime v) :=
      polyNotB (polyCoordCmp .lt hu hv)
    exact combine Bool.or (combine Bool.and (notLt hz hp) (notLt hq hz))
      (combine Bool.and (notLt hz hq) (notLt hp hz))
  have hend {p q z : Word → Word} (hp : IsPolyTime p) (hq : IsPolyTime q) (hz : IsPolyTime z) :
      IsPolyTime fun s => avoidsEndpoint (p s) (q s) (z s) := by
    have hbox (f : Word → Word) (hf : IsPolyTime f) :=
      hbetween (hp.comp hf) (hq.comp hf) (hz.comp hf)
    have hon := combine Bool.and
      (combine Bool.and (polyDirCmp .eq hp hq hz) (hbox _ polyFirstFrame)) (hbox _ polyAfterFrame)
    exact combine Bool.or (combine Bool.or (polyNotB hon) (polyPointEq hz hp)) (polyPointEq hz hq)
  have hstr {p q z w : Word → Word} (hp : IsPolyTime p) (hq : IsPolyTime q) (hz : IsPolyTime z)
      (hw : IsPolyTime w) := combine Bool.or
    (combine Bool.and (polyDirCmp .lt hp hq hz) (polyDirCmp .gt hp hq hw))
    (combine Bool.and (polyDirCmp .gt hp hq hz) (polyDirCmp .lt hp hq hw))
  exact combine Bool.and (polyNotB (combine Bool.and (hstr hc hd ha hb) (hstr ha hb hc hd)))
    (combine Bool.and (combine Bool.and (combine Bool.and (hend hc hd ha) (hend hc hd hb))
      (hend ha hb hc)) (hend ha hb hd))

/-! ### The certificate verifier -/

open BanksWinner (nodupRaw nodupRaw_pair polyNodupRaw)
open IrredundanceNumberBipartite (allF_iff)

private def pack (a b : Word) : Word := delimit a ++ b

private def reverseEdge (e : Word) : Word := pack (afterFrame e) (firstFrame e)

private def inEdges (es e : Word) : Bool :=
  anyF (fun a b => decide (readPair a = readPair b)) e es

private def checkEdge (c e : Word) : Bool :=
  decide ((readPair e).1 < decodeNat (firstFrame c)) &&
    decide ((readPair e).2 < decodeNat (firstFrame c)) &&
    !decide ((readPair e).1 = (readPair e).2) && !inEdges (afterFrame c) (reverseEdge e)

private def distinctPoints (ps a b : Word) : Bool :=
  decide (decodeNat a = decodeNat b) ||
    !decide (readPoint (frameAt a ps) = readPoint (frameAt b ps))

private def compatibleRaw (ps e f : Word) : Bool :=
  decide (readPair e = readPair f) || decide (readPair e = readPair (reverseEdge f)) ||
    onlyEndpoints (frameAt (firstFrame e) ps) (frameAt (afterFrame e) ps)
      (frameAt (firstFrame f) ps) (frameAt (afterFrame f) ps)

private def covered (c a b : Word) : Bool :=
  let e := pack a b
  let es := afterFrame c
  decide (decodeNat a = decodeNat b) || inEdges es e || inEdges es (reverseEdge e) ||
    !allF (fun k f => compatibleRaw (firstFrame k) (afterFrame k) f) (pack (firstFrame c) e) es

private def crossAll (P : Word → Word → Word → Bool) (c xs ys : Word) : Bool :=
  allF (fun ctx x => allF (fun u y => P (firstFrame u) (afterFrame u) y)
    (pack (firstFrame ctx) x) (afterFrame ctx)) (pack c ys) xs

-- Bound the loop by the coordinate payload length, even for a malformed input
-- with a very large binary vertex count.
private def indices (ps : Word) : Word :=
  (List.range ps.length).flatMap fun j =>
    if frameLt (encodeNat j) ps then delimit (encodeNat j) else []

private def checkRaw (x w : Word) : Bool :=
  let n := firstFrame x
  let E := firstFrame (afterFrame x)
  let ps := afterFrame (afterFrame x)
  let js := indices ps
  (nodupRaw false E && allF checkEdge (pack n E) E &&
    frameCountEq n ps && crossAll distinctPoints ps js js) &&
    (allF inEdges E w && crossAll compatibleRaw ps w w && crossAll covered (pack ps w) js js)

private def verify (p : Word × Word) : Bool :=
  (bitDecode (α := ConstrainedTriangulationInstance) p.1).isSome &&
    (bitDecode (α := List Edge) p.2).isSome && checkRaw p.1 p.2

private theorem polyCrossAll {P : Word → Word → Word → Bool}
    (hP : IsPolyTime fun s =>
      P (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)))
    {c xs ys : Word → Word} (hc : IsPolyTime c) (hx : IsPolyTime xs) (hy : IsPolyTime ys) :
    IsPolyTime fun s => crossAll P (c s) (xs s) (ys s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have htest : IsPolyTime fun s =>
      P (firstFrame (firstFrame s)) (afterFrame (firstFrame s)) (afterFrame s) := by
    convert (polyPack (f.comp f) (polyPack (f.comp g) g)).comp hP using 2 with s
    simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit]
  have hinner : IsPolyTime fun s => allF (fun u y => P (firstFrame u) (afterFrame u) y)
      (pack (firstFrame (firstFrame s)) (afterFrame s)) (afterFrame (firstFrame s)) :=
    polyAllF (P := fun u y => P (firstFrame u) (afterFrame u) y) htest
      (polyPack (f.comp f) g) (f.comp g)
  exact polyAllF (P := fun k x => allF (fun u y => P (firstFrame u) (afterFrame u) y)
    (pack (firstFrame k) x) (afterFrame k)) hinner (polyPack hc hy) hx

private theorem polyIndices : IsPolyTime indices := by
  have hid : IsPolyTime (id : Word → Word) := polyDecode polyEncode
  have hj : IsPolyTime fun s => delimit (encodeNat (firstFrame s).length) :=
    polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength
  have hn : IsPolyTime fun s => encodeNat (firstFrame s).length := by
    have h (p : Word) : firstFrame (delimit p) = p := by simpa using firstFrame_delimit p []
    simpa only [Function.comp_def, h] using hj.comp polyFirstFrame
  have h := polyTabulate (n := id) (c := id) hid hid
    (f := fun j ps =>
      if frameLt (encodeNat j.length) ps then delimit (encodeNat j.length) else [])
    (polyIte (polyFrameLt hn polyAfterFrame) hj (polyConst []))
  convert h using 2 with ps
  simp only [indices, id_eq, List.length_replicate]

private theorem polyEdgeEq {e f : Word → Word} (he : IsPolyTime e) (hf : IsPolyTime f) :
    IsPolyTime fun s => decide (readPair (e s) = readPair (f s)) := by
  convert combine Bool.and (polyNatEq (he.comp polyFirstFrame) (hf.comp polyFirstFrame))
    (polyNatEq (he.comp polyAfterFrame) (hf.comp polyAfterFrame)) using 2 with s
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Function.comp_apply, readPair, Prod.ext_iff]

private theorem polyInEdges {es e : Word → Word} (hs : IsPolyTime es) (he : IsPolyTime e) :
    IsPolyTime fun s => inEdges (es s) (e s) :=
  polyAnyF (polyEdgeEq polyFirstFrame polyAfterFrame) he hs

private theorem polyReverse {e : Word → Word} (he : IsPolyTime e) :
    IsPolyTime fun s => reverseEdge (e s) :=
  polyPack (he.comp polyAfterFrame) (he.comp polyFirstFrame)

private theorem polyCompatible {p e f : Word → Word} (hp : IsPolyTime p) (he : IsPolyTime e)
    (hf : IsPolyTime f) : IsPolyTime fun s => compatibleRaw (p s) (e s) (f s) :=
  combine Bool.or (combine Bool.or (polyEdgeEq he hf) (polyEdgeEq he (polyReverse hf)))
    (polyOnlyEndpoints
      (polyFrameAt (he.comp polyFirstFrame) hp) (polyFrameAt (he.comp polyAfterFrame) hp)
      (polyFrameAt (hf.comp polyFirstFrame) hp) (polyFrameAt (hf.comp polyAfterFrame) hp))

private theorem polyCheckRaw {x w : Word → Word} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => checkRaw (x s) (w s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have n := hx.comp f
  have E := (hx.comp g).comp f
  have ps := (hx.comp g).comp g
  have js := ps.comp polyIndices
  have hcheck : IsPolyTime fun s => checkEdge (firstFrame s) (afterFrame s) := by
    have ea := g.comp f
    have eb := g.comp g
    exact combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt ea (f.comp f))
      (polyNatLt eb (f.comp f))) (polyNotB (polyNatEq ea eb)))
      (polyNotB (polyInEdges (f.comp g) (polyReverse g)))
  have hdistinct : IsPolyTime fun s =>
      distinctPoints (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNatEq (g.comp f) (g.comp g))
      (polyNotB (polyPointEq (polyFrameAt (g.comp f) f) (polyFrameAt (g.comp g) f)))
  have hcovered : IsPolyTime fun s =>
      covered (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have u := g.comp f
    have v := g.comp g
    have edge := polyPack u v
    have es := f.comp g
    have pts := f.comp f
    exact combine Bool.or (combine Bool.or (combine Bool.or (polyNatEq u v)
      (polyInEdges es edge)) (polyInEdges es (polyReverse edge)))
      (polyNotB (polyAllF (P := fun k e => compatibleRaw (firstFrame k) (afterFrame k) e)
        (polyCompatible (f.comp f) (f.comp g) g) (polyPack pts edge) es))
  exact combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (polyNodupRaw false E)
      (polyAllF (P := checkEdge) hcheck (polyPack n E) E)) (polyFrameCountEq n ps))
      (polyCrossAll (P := distinctPoints) hdistinct ps js js))
    (combine Bool.and (combine Bool.and (polyAllF (P := inEdges) (polyInEdges f g) E hw)
      (polyCrossAll (P := compatibleRaw) (polyCompatible f (g.comp f) (g.comp g)) ps hw hw))
      (polyCrossAll (P := covered) hcovered (polyPack ps hw) js js))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have ins : PolyDecodable ConstrainedTriangulationInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list pair)
        (polyDecodable_list (polyDecodable_prod pair pair)))
  refine polyFromRaw (combine Bool.and (combine Bool.and (ins _ hx)
    (polyDecodable_list pair _ hw)) (polyCheckRaw hx hw)) fun ⟨a, b⟩ => ?_
  have h : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [h, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Correctness on decoded instances -/

private theorem crossAll_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : Word → Word → Word → Bool} {Q : α → β → Prop} {c x y : Word}
    {xs : List α} {ys : List β} (hx : bitDecode x = some xs) (hy : bitDecode y = some ys)
    (h : ∀ a ∈ xs, ∀ b ∈ ys, ∀ u v, bitDecode u = some a → bitDecode v = some b →
      (P c u v = true ↔ Q a b)) :
    crossAll P c x y = true ↔ ∀ a ∈ xs, ∀ b ∈ ys, Q a b := by
  unfold crossAll
  apply allF_iff hx
  intro u a ha hu
  simp only [pack, firstFrame_delimit, afterFrame_delimit]
  apply allF_iff hy
  intro v b hb hv
  simpa only [pack, firstFrame_delimit, afterFrame_delimit] using h a ha b hb u v hu hv

private theorem indices_decode {p : Word} {ps : List Coord} (hp : bitDecode p = some ps) :
    bitDecode (indices p) = some (List.range ps.length) := by
  have hlen := decoded_list_length_le hp
  have hFlat : ∀ (k : ℕ), ps.length ≤ k → (List.range k).flatMap
      (fun j => if j < ps.length then delimit (encodeNat j) else []) =
        (List.range ps.length).flatMap (fun j => delimit (encodeNat j)) := by
    intro k hkn
    induction k with
    | zero =>
      have hz : ps.length = 0 := by omega
      simp [hz]
    | succ k ih =>
      by_cases hk : k < ps.length
      · have hn : k + 1 = ps.length := by omega
        rw [hn]
        apply List.flatMap_congr
        intro j hj
        simp [List.mem_range.mp hj]
      · rw [List.range_succ, List.flatMap_append]
        simpa [hk] using ih (by omega)
  have h : indices p = bitEncode (List.range ps.length) := by
    unfold indices
    simp only [frameLt_decode hp, decode_encodeNat, decide_eq_true_eq, hFlat _ hlen]
    change _ = (((List.range ps.length).map bitEncode).map delimit).flatten
    simp [List.flatMap_def, List.map_map, Function.comp_def]
  rw [h, bitDecode_bitEncode]

@[simp] private theorem first_pack (a b : Word) : firstFrame (pack a b) = a :=
  firstFrame_delimit a b

@[simp] private theorem after_pack (a b : Word) : afterFrame (pack a b) = b :=
  afterFrame_delimit a b

@[simp] private theorem readPair_pack (a b : Word) :
    readPair (pack a b) = (decodeNat a, decodeNat b) := by
  simp [readPair]

@[simp] private theorem readPair_reverse (e : Word) :
    readPair (reverseEdge e) = (readPair e).swap := by
  rw [reverseEdge, readPair_pack]
  rfl

private theorem inEdges_iff {es : List Edge} {E : Word} (he : bitDecode E = some es) (e : Word) :
    inEdges E e = true ↔ readPair e ∈ es := by
  rw [inEdges, anyF_decode (Q := fun f => decide (readPair e = f)) he
    (fun _ _ hf => by rw [readPair_decode hf])]
  simp only [List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨f, hf, h⟩ => h.symm ▸ hf, fun h => ⟨_, h, rfl⟩⟩

private noncomputable def pointAt (i : ConstrainedTriangulationInstance) (j : ℕ) : ℝ × ℝ :=
  realPoint (GeometricTravelingSalesman.point (i.2.2.getD j ((0, 0), (0, 0))))

private theorem frameAt_point {i : ConstrainedTriangulationInstance} {p j : Word}
    (hp : bitDecode p = some i.2.2) (hj : decodeNat j < i.2.2.length) :
    realPoint (readPoint (frameAt j p)) = pointAt i (decodeNat j) := by
  rw [readPoint_decode (frameAt_decode hp hj), pointAt, List.getD_eq_getElem _ _ hj]

private def EdgeInRange (n : ℕ) (e : Edge) : Prop := e.1 < n ∧ e.2 < n

private def Compatible (i : ConstrainedTriangulationInstance) (e f : Edge) : Prop :=
  s(e.1, e.2) = s(f.1, f.2) ∨
    EndOnly (pointAt i e.1) (pointAt i e.2) (pointAt i f.1) (pointAt i f.2)

private theorem compatibleRaw_iff {i : ConstrainedTriangulationInstance} {p e f : Word}
    (hp : bitDecode p = some i.2.2) (hw : WellFormed i)
    (he : EdgeInRange i.1 (readPair e)) (hf : EdgeInRange i.1 (readPair f)) :
    compatibleRaw p e f = true ↔ Compatible i (readPair e) (readPair f) := by
  have hn := hw.2.1
  have inRange {j : ℕ} (hj : j < i.1) : j < i.2.2.length := hn.symm ▸ hj
  have mapInj {u v : ℕ} (hu : u < i.1) (hv : v < i.1) (h : pointAt i u = pointAt i v) : u = v :=
    congrArg Fin.val (hw.2.2 (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) (realPoint_injective h))
  have hsame : (readPair e = readPair f ∨ readPair e = (readPair f).swap) ↔
      s((readPair e).1, (readPair e).2) = s((readPair f).1, (readPair f).2) := by
    simp [Prod.ext_iff]
  simp only [compatibleRaw, Bool.or_eq_true, decide_eq_true_eq, readPair_reverse, Compatible, hsame]
  by_cases h : s((readPair e).1, (readPair e).2) = s((readPair f).1, (readPair f).2)
  · simp [h]
  · have h₁ := frameAt_point hp (j := firstFrame e) (inRange he.1)
    have h₂ := frameAt_point hp (j := afterFrame e) (inRange he.2)
    have h₃ := frameAt_point hp (j := firstFrame f) (inRange hf.1)
    have h₄ := frameAt_point hp (j := afterFrame f) (inRange hf.2)
    have hreal : s(pointAt i (readPair e).1, pointAt i (readPair e).2) ≠
        s(pointAt i (readPair f).1, pointAt i (readPair f).2) := by
      intro hs
      apply h
      rw [Sym2.eq_iff] at hs ⊢
      exact hs.imp (fun h => ⟨mapInj he.1 hf.1 h.1, mapInj he.2 hf.2 h.2⟩)
        (fun h => ⟨mapInj he.1 hf.2 h.1, mapInj he.2 hf.1 h.2⟩)
    have hc := onlyEndpoints_iff (frameAt (firstFrame e) p) (frameAt (afterFrame e) p)
      (frameAt (firstFrame f) p) (frameAt (afterFrame f) p)
      (by simpa only [h₁, h₂, h₃, h₄, readPair] using hreal)
    simp only [h, false_or]
    simpa only [h₁, h₂, h₃, h₄, readPair] using hc

private theorem compatible_comm (i : ConstrainedTriangulationInstance) (e f : Edge) :
    Compatible i e f ↔ Compatible i f e := by
  simp only [Compatible, EndOnly]
  rw [eq_comm, Set.inter_comm (segment ℝ (pointAt i e.1) (pointAt i e.2)),
    Set.inter_comm ({pointAt i e.1, pointAt i e.2} : Set (ℝ × ℝ))]

private theorem compatible_swap (i : ConstrainedTriangulationInstance) (e f : Edge) :
    Compatible i e.swap f ↔ Compatible i e f := by
  simp only [Compatible, EndOnly, Prod.fst_swap, Prod.snd_swap]
  rw [segment_symm ℝ (pointAt i e.2) (pointAt i e.1), Set.pair_comm (pointAt i e.2),
    Sym2.eq_swap (a := e.2) (b := e.1)]

private theorem compatible_right_swap (i : ConstrainedTriangulationInstance) (e f : Edge) :
    Compatible i e f.swap ↔ Compatible i e f := by
  rw [compatible_comm i e f.swap, compatible_swap, compatible_comm]

open Cslib.Complexity.Karp (edgeGraph)

private theorem geometry_graph_iff {i : ConstrainedTriangulationInstance}
    {T : SimpleGraph (Fin i.1)} :
    SegmentsMeetAtEndpoints i T ↔
      ∀ ⦃a b c d⦄, T.Adj a b → T.Adj c d → Compatible i (a.val, b.val) (c.val, d.val) := by
  have eqv (a b c d : Fin i.1) : s(a.val, b.val) = s(c.val, d.val) ↔ s(a, b) = s(c, d) := by
    simp [Fin.ext_iff]
  have point_eq (v : Fin i.1) : pointAt i v.val = point i v := rfl
  simp only [SegmentsMeetAtEndpoints, Compatible, EndOnly, point_eq, ← segment_eq, eqv]
  classical
  constructor
  · intro h a b c d hab hcd
    exact or_iff_not_imp_left.mpr (h hab hcd)
  · intro h a b c d hab hcd hd
    exact (h hab hcd).resolve_left hd

private theorem graph_adj_iff {n : ℕ} {L : List Edge} {a b : Fin n} :
    (edgeGraph n L).Adj a b ↔ a ≠ b ∧ ((a.val, b.val) ∈ L ∨ (b.val, a.val) ∈ L) := Iff.rfl

private theorem edge_checks_iff {i : ConstrainedTriangulationInstance} {ps w : Word} {L : List Edge}
    (hp : bitDecode ps = some i.2.2) (hw : WellFormed i) (hL : bitDecode w = some L)
    (hb : ∀ e ∈ L, EdgeInRange i.1 e ∧ e.1 ≠ e.2) :
    crossAll compatibleRaw ps w w = true ↔ SegmentsMeetAtEndpoints i (edgeGraph i.1 L) := by
  have hc : crossAll compatibleRaw ps w w = true ↔ ∀ e ∈ L, ∀ f ∈ L, Compatible i e f := by
    apply crossAll_iff hL hL
    intro e he f hf u v hu hv
    have h₁ := readPair_decode hu
    have h₂ := readPair_decode hv
    rw [compatibleRaw_iff hp hw (e := u) (f := v)
      (h₁.symm ▸ (hb e he).1) (h₂.symm ▸ (hb f hf).1), h₁, h₂]
  rw [hc, geometry_graph_iff]
  constructor
  · intro h a b c d hab hcd
    rcases (graph_adj_iff.mp hab).2 with hab | hab <;>
      rcases (graph_adj_iff.mp hcd).2 with hcd | hcd
    · exact h _ hab _ hcd
    · exact (compatible_right_swap i (a.val, b.val) (c.val, d.val)).mp (h _ hab _ hcd)
    · exact (compatible_swap i (a.val, b.val) (c.val, d.val)).mp (h _ hab _ hcd)
    · exact (compatible_swap i (a.val, b.val) (c.val, d.val)).mp
        ((compatible_right_swap i (b.val, a.val) (c.val, d.val)).mp (h _ hab _ hcd))
  · intro h e he f hf
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hb e he
    obtain ⟨⟨h₄, h₅⟩, h₆⟩ := hb f hf
    let a : Fin i.1 := ⟨e.1, h₁⟩
    let b : Fin i.1 := ⟨e.2, h₂⟩
    let c : Fin i.1 := ⟨f.1, h₄⟩
    let d : Fin i.1 := ⟨f.2, h₅⟩
    exact h (graph_adj_iff.mpr ⟨show a ≠ b from mt (congrArg Fin.val) h₃, Or.inl he⟩)
      (graph_adj_iff.mpr ⟨show c ≠ d from mt (congrArg Fin.val) h₆, Or.inl hf⟩)

private def Saturated (i : ConstrainedTriangulationInstance) (T : SimpleGraph (Fin i.1)) : Prop :=
  ∀ a b : Fin i.1, a ≠ b →
    (∀ c d : Fin i.1, T.Adj c d → Compatible i (a.val, b.val) (c.val, d.val)) → T.Adj a b

private theorem maximal_iff {i : ConstrainedTriangulationInstance} {T : SimpleGraph (Fin i.1)} :
    Maximal (SegmentsMeetAtEndpoints i) T ↔ SegmentsMeetAtEndpoints i T ∧ Saturated i T := by
  constructor
  · intro h
    refine ⟨h.1, fun a b hab good => ?_⟩
    let U : SimpleGraph (Fin i.1) := T ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
    have adj {c d} (hc : U.Adj c d) : T.Adj c d ∨ s(c, d) = s(a, b) := by
      simp only [U, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
        Set.mem_singleton_iff] at hc
      exact hc.imp id And.left
    have step {x y c d : Fin i.1} (he : s(x, y) = s(a, b)) (hc : T.Adj c d) :
        Compatible i (x.val, y.val) (c.val, d.val) := by
      rcases Sym2.eq_iff.mp he with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]
        exact good c d hc
      · rw [hx, hy]
        exact (compatible_swap i (a.val, b.val) (c.val, d.val)).mpr (good c d hc)
    have hU : SegmentsMeetAtEndpoints i U := geometry_graph_iff.mpr fun {x y c d} hx hc => by
      rcases adj hx with hx | hx <;> rcases adj hc with hc | hc
      · exact geometry_graph_iff.mp h.1 hx hc
      · exact (compatible_comm i _ _).mpr (step hc hx)
      · exact step hx hc
      · exact Or.inl (congrArg (Sym2.map Fin.val) (hx.trans hc.symm))
    exact h.2 hU le_sup_left (Or.inr ⟨rfl, hab⟩)
  · rintro ⟨hT, hsat⟩
    refine ⟨hT, fun U hU hle a b hab => ?_⟩
    exact hsat a b hab.ne (fun c d hc => geometry_graph_iff.mp hU hab (hle hc))

private theorem covered_iff {i : ConstrainedTriangulationInstance} {p w : Word} {L : List Edge}
    (hp : bitDecode p = some i.2.2) (hw : WellFormed i) (hL : bitDecode w = some L)
    (hb : ∀ e ∈ L, EdgeInRange i.1 e ∧ e.1 ≠ e.2) :
    crossAll covered (pack p w) (indices p) (indices p) = true ↔ Saturated i (edgeGraph i.1 L) := by
  let OK (a b : ℕ) := a = b ∨ (a, b) ∈ L ∨ (b, a) ∈ L ∨ ¬ ∀ f ∈ L, Compatible i (a, b) f
  have hh : crossAll covered (pack p w) (indices p) (indices p) = true ↔
      ∀ a ∈ List.range i.2.2.length, ∀ b ∈ List.range i.2.2.length, OK a b := by
    apply crossAll_iff (indices_decode hp) (indices_decode hp)
    intro a ha b hb' u v hu hv
    have eu : decodeNat u = a := Option.some.inj hu
    have ev : decodeNat v = b := Option.some.inj hv
    have hcompat : allF (fun k f => compatibleRaw (firstFrame k) (afterFrame k) f)
        (pack p (pack u v)) w = true ↔ ∀ f ∈ L, Compatible i (a, b) f := by
      apply allF_iff hL
      intro f e he hef
      have h₁ : readPair (pack u v) = (a, b) := by simp [eu, ev]
      have h₂ := readPair_decode hef
      have h₃ : EdgeInRange i.1 (a, b) :=
        ⟨hw.2.1 ▸ List.mem_range.mp ha, hw.2.1 ▸ List.mem_range.mp hb'⟩
      simp only [first_pack, after_pack]
      rw [compatibleRaw_iff hp hw (e := pack u v) (f := f)
        (h₁.symm ▸ h₃) (h₂.symm ▸ (hb e he).1), h₁, h₂]
    simp only [covered, first_pack, after_pack, Bool.or_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, decide_eq_true_eq, inEdges_iff hL, readPair_reverse, readPair_pack,
      eu, ev, Prod.swap_prod_mk]
    rw [hcompat]
    unfold OK
    tauto
  rw [hh]
  simp only [List.mem_range, hw.2.1]
  have htest (a b : Fin i.1) : (∀ f ∈ L, Compatible i (a.val, b.val) f) ↔
      ∀ c d : Fin i.1, (edgeGraph i.1 L).Adj c d → Compatible i (a.val, b.val) (c.val, d.val) := by
    constructor
    · intro h c d hcd
      rcases (graph_adj_iff.mp hcd).2 with hcd | hcd
      · exact h _ hcd
      · exact (compatible_right_swap i (a.val, b.val) (c.val, d.val)).mp (h _ hcd)
    · intro h e he
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hb e he
      exact h ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ (graph_adj_iff.mpr ⟨mt (congrArg Fin.val) h₃, Or.inl he⟩)
  have local_iff (a b : Fin i.1) : OK a.val b.val ↔
      (a ≠ b → (∀ c d : Fin i.1, (edgeGraph i.1 L).Adj c d →
        Compatible i (a.val, b.val) (c.val, d.val)) → (edgeGraph i.1 L).Adj a b) := by
    classical
    simp only [OK, htest a b, graph_adj_iff, ← Fin.ext_iff]
    tauto
  exact ⟨fun h a b => (local_iff a b).mp (h _ a.isLt _ b.isLt),
    fun h a ha b hb' => (local_iff ⟨a, ha⟩ ⟨b, hb'⟩).mpr (h _ _)⟩

private theorem distinct_iff {i : ConstrainedTriangulationInstance} {p : Word}
    (hp : bitDecode p = some i.2.2) (hlen : i.2.2.length = i.1) :
    crossAll distinctPoints p (indices p) (indices p) = true ↔ Function.Injective (coord i) := by
  have h : crossAll distinctPoints p (indices p) (indices p) = true ↔
      ∀ a ∈ List.range i.2.2.length, ∀ b ∈ List.range i.2.2.length,
        a = b ∨ pointAt i a ≠ pointAt i b := by
    apply crossAll_iff (indices_decode hp) (indices_decode hp)
    intro a ha b hb u v hu hv
    have eu : decodeNat u = a := Option.some.inj hu
    have ev : decodeNat v = b := Option.some.inj hv
    have h₁ := frameAt_point hp (j := u) (eu.symm ▸ List.mem_range.mp ha)
    have h₂ := frameAt_point hp (j := v) (ev.symm ▸ List.mem_range.mp hb)
    simp only [distinctPoints, Bool.or_eq_true, eu, ev, decide_eq_true_eq,
      Bool.not_eq_true', ← Bool.not_eq_true, ← realPoint_injective.eq_iff, h₁, h₂]
  rw [h]
  simp only [List.mem_range, hlen]
  constructor
  · intro h a b hab
    have e : pointAt i a.val = pointAt i b.val := congrArg realPoint hab
    exact Fin.ext ((h _ a.isLt _ b.isLt).resolve_right fun hne => hne e)
  · intro h a ha b hb
    exact or_iff_not_imp_right.mpr (fun he => congrArg Fin.val
      (h (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) (realPoint_injective (not_not.mp he))))

private theorem checkRaw_iff {x w : Word} {i : ConstrainedTriangulationInstance} {L : List Edge}
    (hx : bitDecode x = some i) (hL : bitDecode w = some L) :
    checkRaw x w = true ↔
      WellFormed i ∧ L ⊆ i.2.1 ∧ Maximal (SegmentsMeetAtEndpoints i) (edgeGraph i.1 L) := by
  obtain ⟨hn, hpairs⟩ := decode_pair_fields hx
  obtain ⟨he, hp⟩ := decode_pair_fields hpairs
  have hnum : decodeNat (firstFrame x) = i.1 := Option.some.inj hn
  let E := firstFrame (afterFrame x)
  let p := afterFrame (afterFrame x)
  change bitDecode E = some i.2.1 at he
  change bitDecode p = some i.2.2 at hp
  have hec : allF checkEdge (pack (firstFrame x) E) E = true ↔
      ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1 := by
    apply allF_iff he
    intro f e _ hf
    simp only [checkEdge, first_pack, after_pack, Bool.and_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, decide_eq_true_eq, inEdges_iff he, readPair_reverse, readPair_decode hf,
      hnum]
    tauto
  have hsub : allF inEdges E w = true ↔ L ⊆ i.2.1 := by
    apply allF_iff hL
    intro f _ _ hf
    rw [inEdges_iff he, readPair_decode hf]
  simp only [checkRaw, ← show E = firstFrame (afterFrame x) from rfl,
    ← show p = afterFrame (afterFrame x) from rfl, Bool.and_eq_true,
    nodupRaw_pair he, decide_eq_true_eq, frameCountEq_decode hp, hnum, hec, hsub]
  have bridge (hw : WellFormed i) (h : L ⊆ i.2.1) :
      (crossAll compatibleRaw p w w = true ∧
        crossAll covered (pack p w) (indices p) (indices p) = true) ↔
      Maximal (SegmentsMeetAtEndpoints i) (edgeGraph i.1 L) := by
    have hb (e : Edge) (he' : e ∈ L) : EdgeInRange i.1 e ∧ e.1 ≠ e.2 := by
      obtain ⟨h₁, h₂, h₃, _⟩ := hw.1.2 e (h he')
      exact ⟨⟨h₁, h₂⟩, h₃⟩
    rw [maximal_iff, edge_checks_iff hp hw hL hb, covered_iff hp hw hL hb]
  constructor
  · rintro ⟨⟨⟨⟨hd, hec⟩, hlen⟩, hdist⟩, ⟨hsub, hgood⟩, hmax⟩
    have hw : WellFormed i := ⟨⟨hd, hec⟩, hlen, (distinct_iff hp hlen).mp hdist⟩
    exact ⟨hw, hsub, (bridge hw hsub).mp ⟨hgood, hmax⟩⟩
  · rintro ⟨hw, hsub, hmax⟩
    obtain ⟨hgood, hsat⟩ := (bridge hw hsub).mpr hmax
    exact ⟨⟨⟨⟨hw.1.1, hw.1.2⟩, hw.2.1⟩, (distinct_iff hp hw.2.1).mpr hw.2.2⟩,
      ⟨hsub, hgood⟩, hsat⟩

private theorem certificate {i : ConstrainedTriangulationInstance}
    {T : SimpleGraph (Fin i.1)} (hT : T ≤ Graph i) :
    ∃ L : List Edge, L.Sublist i.2.1 ∧ edgeGraph i.1 L = T := by
  classical
  let pick (e : Edge) := if ha : e.1 < i.1 then
    if hb : e.2 < i.1 then decide (T.Adj ⟨e.1, ha⟩ ⟨e.2, hb⟩) else false else false
  let L := i.2.1.filter pick
  refine ⟨L, List.filter_sublist, ?_⟩
  ext a b
  have mf (a b : Fin i.1) : (a.val, b.val) ∈ L ↔ (a.val, b.val) ∈ i.2.1 ∧ T.Adj a b := by
    simp [L, pick, a.isLt, b.isLt]
  rw [graph_adj_iff, mf, mf]
  constructor
  · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    rcases (graph_adj_iff.mp (hT h)).2 with he | he
    · exact ⟨h.ne, Or.inl ⟨he, h⟩⟩
    · exact ⟨h.ne, Or.inr ⟨he, h.symm⟩⟩

private theorem witnessBound {x : Word} {i : ConstrainedTriangulationInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {L : List Edge} (hL : L.Sublist i.2.1) :
    (bitEncode L).length ≤ (Polynomial.C 9 * (Polynomial.X + 1)^2).eval x.length := by
  have he := decoded_middle_list_length_le hx
  have hcoords := (decode_pair_fields (decode_pair_fields hx).2).2
  have hi : i.1 ≤ x.length := by
    rw [← hw.2.1]
    exact (decoded_list_length_le hcoords).trans
      ((length_afterFrame_le (afterFrame x)).trans (length_afterFrame_le x))
  have hsize (k : ℕ) (hk : k < i.1) : k.size ≤ x.length :=
    Nat.size_le.mpr ((hk.trans_le hi).trans Nat.lt_two_pow_self)
  have hb (e : Edge) (hm : e ∈ L) : (bitEncode e).length ≤ 3 * x.length + 1 := by
    have ⟨h₁, h₂, _⟩ := hw.1.2 e (hL.subset hm)
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := hsize e.1 h₁
    have := hsize e.2 h₂
    omega
  have h := MaximumWeightConnectedSubgraph.length_encode_list_le _ L hb
  have h' := h.trans (Nat.mul_le_mul_right _ (hL.length_le.trans he))
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  nlinarith

/-- **CONSTRAINED TRIANGULATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem constrainedTriangulation_mem_NP :
    constrainedTriangulationDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 9 * (Polynomial.X + 1)^2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ConstrainedTriangulationInstance) x with
  | none => simp [constrainedTriangulationDec, verify, hx]
  | some i =>
    simp only [constrainedTriangulationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, T, hT, hm⟩
      obtain ⟨L, hL, he⟩ := certificate hT
      refine ⟨bitEncode L, witnessBound hx hw hL, ?_⟩
      have hb := (checkRaw_iff hx (bitDecode_bitEncode L)).mpr ⟨hw, hL.subset, he.symm ▸ hm⟩
      simp [verify, hx, bitDecode_bitEncode, hb]
    · rintro ⟨w, -, h⟩
      simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true] at h
      obtain ⟨L, hd⟩ := Option.isSome_iff_exists.mp h.1
      obtain ⟨hw, hsub, hm⟩ := (checkRaw_iff hx hd).mp h.2
      refine ⟨hw, edgeGraph i.1 L, ?_, hm⟩
      intro a b hab
      obtain ⟨hne, h | h⟩ := graph_adj_iff.mp hab
      · exact graph_adj_iff.mpr ⟨hne, Or.inl (hsub h)⟩
      · exact graph_adj_iff.mpr ⟨hne, Or.inr (hsub h)⟩

end MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation
