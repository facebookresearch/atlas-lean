/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartialGridRecognitionDefs

import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure

/-!
# PARTIAL GRID GRAPH RECOGNITION belongs to NP

* `partialGridRecognition_mem_NP` proves membership in NP using a placement of the
  vertices incident to listed edges as the certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartialGridRecognition

open UnitLengthTreeGridEmbedding (UnitLengthTreeGridEmbeddingInstance Graph
  UnitLengthTreeGridEmbeddingFeasible)

section Helpers

open BitstringEncoding ComplexityTheory Computability StatMech.Lattice
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe)

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

-- Using the vertex labels themselves as colors reduces syntax and well-formedness
-- checking to the existing edge-list verifier.
private def colorInput (x : Bits) : Bits :=
  delimit (firstFrame x) ++ (delimit (afterFrame x) ++ firstFrame x)

private def wellFormedCheck (x : Bits) : Bool :=
  (bitDecode (α := UnitLengthTreeGridEmbeddingInstance) x).isSome &&
    GraphColoring.Verification.gcCheck (colorInput x) (afterFrame x)

private theorem polyWellFormedCheck : IsPolyTime wellFormedCheck := by
  have hc : IsPolyTime colorInput :=
    polyPack polyFirstFrame (polyPack polyAfterFrame polyFirstFrame)
  exact (polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) _ polyId).combine
      Bool.and ((polyPair hc polyAfterFrame).comp GraphColoring.Verification.isPolyTime_gcCheck)

private theorem identityColors {n : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es)) :
    GraphColoring.Verification.ok n n es es = true := by
  have hr : GraphColoring.Verification.recs es es = es.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using GraphColoring.Verification.recs_map es id
  simp only [GraphColoring.Verification.ok, beq_self_eq_true, true_and, Bool.and_eq_true, hr]
  refine ⟨⟨by by_cases h : n = 0 <;> simp [h], ?_⟩, ?_⟩
  · rw [List.all_eq_true, List.forall_mem_map]
    intro e he
    obtain ⟨h₁, h₂, hn, -⟩ := hw.2 e he
    exact (GraphColoring.Verification.single_iff _ _ _).2 ⟨h₁, h₂, h₁, h₂, hn, hn⟩
  · rw [GraphColoring.Verification.allPairs_iff, List.pairwise_map]
    refine hw.1.imp_of_mem fun {e f} he hf hne => ?_
    apply (GraphColoring.Verification.pairOk_iff _ _).2
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => (hw.2 e he).2.2.2 ?_,
      id, id, id, id⟩
    exact (show (e.2, e.1) = f from Prod.ext h.2 h.1) ▸ hf

private theorem decodePair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p r : Bits} {a : α} {b : β} (hp : bitDecode p = some a) (hr : bitDecode r = some b) :
    bitDecode (delimit p ++ r) = some (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (q, t) => match bitDecode (α := α) q, bitDecode (α := β) t with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  simp [hp, hr]

private theorem wellFormedCheck_iff {x : Bits} {i : UnitLengthTreeGridEmbeddingInstance}
    (hi : bitDecode x = some i) : wellFormedCheck x = true ↔ WellFormed i := by
  obtain ⟨n, es⟩ := i
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts hi
  have hc := decodePair hp (decodePair hr hp)
  simp only [wellFormedCheck, hi, Option.isSome_some, Bool.true_and, colorInput, firstFrame_delimit,
    afterFrame_delimit, GraphColoring.Verification.gcCheck, hc, hr]
  exact ⟨fun h => (GraphColoring.Verification.sound h).1, identityColors⟩

-- A record has one binary vertex label followed by two unary coordinates.
private def label (r : Bits) : ℕ := decodeNat (firstFrame r)
private def horizontal (r : Bits) : Bits := firstFrame (afterFrame r)
private def vertical (r : Bits) : Bits := afterFrame (afterFrame r)

private def site (r : Bits) (j : Fin 2) : ℤ :=
  if j = 0 then (horizontal r).length else (vertical r).length

private theorem site_eq_iff (r s : Bits) :
    site r = site s ↔ (horizontal r).length = (horizontal s).length ∧
      (vertical r).length = (vertical s).length := by
  constructor
  · intro h
    exact ⟨by simpa [site] using congrFun h 0, by simpa [site] using congrFun h 1⟩
  · rintro ⟨hx, hy⟩
    funext j
    simp [site, hx, hy]

private theorem grid_adj_iff (a b : Site 2) :
    (hypercubicLattice 2).Adj a b ↔
      (a 0 = b 0 ∧ (a 1 + 1 = b 1 ∨ b 1 + 1 = a 1)) ∨
      (a 1 = b 1 ∧ (a 0 + 1 = b 0 ∨ b 0 + 1 = a 0)) := by
  have unit (x y : ℤ) : (x - y).natAbs = 1 ↔ x + 1 = y ∨ y + 1 = x := by
    change (x - y).natAbs = (1 : ℤ).natAbs ↔ _
    rw [Int.natAbs_eq_iff]
    omega
  simp only [hypercubicLattice_adj, Fin.sum_univ_two]
  rw [show ∀ m n : ℕ, m + n = 1 ↔ (m = 0 ∧ n = 1) ∨ (n = 0 ∧ m = 1) by omega]
  simp [unit, sub_eq_zero]

private def lengthEq (a b : Bits) : Bool := decide (a.length = b.length)
private def nextLength (a b : Bits) : Bool := decide (a.length + 1 = b.length)

private def compatible (a b : Bits) : Bool :=
  decide (label a = label b) == (lengthEq (horizontal a) (horizontal b) &&
    lengthEq (vertical a) (vertical b))

private theorem compatible_iff (a b : Bits) :
    compatible a b = true ↔ (label a = label b ↔ site a = site b) := by
  rw [compatible, beq_iff_eq, Bool.eq_iff_iff]
  simp [lengthEq, site_eq_iff]

private def neighbours (a b : Bits) : Bool :=
  (lengthEq (horizontal a) (horizontal b) &&
    (nextLength (vertical a) (vertical b) || nextLength (vertical b) (vertical a))) ||
  (lengthEq (vertical a) (vertical b) &&
    (nextLength (horizontal a) (horizontal b) || nextLength (horizontal b) (horizontal a)))

private theorem neighbours_iff (a b : Bits) :
    neighbours a b = true ↔ (hypercubicLattice 2).Adj (site a) (site b) := by
  rw [grid_adj_iff]
  have h (m n : ℕ) : (m : ℤ) + 1 = n ↔ m + 1 = n := by omega
  simp [neighbours, lengthEq, nextLength, site, h]

private def matchEdge (e a b : Bits) : Bool :=
  decide (decodeNat (firstFrame e) = label a) && decide (decodeNat (afterFrame e) = label b) &&
    neighbours a b

private theorem matchEdge_iff {e a b : Bits} {u v : ℕ}
    (he : bitDecode e = some (u, v)) :
    matchEdge e a b = true ↔
      u = label a ∧ v = label b ∧ (hypercubicLattice 2).Adj (site a) (site b) := by
  obtain ⟨hu, hv⟩ := decode_pair_fields he
  change some (decodeNat (firstFrame e)) = some u at hu
  change some (decodeNat (afterFrame e)) = some v at hv
  simp only [Option.some.injEq] at hu hv
  simp [matchEdge, hu, hv, neighbours_iff, and_assoc]

private def covers (w e : Bits) : Bool :=
  anyF (fun c a => anyF (fun d b => matchEdge (firstFrame d) (afterFrame d) b)
    (delimit (firstFrame c) ++ a) (afterFrame c)) (delimit e ++ w) w

private def rawCheck (s : Bits) : Bool :=
  let x := firstFrame s
  let w := afterFrame s
  wellFormedCheck x && allF (fun c a => allF compatible a c) w w &&
    allF covers w (afterFrame x)

private def verify (q : Bits × Bits) : Bool := rawCheck (delimit q.1 ++ q.2)

private theorem polyLengthEq {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => lengthEq (a s) (b s)) := by
  have h := ((polyPair hb ha).comp polyLengthLe).combine Bool.and
    ((polyPair ha hb).comp polyLengthLe)
  convert h using 2 with s
  rw [Bool.eq_iff_iff]
  change (decide ((a s).length = (b s).length) = true) ↔
    (decide ((a s).length ≤ (b s).length) && decide ((b s).length ≤ (a s).length)) = true
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  exact le_antisymm_iff

private theorem polyNextLength {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => nextLength (a s) (b s)) := by
  simpa [nextLength, lengthEq] using polyLengthEq (polyAppend ha (polyConst [false])) hb

private theorem polyCompatible :
    IsPolyTime (fun s => compatible (firstFrame s) (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hx := hA.comp hF
  have hy := hA.comp hA
  have hlabel := polyNatEq (hF.comp hF) (hA.comp hF)
  exact hlabel.combine BEq.beq ((polyLengthEq (hF.comp hx) (hA.comp hx)).combine
    Bool.and (polyLengthEq (hF.comp hy) (hA.comp hy)))

private theorem polyNeighbours {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => neighbours (a s) (b s)) := by
  have hx := polyAfterFrame.comp polyFirstFrame
  have hy := polyAfterFrame.comp polyAfterFrame
  have ax := ha.comp hx
  have bx := hb.comp hx
  have ay := ha.comp hy
  have by' := hb.comp hy
  exact ((polyLengthEq ax bx).combine Bool.and
    ((polyNextLength ay by').combine Bool.or (polyNextLength by' ay))).combine Bool.or
      ((polyLengthEq ay by').combine Bool.and
        ((polyNextLength ax bx).combine Bool.or (polyNextLength bx ax)))

private theorem polyCovers : IsPolyTime (fun s => covers (firstFrame s) (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hm : IsPolyTime (fun s => matchEdge (firstFrame (firstFrame s))
      (afterFrame (firstFrame s)) (afterFrame s)) :=
    ((polyNatEq (hF.comp (hF.comp hF)) (hF.comp (hA.comp hF))).combine Bool.and
      (polyNatEq (hF.comp (hF.comp hA)) (hA.comp hF))).combine Bool.and
        (polyNeighbours (hF.comp hA) hA)
  have hinner := polyAnyF (P := fun d b => matchEdge (firstFrame d) (afterFrame d) b)
    hm (polyPack (hF.comp hF) hA) (hF.comp hA)
  exact polyAnyF (P := fun c a =>
    anyF (fun d b => matchEdge (firstFrame d) (afterFrame d) b)
      (delimit (firstFrame c) ++ a) (afterFrame c)) hinner (polyPack hA hF) hF

private theorem polyVerify : IsPolyTime verify := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hc := polyAllF (P := fun c a => allF compatible a c)
    (polyAllF (P := compatible) polyCompatible hA hF) hA hA
  have he := polyAllF polyCovers hA (hF.comp hA)
  have hraw : IsPolyTime rawCheck :=
    ((hF.comp polyWellFormedCheck).combine Bool.and hc).combine Bool.and he
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hunpack : IsPolyTime (fun s => delimit (unframeBits (firstFrame s)) ++
      unframeBits (afterFrame s)) := polyPack (hF.comp hu) (hA.comp hu)
  apply polyEncoded ((hunpack.comp hraw).comp isPolyTime_singleton)
  rintro ⟨x, w⟩
  change [rawCheck (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
    unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w)))] = [verify (x, w)]
  simp [verify, unframeBits_encode]

private theorem covers_iff {w : Bits} {rs : List Bits} (hw : undelimitBlocks w = some rs)
    {e : Bits} {u v : ℕ} (he : bitDecode e = some (u, v)) :
    covers w e = true ↔ ∃ a ∈ rs, ∃ b ∈ rs,
      u = label a ∧ v = label b ∧ (hypercubicLattice 2).Adj (site a) (site b) := by
  simp [covers, anyF, hw, List.any_eq_true, matchEdge_iff he]

private def GoodPlacement (es : List (ℕ × ℕ)) (rs : List Bits) : Prop :=
  (∀ a ∈ rs, ∀ b ∈ rs, label a = label b ↔ site a = site b) ∧
    ∀ e ∈ es, ∃ a ∈ rs, ∃ b ∈ rs,
      e.1 = label a ∧ e.2 = label b ∧ (hypercubicLattice 2).Adj (site a) (site b)

private theorem verify_iff {x w : Bits} {i : UnitLengthTreeGridEmbeddingInstance}
    (hi : bitDecode x = some i) :
    verify (x, w) = true ↔ WellFormed i ∧
      ∃ rs, undelimitBlocks w = some rs ∧ GoodPlacement i.2 rs := by
  have he := (decode_pair_fields hi).2
  cases hw : undelimitBlocks w with
  | none => simp [verify, rawCheck, allF, hw]
  | some rs =>
    classical
    let Q (e : ℕ × ℕ) : Bool := decide (∃ a ∈ rs, ∃ b ∈ rs,
      e.1 = label a ∧ e.2 = label b ∧ (hypercubicLattice 2).Adj (site a) (site b))
    have hs : allF covers w (afterFrame x) = i.2.all Q :=
      allF_decode he (fun e (u, v) h => Bool.eq_iff_iff.2 (by simpa [Q] using covers_iff hw h))
    simp only [verify, rawCheck, firstFrame_delimit, afterFrame_delimit]
    rw [hs]
    simp only [allF, hw,
      Bool.and_eq_true, wellFormedCheck_iff hi, List.all_eq_true, compatible_iff, Q,
      decide_eq_true_eq, GoodPlacement, Option.some.injEq]
    constructor
    · rintro ⟨⟨hwell, hcompat⟩, hcover⟩
      exact ⟨hwell, rs, rfl, hcompat, hcover⟩
    · rintro ⟨hwell, _, rfl, hcompat, hcover⟩
      exact ⟨⟨hwell, hcompat⟩, hcover⟩

private theorem placement_sound (i : UnitLengthTreeGridEmbeddingInstance) {rs : List Bits}
    (hs : GoodPlacement i.2 rs) : UnitLengthTreeGridEmbeddingFeasible i := by
  classical
  let HasRecord (v : Fin i.1) := ∃ r ∈ rs, v.val = label r
  let f (v : Fin i.1) : Site 2 :=
    if h : HasRecord v then site (Classical.choose h)
    else fun _ => -(v.val : ℤ) - 1
  have hf (v : Fin i.1) (r : Bits) (hr : r ∈ rs) (hv : v.val = label r) : f v = site r := by
    have h : HasRecord v := ⟨r, hr, hv⟩
    have hc := Classical.choose_spec h
    simp only [f, dite_eq_left h]
    exact (hs.1 _ hc.1 r hr).mp (hc.2.symm.trans hv)
  have hi : Function.Injective f := by
    intro u v huv
    by_cases hu : HasRecord u <;> by_cases hv : HasRecord v
    · obtain ⟨a, ha, hua⟩ := hu
      obtain ⟨b, hb, hvb⟩ := hv
      rw [hf u a ha hua, hf v b hb hvb] at huv
      exact Fin.ext (hua.trans (((hs.1 a ha b hb).mpr huv).trans hvb.symm))
    · have h := congrFun huv 0
      simp only [f, dite_eq_left hu, dite_eq_right hv, site] at h
      omega
    · have h := congrFun huv 0
      simp only [f, dite_eq_right hu, dite_eq_left hv, site] at h
      omega
    · have h := congrFun huv 0
      simp only [f, dite_eq_right hu, dite_eq_right hv] at h
      exact Fin.ext (by omega)
  rw [UnitLengthTreeGridEmbeddingFeasible, SimpleGraph.isContained_iff_exists_le_comap]
  refine ⟨⟨f, hi⟩, ?_⟩
  intro u v huv
  change u ≠ v ∧ ((u.val, v.val) ∈ i.2 ∨ (v.val, u.val) ∈ i.2) at huv
  change (hypercubicLattice 2).Adj (f u) (f v)
  rcases huv.2 with h | h
  · obtain ⟨a, ha, b, hb, h₁, h₂, hadj⟩ := hs.2 _ h
    rw [hf u a ha h₁, hf v b hb h₂]
    exact hadj
  · obtain ⟨a, ha, b, hb, h₁, h₂, hadj⟩ := hs.2 _ h
    rw [hf u b hb h₂, hf v a ha h₁]
    exact hadj.symm

private def rank (s : Finset ℤ) (k : ℤ) : ℕ := (s.filter (· < k)).card

private theorem rank_lt_card {s : Finset ℤ} {k : ℤ} (hk : k ∈ s) : rank s k < s.card :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨k, hk, lt_irrefl k⟩)

private theorem rank_inj {s : Finset ℤ} {a b : ℤ} (ha : a ∈ s) (hb : b ∈ s)
    (h : rank s a = rank s b) : a = b := by
  have mono {u v : ℤ} (hu : u ∈ s) (huv : u < v) : rank s u < rank s v := by
    apply Finset.card_lt_card
    refine ⟨fun j hj => Finset.mem_filter.2 ?_, fun hsub => ?_⟩
    · exact ⟨(Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2.trans huv⟩
    · exact (lt_irrefl u) (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨hu, huv⟩))).2
  rcases lt_trichotomy a b with hab | hab | hab
  · exact ((mono ha hab).ne h).elim
  · exact hab
  · exact ((mono hb hab).ne h.symm).elim

private theorem rank_succ {s : Finset ℤ} {k : ℤ} (hk : k ∈ s) :
    rank s (k + 1) = rank s k + 1 := by
  have he : s.filter (· < k + 1) = insert k (s.filter (· < k)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hz, hlt⟩
      by_cases h : z = k
      · exact Or.inl h
      · exact Or.inr ⟨hz, by omega⟩
    · rintro (rfl | ⟨hz, hlt⟩)
      · exact ⟨hk, by omega⟩
      · exact ⟨hz, by omega⟩
  change (s.filter (· < k + 1)).card = (s.filter (· < k)).card + 1
  rw [he, Finset.card_insert_of_notMem (by simp)]

private def record (v x y : ℕ) : Bits :=
  delimit (encodeNat v) ++ (delimit (List.replicate x false) ++ List.replicate y false)

private theorem label_record (v x y : ℕ) : label (record v x y) = v := by
  simp [label, record]

private theorem site_record (v x y : ℕ) (j : Fin 2) :
    site (record v x y) j = if j = 0 then (x : ℤ) else (y : ℤ) := by
  simp [site, horizontal, vertical, record]

private theorem placement_complete (i : UnitLengthTreeGridEmbeddingInstance)
    (hw : WellFormed i) (hf : UnitLengthTreeGridEmbeddingFeasible i) :
    ∃ rs : List Bits, GoodPlacement i.2 rs ∧ rs.length ≤ 2 * i.2.length ∧
      ∀ r ∈ rs, r.length ≤ 2 * i.1.size + 6 * i.2.length + 2 := by
  classical
  obtain ⟨f, hf⟩ := SimpleGraph.isContained_iff_exists_le_comap.mp hf
  let ends := i.2.flatMap fun e => [e.1, e.2]
  let vertices := ends.toFinset
  have hv (v : ℕ) (h : v ∈ vertices) : v < i.1 := by
    simp only [vertices, ends, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at h
    obtain ⟨e, he, rfl | rfl⟩ := h
    · exact (hw.2 e he).1
    · exact (hw.2 e he).2.1
  let point (v : ↥vertices) := f ⟨v.val, hv v.val v.property⟩
  let coords (j : Fin 2) := Finset.univ.image (fun v : ↥vertices => point v j)
  have hm (v : ↥vertices) (j : Fin 2) : point v j ∈ coords j :=
    Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
  have hc (j : Fin 2) : (coords j).card ≤ 2 * i.2.length := by
    refine Finset.card_image_le.trans ?_
    simpa [vertices, ends, List.length_flatMap, Nat.mul_comm] using List.toFinset_card_le ends
  let coord (v : ↥vertices) (j : Fin 2) := rank (coords j) (point v j)
  let row (v : ↥vertices) := record v.val (coord v 0) (coord v 1)
  have hlabel (v : ↥vertices) : label (row v) = v.val := label_record _ _ _
  have hsite (v : ↥vertices) (j : Fin 2) : site (row v) j = (coord v j : ℤ) := by
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl <;> simp [row, site_record]
  let rs := vertices.attach.toList.map row
  have hmem (v : ↥vertices) : row v ∈ rs := by simp [rs]
  refine ⟨rs, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hb
    rw [hlabel, hlabel]
    constructor
    · intro h
      exact congrArg (fun w => site (row w)) (Subtype.ext h)
    · intro h
      have hp : point u = point v := by
        funext j
        have hj := congrFun h j
        rw [hsite, hsite] at hj
        exact rank_inj (hm u j) (hm v j) (Int.ofNat.inj hj)
      exact congrArg Fin.val (f.injective hp)
  · intro e he
    have endpoint {k : ℕ} (hk : k ∈ [e.1, e.2]) : k ∈ vertices :=
      List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e, he, hk⟩)
    let u : ↥vertices := ⟨e.1, endpoint (by simp)⟩
    let v : ↥vertices := ⟨e.2, endpoint (by simp)⟩
    refine ⟨row u, hmem u, row v, hmem v, (hlabel u).symm, (hlabel v).symm, ?_⟩
    have hadj : (hypercubicLattice 2).Adj (point u) (point v) := by
      apply hf
      change _ ≠ _ ∧ (_ ∈ i.2 ∨ _ ∈ i.2)
      exact ⟨fun h => (hw.2 e he).2.2.1 (congrArg Fin.val h), Or.inl he⟩
    have same (j : Fin 2) (h : point u j = point v j) :
        site (row u) j = site (row v) j := by simp [hsite, coord, h]
    have next (a b : ↥vertices) (j : Fin 2) (h : point a j + 1 = point b j) :
        site (row a) j + 1 = site (row b) j := by
      rw [hsite, hsite]
      have hn : coord b j = coord a j + 1 := by
        dsimp [coord]
        rw [← h, rank_succ (hm a j)]
      simp [hn]
    rw [grid_adj_iff] at hadj ⊢
    rcases hadj with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
    · exact Or.inl ⟨same 0 hx, Or.inl (next u v 1 hy)⟩
    · exact Or.inl ⟨same 0 hx, Or.inr (next v u 1 hy)⟩
    · exact Or.inr ⟨same 1 hy, Or.inl (next u v 0 hx)⟩
    · exact Or.inr ⟨same 1 hy, Or.inr (next v u 0 hx)⟩
  · simpa [rs, vertices, ends, List.length_flatMap, Nat.mul_comm] using List.toFinset_card_le ends
  · intro r hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    have h₁ := Nat.size_le_size (hv v.val v.property).le
    have h₂ := (rank_lt_card (hm v 0)).trans_le (hc 0)
    have h₃ := (rank_lt_card (hm v 1)).trans_le (hc 1)
    simp only [row, record, List.length_append, length_delimit, List.length_replicate,
      BinaryNatEncoding.length_encodeNat]
    dsimp [coord]
    omega

private theorem framed_length_le (rs : List Bits) (k : ℕ)
    (h : ∀ r ∈ rs, r.length ≤ k) :
    ((rs.map delimit).flatten).length ≤ rs.length * (2 * k + 1) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have h₁ := h r (by simp)
    have h₂ := ih fun s hs => h s (by simp [hs])
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
      List.length_cons, Nat.add_mul]
    omega

private theorem decoded_size_le {x : Bits} {i : UnitLengthTreeGridEmbeddingInstance}
    (hi : bitDecode x = some i) : i.1.size ≤ x.length ∧ i.2.length ≤ x.length := by
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts hi
  change some (decodeNat p) = some i.1 at hp
  have hn := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, Option.some.inj hp,
    BinaryNatEncoding.length_encodeNat] at hn
  have he := decoded_list_length_le hr
  simp only [List.length_append, length_delimit]
  omega

private theorem certificate_iff (x : Bits) :
    partialGridRecognitionDec x ↔
      ∃ w : Bits, w.length ≤ 32 * (x.length + 1) ^ 2 ∧ verify (x, w) := by
  classical
  cases hi : bitDecode (α := UnitLengthTreeGridEmbeddingInstance) x with
  | none =>
    simp [partialGridRecognitionDec, hi, verify, rawCheck, wellFormedCheck]
  | some i =>
    simp only [partialGridRecognitionDec, hi, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨rs, hrs, hcount, hrecord⟩ := placement_complete i hw hf
      obtain ⟨hn, he⟩ := decoded_size_le hi
      refine ⟨(rs.map delimit).flatten, ?_, (verify_iff hi).2
        ⟨hw, rs, undelimitBlocks_flatten_delimit rs, hrs⟩⟩
      refine (framed_length_le rs _ hrecord).trans ?_
      calc
        rs.length * (2 * (2 * i.1.size + 6 * i.2.length + 2) + 1) ≤
            (2 * x.length) * (16 * x.length + 5) :=
          Nat.mul_le_mul (by omega) (by omega)
        _ ≤ 32 * (x.length + 1) ^ 2 := by nlinarith
    · rintro ⟨w, -, hw⟩
      obtain ⟨hwell, rs, -, hrs⟩ := (verify_iff hi).1 hw
      exact ⟨hwell, placement_sound i hrs⟩

end Helpers

/-- **PARTIAL GRID GRAPH RECOGNITION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem partialGridRecognition_mem_NP :
    partialGridRecognitionDec ∈ Cslib.Complexity.NP
    := by
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  simpa using certificate_iff x

end MetaMathlibExt.Complexity.NPComplete.PartialGridRecognition
