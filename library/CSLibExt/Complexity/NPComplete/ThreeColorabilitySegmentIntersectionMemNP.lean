/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilitySegmentIntersectionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Analysis.Convex.Basic

/-!
# GRAPH 3-COLORABILITY of segment intersection graphs belongs to NP

This module proves `threeColorabilitySegmentIntersection_mem_NP`: a certificate is a colouring, and
the check decides meetings with `Cslib.Algorithms.Lean.Geometry.segmentsIntersect`. The shared
theorem `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` derives membership from the check on
the decoded instance and certificate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilitySegmentIntersection

open SegmentIntersectionClique (IntPoint Seg toPoint segPoints)
open RayIntersectionClique (toInt)
open Cslib.Algorithms.Lean.Geometry (direction onSegment Straddles segmentsIntersect
  segmentsIntersect_ret segmentsIntersect_ret_eq_true_iff direction_eq_zero_of_mem onSegment_of_mem
  mem_segment_of_direction_eq_zero)

/-! ### Geometry of integer segments -/

-- The closed segment of `MathlibExt` is Mathlib's.
private theorem segment_eq (a b : ℝ × ℝ) : SimpleGraph.Segment a b = segment ℝ a b := by
  ext p
  simp only [SimpleGraph.Segment, Set.mem_ofPred_eq, segment, Prod.ext_iff, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor
  · rintro ⟨t, h₀, h₁, hx, hy⟩
    exact ⟨1 - t, t, by linarith, h₀, by ring, by rw [hx]; ring, by rw [hy]; ring⟩
  · rintro ⟨u, t, hu, ht, hut, hx, hy⟩
    obtain rfl : u = 1 - t := by linarith
    exact ⟨t, ht, by linarith, by rw [← hx]; ring, by rw [← hy]; ring⟩

-- The two halves of `direction a b c` for encoded points: it is `dirP a b c - dirN a b c`.
private def dirP (a b c : IntPoint) : ℕ :=
  (c.1.1 + a.1.2) * (b.2.1 + a.2.2) + (c.1.2 + a.1.1) * (b.2.2 + a.2.1) +
    ((b.1.1 + a.1.2) * (c.2.2 + a.2.1) + (b.1.2 + a.1.1) * (c.2.1 + a.2.2))

private def dirN (a b c : IntPoint) : ℕ :=
  (c.1.1 + a.1.2) * (b.2.2 + a.2.1) + (c.1.2 + a.1.1) * (b.2.1 + a.2.2) +
    ((b.1.1 + a.1.2) * (c.2.1 + a.2.2) + (b.1.2 + a.1.1) * (c.2.2 + a.2.1))

private theorem direction_toPoint (a b c : IntPoint) :
    direction (toPoint a) (toPoint b) (toPoint c) = (dirP a b c : ℝ) - dirN a b c := by
  simp only [direction, Cslib.Algorithms.Lean.Geometry.cross, toPoint, toInt, Int.cast_sub,
    Int.cast_natCast, Prod.fst_sub, Prod.snd_sub, dirP, dirN]
  push_cast
  ring

-- `toInt u ≤ toInt v`, and `toInt u = toInt v`, compared through naturals.
private def leI (u v : ℕ × ℕ) : Bool := !decide (v.1 + u.2 < u.1 + v.2)

private def eqI (u v : ℕ × ℕ) : Bool := decide (u.1 + v.2 = v.1 + u.2)

private theorem leI_iff (u v : ℕ × ℕ) : leI u v = true ↔ (toInt u : ℝ) ≤ toInt v := by
  simp only [leI, toInt, Int.cast_sub, Int.cast_natCast, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt]
  rw [sub_le_sub_iff, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_le]

private theorem eqI_iff (u v : ℕ × ℕ) : eqI u v = true ↔ (toInt u : ℝ) = toInt v := by
  simp only [eqI, toInt, Int.cast_sub, Int.cast_natCast, decide_eq_true_eq]
  rw [sub_eq_sub_iff_add_eq_add, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_inj]

-- The bounding-box test `onSegment a b c` for encoded points.
private def boxB (a b c : IntPoint) : Bool :=
  (leI a.1 c.1 || leI b.1 c.1) && (leI c.1 a.1 || leI c.1 b.1) &&
    ((leI a.2 c.2 || leI b.2 c.2) && (leI c.2 a.2 || leI c.2 b.2))

private theorem onSegment_toPoint (a b c : IntPoint) :
    onSegment (toPoint a) (toPoint b) (toPoint c) = boxB a b c := by
  rw [Bool.eq_iff_iff]
  simp only [onSegment, boxB, toPoint, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true,
    leI_iff, min_le_iff, le_max_iff, and_assoc]

-- `Straddles (p - n) (q - m)`.
private def straddleB (p n q m : ℕ) : Bool :=
  decide (n < p) && decide (q < m) || decide (p < n) && decide (m < q)

private theorem straddles_iff (p n q m : ℕ) :
    Straddles ((p : ℝ) - n) ((q : ℝ) - m) ↔ straddleB p n q m = true := by
  simp only [Straddles, straddleB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, sub_pos,
    sub_neg, Nat.cast_lt]

-- `segmentsIntersect` on the points of two encoded segments.
private def meetsB (σ τ : Seg) : Bool :=
  (straddleB (dirP τ.1 τ.2 σ.1) (dirN τ.1 τ.2 σ.1) (dirP τ.1 τ.2 σ.2) (dirN τ.1 τ.2 σ.2) &&
      straddleB (dirP σ.1 σ.2 τ.1) (dirN σ.1 σ.2 τ.1) (dirP σ.1 σ.2 τ.2) (dirN σ.1 σ.2 τ.2)) ||
    (decide (dirP τ.1 τ.2 σ.1 = dirN τ.1 τ.2 σ.1) && boxB τ.1 τ.2 σ.1) ||
    (decide (dirP τ.1 τ.2 σ.2 = dirN τ.1 τ.2 σ.2) && boxB τ.1 τ.2 σ.2) ||
    (decide (dirP σ.1 σ.2 τ.1 = dirN σ.1 σ.2 τ.1) && boxB σ.1 σ.2 τ.1) ||
    (decide (dirP σ.1 σ.2 τ.2 = dirN σ.1 σ.2 τ.2) && boxB σ.1 σ.2 τ.2)

private theorem meetsB_iff (σ τ : Seg) :
    meetsB σ τ = true ↔ (segPoints σ ∩ segPoints τ).Nonempty := by
  rw [segPoints, segPoints, segment_eq, segment_eq, ← segmentsIntersect_ret_eq_true_iff,
    segmentsIntersect_ret]
  simp only [direction_toPoint, onSegment_toPoint, straddles_iff, sub_eq_zero, Nat.cast_inj, meetsB,
    Bool.decide_and, Bool.decide_eq_true]

-- The encoded point `p` lies on the segment `σ`.
private def inB (σ : Seg) (p : IntPoint) : Bool :=
  decide (dirP σ.1 σ.2 p = dirN σ.1 σ.2 p) && boxB σ.1 σ.2 p

private theorem inB_iff (σ : Seg) (p : IntPoint) : inB σ p = true ↔ toPoint p ∈ segPoints σ := by
  rw [segPoints, segment_eq]
  constructor
  · intro h
    simp only [inB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact mem_segment_of_direction_eq_zero (by rw [direction_toPoint, h.1, sub_self])
      (by rw [onSegment_toPoint]; exact h.2)
  · intro h
    have h₁ := direction_eq_zero_of_mem h
    have h₂ := onSegment_of_mem h
    rw [direction_toPoint, sub_eq_zero, Nat.cast_inj] at h₁
    rw [onSegment_toPoint] at h₂
    simp only [inB, h₁, h₂, decide_true, Bool.and_self]

-- Two encoded segments are the same point set: each contains the endpoints of the other.
private def sameB (σ τ : Seg) : Bool := inB σ τ.1 && inB σ τ.2 && (inB τ σ.1 && inB τ σ.2)

private theorem sameB_iff (σ τ : Seg) : sameB σ τ = true ↔ segPoints σ = segPoints τ := by
  simp only [sameB, Bool.and_eq_true, inB_iff]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    simp only [segPoints, segment_eq] at h₁ h₂ h₃ h₄ ⊢
    exact ((convex_segment _ _).segment_subset h₃ h₄).antisymm
      ((convex_segment _ _).segment_subset h₁ h₂)
  · intro h
    have h₁ : toPoint τ.1 ∈ segPoints τ := by
      rw [segPoints, segment_eq]; exact left_mem_segment ℝ _ _
    have h₂ : toPoint τ.2 ∈ segPoints τ := by
      rw [segPoints, segment_eq]; exact right_mem_segment ℝ _ _
    have h₃ : toPoint σ.1 ∈ segPoints σ := by
      rw [segPoints, segment_eq]; exact left_mem_segment ℝ _ _
    have h₄ : toPoint σ.2 ∈ segPoints σ := by
      rw [segPoints, segment_eq]; exact right_mem_segment ℝ _ _
    rw [h] at h₃ h₄
    rw [← h] at h₁ h₂
    exact ⟨⟨h₁, h₂⟩, h₃, h₄⟩

-- The two endpoints of an encoded segment are different points.
private def endsB (σ : Seg) : Bool := !(eqI σ.1.1 σ.2.1 && eqI σ.1.2 σ.2.2)

private theorem endsB_iff (σ : Seg) : endsB σ = true ↔ toPoint σ.1 ≠ toPoint σ.2 := by
  simp only [endsB, Bool.not_eq_true', Bool.and_eq_false_iff, ne_eq, toPoint, Prod.ext_iff]
  rw [← not_iff_not]
  simp only [not_or, Bool.not_eq_false, eqI_iff, not_not]

/-! ### Certificates -/

-- A certificate: the colours of the segments, in the order of the instance.
private abbrev Cert : Type := List ℕ

-- The decoded check: every segment has distinct endpoints, no two segments are the same point set,
-- the certificate has as many colours as there are segments, the colours are below `3`, and no two
-- segments that meet have the same colour.
private def check (i : ThreeColorabilitySegmentIntersectionInstance) (q : Cert) : Bool :=
  i.all endsB && decide (i.Pairwise fun σ τ => (!sameB σ τ) = true) &&
    decide (i.length = q.length) && q.all (fun c => decide (c < 3)) &&
    decide ((i.zip q).Pairwise fun p p' => (!(meetsB p.1 p'.1 && decide (p.2 = p'.2))) = true)

private theorem exists_check_iff (i : ThreeColorabilitySegmentIntersectionInstance) :
    (∃ q, check i q = true) ↔ WellFormed i ∧ ThreeColorabilitySegmentIntersectionFeasible i := by
  have hw : WellFormed i ↔
      (∀ σ ∈ i, endsB σ = true) ∧ i.Pairwise fun σ τ => (!sameB σ τ) = true := by
    simp only [WellFormed, endsB_iff, List.Nodup, List.pairwise_map, Bool.not_eq_true',
      ← Bool.not_eq_true, sameB_iff, ne_eq]
  have hmeet (p p' : Seg × ℕ) : (!(meetsB p.1 p'.1 && decide (p.2 = p'.2))) = true ↔
      ((segPoints p.1 ∩ segPoints p'.1).Nonempty → p.2 ≠ p'.2) := by
    simp [← meetsB_iff, imp_iff_not_or]
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, ← hw, and_assoc, hmeet,
    List.pairwise_iff_getElem (l := i.zip _), List.getElem_zip]
  constructor
  · rintro ⟨q, hi, hlen, hcol, hpair⟩
    refine ⟨hi, ⟨SimpleGraph.Coloring.mk
      (fun a => ⟨q[a.val]'(hlen ▸ a.isLt), hcol _ (List.getElem_mem _)⟩) fun {a b} hadj hc => ?_⟩⟩
    have hsep (a b : Fin i.length) (hab : a < b) := hpair a b
      (by simp [← hlen]) (by simp [← hlen]) hab
    obtain ⟨hab, hr⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hadj
    have hc := congrArg Fin.val hc
    rw [Set.inter_comm (segPoints (List.get _ b)), or_self] at hr
    rcases lt_or_gt_of_ne hab with h | h
    · exact hsep a b h hr hc
    · exact hsep b a h (Set.inter_comm _ _ ▸ hr) hc.symm
  · rintro ⟨hi, ⟨C⟩⟩
    refine ⟨List.ofFn fun a => (C a).val, hi, List.length_ofFn.symm, ?_, ?_⟩
    · intro c hc
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hc
      exact (C a).isLt
    · intro a b ha hb hab hm hc
      simp only [List.length_zip, List.length_ofFn, min_self] at ha hb
      rw [List.getElem_ofFn, List.getElem_ofFn] at hc
      exact C.valid (v := ⟨a, ha⟩) (w := ⟨b, hb⟩) ((SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨fun h => hab.ne (congrArg Fin.val h), Or.inl hm⟩) (Fin.ext hc)

/-! ### Membership -/

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

attribute [local fun_prop] PolyRaw.zip PolyRaw.listPairwise

/-- **GRAPH 3-COLORABILITY of segment intersection graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem threeColorabilitySegmentIntersection_mem_NP :
    threeColorabilitySegmentIntersectionDec ∈ Cslib.Complexity.NP := by
  have hV : PolyRaw fun z : ThreeColorabilitySegmentIntersectionInstance × Cert =>
      check z.1 z.2 := by
    unfold check endsB sameB inB meetsB boxB straddleB dirP dirN leI eqI
    fun_prop
  have cp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have cs := polyCanonical_prod cp cp
  have ds := polyDecodable_prod dp dp
  refine mem_NP_of_polyRaw (polyCanonical_list (polyCanonical_prod cs cs))
    (polyDecodable_list (polyDecodable_prod ds ds)) (polyCanonical_list polyCanonical_nat)
    (polyDecodable_list polyDecodable_nat)
    (P := fun i => WellFormed i ∧ ThreeColorabilitySegmentIntersectionFeasible i) (fun x => ?_) hV
    (fun i q h => (exists_check_iff i).mp ⟨q, h⟩) (5 * Polynomial.X) ?_
  · cases h : bitDecode (α := ThreeColorabilitySegmentIntersectionInstance) x <;>
      simp [threeColorabilitySegmentIntersectionDec, h]
  · intro i hi
    obtain ⟨q, hq⟩ := (exists_check_iff i).mpr hi
    refine ⟨q, hq, ?_⟩
    -- This certificate has one colour, of encoded length at most `2`, for each segment.
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hq
    have h := PolyRaw.length_encode_list_le q 2 fun c hc => by
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le.mpr ((hq.1.2 c hc).trans (by decide))
    rw [← hq.1.1.2] at h
    have := PolyRaw.length_le_encode_list i
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilitySegmentIntersection
