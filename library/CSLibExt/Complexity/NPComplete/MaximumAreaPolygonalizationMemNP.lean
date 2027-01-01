/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalizationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Computability.TuringMachine.Composition

/-!
# MAXIMUM AREA POLYGONALIZATION belongs to NP

This module proves that `maximumAreaPolygonalizationDec` belongs to `Cslib.Complexity.NP`.

A certificate for a feasible well-formed instance `(pts, A)` with `n = pts.length` is a list of
`n` tuples `(j, idx, p, q)` recording, for each edge index `j = 0, …, n - 1`, the vertex index
`idx = σ j`, the point code `p = pts[σ j]`, and the successor point code
`q = pts[σ (finRotate n j)]`. The verifier checks that `x` and `w` decode, that `n ≥ 3` and
`0 < A.2`, that the tuples chain around the cyclic order with indices `0, …, n - 1` and matching
point codes from `pts`, that every edge is nondegenerate, that consecutive edges meet only at
their shared vertex and nonconsecutive edges are disjoint (using integer cross products, dot
products and bounding-box checks via `Cslib.Algorithms.Lean.Geometry.segmentsIntersect`), and
that the absolute value of the shoelace sum satisfies the rational area bound `A`.

Simplicity of the polygon already implies injectivity of the vertex map, hence bijectivity of `σ`
and injectivity of `coord i`. The polynomial-time proof uses `PolyRaw` for list operations
and binary arithmetic and `Decoded.Readable.sum` for the two shoelace sums. The integer tests
reduce to comparisons of natural numbers, using the binary comparison from
`CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop` (`FrameLoop.cmp_bit`).
`Decoded.Test.verifier` rejects malformed encodings of the instance or certificate.

Source:
S. P. Fekete, "On simple polygonalizations with optimal area", Discrete & Computational Geometry
23 (2000), 73-110, doi:10.1007/PL00009492 (problem statement; not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.FramedCNF (normalizeNat_eq_encode_decode length_normalizeNat_le)
open MetaMathlibExt.Complexity.NPComplete.QuadraticProgramming (ratVal)
open MetaMathlibExt.Complexity.NPComplete.MinimumAreaPolygonalization
  (MinimumAreaPolygonalizationInstance WellFormed coord point twiceSignedArea)
open MathlibExt.Geometry.SegmentVisibilityShared (IsSimplePolygon edge)
open Cslib.Algorithms.Lean.Geometry
  (cross direction onSegment Straddles segmentsIntersect segmentsIntersect_ret
    segmentsIntersect_ret_eq_true_iff)

/-! ### Exact integer geometry characterization of simple polygons -/

/-- A point encoded as `((x⁺, x⁻), (y⁺, y⁻))`. -/
private abbrev PointCode := (ℕ × ℕ) × (ℕ × ℕ)

/-- Integer coordinates of a point code. -/
private def ptCoord (p : PointCode) : ℤ × ℤ :=
  ((p.1.1 : ℤ) - p.1.2, (p.2.1 : ℤ) - p.2.2)

/-- Real plane coordinates of an integer point. -/
private noncomputable def toRealPt (p : ℤ × ℤ) : ℝ × ℝ :=
  ((p.1 : ℝ), (p.2 : ℝ))

private theorem toRealPt_injective : Function.Injective toRealPt := by
  intro p q h
  have h1 : (p.1 : ℝ) = (q.1 : ℝ) := congrArg Prod.fst h
  have h2 : (p.2 : ℝ) = (q.2 : ℝ) := congrArg Prod.snd h
  exact Prod.ext (Int.cast_injective h1) (Int.cast_injective h2)

/-- Integer cross product `u.1 * v.2 - v.1 * u.2`. -/
private def zCross (u v : ℤ × ℤ) : ℤ :=
  u.1 * v.2 - v.1 * u.2

/-- Integer dot product `u.1 * v.1 + u.2 * v.2`. -/
private def zDot (u v : ℤ × ℤ) : ℤ :=
  u.1 * v.1 + u.2 * v.2

/-- Integer orientation `(r - p) × (q - p)`, matching `direction`. -/
private def zDir (p q r : ℤ × ℤ) : ℤ :=
  zCross (r.1 - p.1, r.2 - p.2) (q.1 - p.1, q.2 - p.2)

/-- Integer opposite-sign test matching `Straddles`. -/
private def zStraddles (d e : ℤ) : Bool :=
  (decide (0 < d) && decide (e < 0)) || (decide (d < 0) && decide (0 < e))

/-- Integer bounding-box test matching `onSegment`. -/
private def zOnSeg (p q r : ℤ × ℤ) : Bool :=
  (decide (p.1 ≤ r.1) || decide (q.1 ≤ r.1)) &&
    (decide (r.1 ≤ p.1) || decide (r.1 ≤ q.1)) &&
    (decide (p.2 ≤ r.2) || decide (q.2 ≤ r.2)) &&
    (decide (r.2 ≤ p.2) || decide (r.2 ≤ q.2))

/-- Integer segment-intersection test matching `segmentsIntersect`. -/
private def zSegInter (p1 p2 p3 p4 : ℤ × ℤ) : Bool :=
  let d1 := zDir p3 p4 p1
  let d2 := zDir p3 p4 p2
  let d3 := zDir p1 p2 p3
  let d4 := zDir p1 p2 p4
  (zStraddles d1 d2 && zStraddles d3 d4) ||
    (decide (d1 = 0) && zOnSeg p3 p4 p1) ||
    (decide (d2 = 0) && zOnSeg p3 p4 p2) ||
    (decide (d3 = 0) && zOnSeg p1 p2 p3) ||
    (decide (d4 = 0) && zOnSeg p1 p2 p4)

/-- Integer consecutive-edge test: consecutive edges `p - q - r` do not fold back onto each other.
-/
private def zConsecOk (p q r : ℤ × ℤ) : Bool :=
  let u := (p.1 - q.1, p.2 - q.2)
  let w := (r.1 - q.1, r.2 - q.2)
  !(decide (zCross u w = 0) && decide (0 < zDot u w))

private theorem direction_toRealPt (p q r : ℤ × ℤ) :
    direction (toRealPt p) (toRealPt q) (toRealPt r) = (zDir p q r : ℝ) := by
  simp only [direction, cross, toRealPt, zDir, zCross, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

private theorem zStraddles_iff (d e : ℤ) :
    zStraddles d e = true ↔ Straddles (d : ℝ) (e : ℝ) := by
  simp only [zStraddles, Straddles, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact or_congr (and_congr Int.cast_pos.symm Int.cast_lt_zero.symm)
    (and_congr Int.cast_lt_zero.symm Int.cast_pos.symm)

private theorem zOnSeg_eq_onSegment (p q r : ℤ × ℤ) :
    zOnSeg p q r = onSegment (toRealPt p) (toRealPt q) (toRealPt r) := by
  rw [Bool.eq_iff_iff]
  simp only [zOnSeg, onSegment, toRealPt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    min_le_iff, le_max_iff, Int.cast_le, and_assoc]

private theorem zSegInter_iff (p1 p2 p3 p4 : ℤ × ℤ) :
    zSegInter p1 p2 p3 p4 = true ↔
      (segment ℝ (toRealPt p1) (toRealPt p2) ∩ segment ℝ (toRealPt p3) (toRealPt p4)).Nonempty := by
  rw [← segmentsIntersect_ret_eq_true_iff, segmentsIntersect_ret]
  simp only [zSegInter, direction_toRealPt, ← zOnSeg_eq_onSegment, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, zStraddles_iff, Int.cast_eq_zero]

/-- A simple polygon has pairwise distinct vertices. -/
private theorem isSimplePolygon_injective {n : ℕ} {v : Fin n → ℝ × ℝ}
    (h : IsSimplePolygon v) : Function.Injective v := by
  obtain ⟨_, hne, hinter⟩ := h
  intro a b hab
  by_contra hne_ab
  obtain ⟨h1, h2, h3⟩ := hinter a b hne_ab
  by_cases hba : b = finRotate n a
  · subst hba
    exact hne a hab
  · by_cases hab' : a = finRotate n b
    · subst hab'
      exact hne b hab.symm
    · have hdisj := h3 hba hab'
      have hmem1 : v a ∈ edge v a := left_mem_segment ℝ (v a) (v (finRotate n a))
      have hmem2 : v a ∈ edge v b := by
        rw [hab]
        exact left_mem_segment ℝ (v b) (v (finRotate n b))
      exact Set.disjoint_left.mp hdisj hmem1 hmem2

/-- Two nondegenerate consecutive edges `[p, q]` and `[q, r]` in `ℝ²` meet solely at `q` if and
only if the vectors `p - q` and `r - q` are not positive scalar multiples of each other, which
equivalently says `¬ ((p - q) × (r - q) = 0 ∧ 0 < (p - q) · (r - q))`. -/
private theorem consec_inter_eq_singleton_iff {p q r : ℝ × ℝ} (hpq : p ≠ q) (hqr : q ≠ r) :
    segment ℝ p q ∩ segment ℝ q r = {q} ↔
      ¬ ((p.1 - q.1) * (r.2 - q.2) - (r.1 - q.1) * (p.2 - q.2) = 0 ∧
        0 < (p.1 - q.1) * (r.1 - q.1) + (p.2 - q.2) * (r.2 - q.2)) := by
  set ux := p.1 - q.1
  set uy := p.2 - q.2
  set wx := r.1 - q.1
  set wy := r.2 - q.2
  have hu : ux ≠ 0 ∨ uy ≠ 0 := by
    by_contra h
    push Not at h
    exact hpq (Prod.ext (by linarith [h.1]) (by linarith [h.2]))
  have hu2 : 0 < ux ^ 2 + uy ^ 2 := by
    rcases hu with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg ux, sq_nonneg uy]
  constructor
  · intro hinter ⟨hcross, hdot⟩
    let D := ux ^ 2 + uy ^ 2
    let lam := (ux * wx + uy * wy) / D
    have hlam : 0 < lam := div_pos hdot hu2
    have hwx : wx = lam * ux := by
      have hD : D ≠ 0 := hu2.ne'
      simp only [lam, D]
      field_simp
      linear_combination -uy * hcross
    have hwy : wy = lam * uy := by
      have hD : D ≠ 0 := hu2.ne'
      simp only [lam, D]
      field_simp
      linear_combination ux * hcross
    let s : ℝ := min 1 lam
    let t : ℝ := s / lam
    have hs_pos : 0 < s := lt_min zero_lt_one hlam
    have hs_le1 : s ≤ 1 := min_le_left _ _
    have hs_le_lam : s ≤ lam := min_le_right _ _
    have ht_pos : 0 < t := div_pos hs_pos hlam
    have ht_le1 : t ≤ 1 := (div_le_one hlam).mpr hs_le_lam
    let z : ℝ × ℝ := (q.1 + s * ux, q.2 + s * uy)
    have hz1 : z ∈ segment ℝ p q := by
      refine ⟨s, 1 - s, hs_pos.le, by linarith, by ring, ?_⟩
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
        z, ux, uy] <;> ring
    have hz2 : z ∈ segment ℝ q r := by
      refine ⟨1 - t, t, by linarith, ht_pos.le, by ring, ?_⟩
      have htlam : t * lam = s := div_mul_cancel₀ s hlam.ne'
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, z]
        have hr1 : r.1 = q.1 + lam * ux := by linarith [hwx]
        rw [hr1]
        have key : (1 - t) * q.1 + t * (q.1 + lam * ux) = q.1 + (t * lam) * ux := by ring
        rw [key, htlam]
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, z]
        have hr2 : r.2 = q.2 + lam * uy := by linarith [hwy]
        rw [hr2]
        have key : (1 - t) * q.2 + t * (q.2 + lam * uy) = q.2 + (t * lam) * uy := by ring
        rw [key, htlam]
    have hzq : z = q := by
      have hmem : z ∈ ({q} : Set (ℝ × ℝ)) := hinter ▸ ⟨hz1, hz2⟩
      exact Set.mem_singleton_iff.mp hmem
    have hzx : s * ux = 0 := by
      have := congrArg Prod.fst hzq
      simp only [z] at this
      linarith
    have hzy : s * uy = 0 := by
      have := congrArg Prod.snd hzq
      simp only [z] at this
      linarith
    rcases hu with h | h
    · exact h ((mul_eq_zero.mp hzx).resolve_left hs_pos.ne')
    · exact h ((mul_eq_zero.mp hzy).resolve_left hs_pos.ne')
  · intro hnot
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a, b, ha, hb, hab, hz1⟩, ⟨c, d, hc, hd, hcd, hz2⟩⟩
      by_contra hzq
      have ha_pos : 0 < a := by
        rcases eq_or_lt_of_le ha with rfl | hpos
        · have hb1 : b = 1 := by linarith
          subst hb1
          exact absurd (by simpa using hz1.symm) hzq
        · exact hpos
      have hd_pos : 0 < d := by
        rcases eq_or_lt_of_le hd with rfl | hpos
        · have hc1 : c = 1 := by linarith
          subst hc1
          exact absurd (by simpa using hz2.symm) hzq
        · exact hpos
      have heqx : a * ux = d * wx := by
        have h1 := congrArg Prod.fst hz1
        have h2 := congrArg Prod.fst hz2
        simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at h1 h2
        have hb' : b = 1 - a := by linarith
        have hc' : c = 1 - d := by linarith
        rw [hb'] at h1
        rw [hc'] at h2
        linarith
      have heqy : a * uy = d * wy := by
        have h1 := congrArg Prod.snd hz1
        have h2 := congrArg Prod.snd hz2
        simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul] at h1 h2
        have hb' : b = 1 - a := by linarith
        have hc' : c = 1 - d := by linarith
        rw [hb'] at h1
        rw [hc'] at h2
        linarith
      have hcross : ux * wy - wx * uy = 0 := by
        have : d * (ux * wy - wx * uy) = 0 := by
          linear_combination -ux * heqy + uy * heqx
        exact (mul_eq_zero.mp this).resolve_left hd_pos.ne'
      have hdot : 0 < ux * wx + uy * wy := by
        have : d * (ux * wx + uy * wy) = a * (ux ^ 2 + uy ^ 2) := by
          linear_combination -ux * heqx - uy * heqy
        have hpos : 0 < d * (ux * wx + uy * wy) := by
          rw [this]
          exact mul_pos ha_pos hu2
        nlinarith
      exact hnot ⟨hcross, hdot⟩
    · rintro rfl
      exact ⟨right_mem_segment ℝ p z, left_mem_segment ℝ z r⟩

private theorem zConsecOk_iff {p q r : ℤ × ℤ} (hpq : p ≠ q) (hqr : q ≠ r) :
    zConsecOk p q r = true ↔
      segment ℝ (toRealPt p) (toRealPt q) ∩ segment ℝ (toRealPt q) (toRealPt r) =
        {toRealPt q} := by
  rw [consec_inter_eq_singleton_iff (toRealPt_injective.ne hpq) (toRealPt_injective.ne hqr)]
  simp only [zConsecOk, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true,
    decide_eq_true_eq]
  simp only [zCross, zDot, toRealPt]
  have h1 : (p.1 - q.1) * (r.2 - q.2) - (r.1 - q.1) * (p.2 - q.2) = 0 ↔
      ((p.1 : ℝ) - q.1) * ((r.2 : ℝ) - q.2) - ((r.1 : ℝ) - q.1) * ((p.2 : ℝ) - q.2) = 0 := by
    rw [← Int.cast_eq_zero (α := ℝ)]
    push_cast
    rfl
  have h2 : 0 < (p.1 - q.1) * (r.1 - q.1) + (p.2 - q.2) * (r.2 - q.2) ↔
      0 < ((p.1 : ℝ) - q.1) * ((r.1 : ℝ) - q.1) + ((p.2 : ℝ) - q.2) * ((r.2 : ℝ) - q.2) := by
    rw [← Int.cast_pos (R := ℝ)]
    push_cast
    rfl
  rw [h1, h2]

/-! ### Decoded certificate verifier -/

/-- One certificate entry: `(edge index j, vertex index σ j, point p_j, next point p_{j+1})`. -/
private abbrev Entry := ℕ × ℕ × PointCode × PointCode

/-- Certificate: cyclic list of edge entries. -/
private abbrev Certificate := List Entry

private def edgePos (p q : PointCode) : ℕ :=
  (p.1.1 * q.2.1 + p.1.2 * q.2.2) + (q.1.1 * p.2.2 + q.1.2 * p.2.1)

private def edgeNeg (p q : PointCode) : ℕ :=
  (p.1.1 * q.2.2 + p.1.2 * q.2.1) + (q.1.1 * p.2.1 + q.1.2 * p.2.2)

private theorem edgePos_sub_edgeNeg (p q : PointCode) :
    (edgePos p q : ℤ) - (edgeNeg p q : ℤ) =
      (ptCoord p).1 * (ptCoord q).2 - (ptCoord q).1 * (ptCoord p).2 := by
  simp only [edgePos, edgeNeg, ptCoord]
  push_cast
  ring

private def ptCodeEq (p q : PointCode) : Bool :=
  decide (p.1.1 = q.1.1) && decide (p.1.2 = q.1.2) &&
    decide (p.2.1 = q.2.1) && decide (p.2.2 = q.2.2)

private theorem ptCodeEq_eq_true_iff (p q : PointCode) : ptCodeEq p q = true ↔ p = q := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := q
  simp [ptCodeEq, and_assoc]

private def coordNeq (p q : PointCode) : Bool :=
  !(decide ((ptCoord p).1 = (ptCoord q).1) && decide ((ptCoord p).2 = (ptCoord q).2))

private theorem coordNeq_eq_true_iff (p q : PointCode) :
    coordNeq p q = true ↔ ptCoord p ≠ ptCoord q := by
  simp only [coordNeq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true,
    decide_eq_true_eq]
  exact not_congr Prod.ext_iff.symm

private def rotList {α : Type} : List α → List α
  | [] => []
  | a :: l => l ++ [a]

private theorem length_rotList {α : Type} (l : List α) : (rotList l).length = l.length := by
  cases l <;> simp [rotList]

private theorem finRotate_val {n : ℕ} (j : Fin n) :
    (finRotate n j).val = if j.val + 1 < n then j.val + 1 else 0 := by
  cases n with
  | zero => exact j.elim0
  | succ m =>
    rw [coe_finRotate]
    simp only [Fin.ext_iff, Fin.val_last]
    split_ifs <;> omega

private theorem finRotate_eq_iff {n : ℕ} (j k : Fin n) :
    k = finRotate n j ↔ j.val + 1 = k.val ∨ (k.val = 0 ∧ ¬j.val + 1 < n) := by
  rw [Fin.ext_iff, finRotate_val j]
  split_ifs <;> omega

private theorem getElem_rotList {α : Type} (l : List α) (j : Fin l.length) :
    (rotList l)[j.val]'(by rw [length_rotList]; exact j.isLt) =
      l[(finRotate l.length j).val] := by
  cases l with
  | nil => exact Fin.elim0 j
  | cons a t =>
    simp only [rotList, List.length_cons] at j ⊢
    by_cases hlt : j.val + 1 < t.length + 1
    · have hfr : (finRotate (t.length + 1) j).val = j.val + 1 := by
        rw [finRotate_val]
        simp [hlt]
      simp only [hfr]
      rw [List.getElem_append_left (by omega)]
      simp
    · have hj : j.val = t.length := by omega
      have hfr : (finRotate (t.length + 1) j).val = 0 := by
        rw [finRotate_val]
        simp [hlt]
      simp only [hfr]
      rw [List.getElem_append_right (by omega)]
      simp [hj]

private def firstZero : Certificate → Bool
  | [] => false
  | e :: _ => decide (e.1 = 0)

private def checkStruct (i : MinimumAreaPolygonalizationInstance) (c : Certificate) : Bool :=
  decide (3 ≤ i.1.length) && decide (0 < i.2.2) && decide (c.length = i.1.length) &&
    firstZero c &&
    (c.all fun e => decide (e.2.1 < i.1.length) &&
      ptCodeEq e.2.2.1 (i.1.getD e.2.1 ((0, 0), (0, 0)))) &&
    ((c.zip (rotList c)).all fun p => ptCodeEq p.1.2.2.2 p.2.2.2.1 &&
      (if p.1.1 + 1 < i.1.length then decide (p.2.1 = p.1.1 + 1) else decide (p.2.1 = 0)))

private def edgePairOk (n : ℕ) (e1 e2 : Entry) : Bool :=
  let j := e1.1
  let k := e2.1
  if j = k then true
  else if j + 1 = k ∨ (k = 0 ∧ ¬j + 1 < n) then
    zConsecOk (ptCoord e1.2.2.1) (ptCoord e1.2.2.2) (ptCoord e2.2.2.2)
  else if k + 1 = j ∨ (j = 0 ∧ ¬k + 1 < n) then true
  else !zSegInter (ptCoord e1.2.2.1) (ptCoord e1.2.2.2) (ptCoord e2.2.2.1) (ptCoord e2.2.2.2)

private def checkSimple (i : MinimumAreaPolygonalizationInstance) (c : Certificate) : Bool :=
  (c.all fun e => coordNeq e.2.2.1 e.2.2.2) &&
    (c.all fun e1 => c.all fun e2 => edgePairOk i.1.length e1 e2)

private def checkArea (i : MinimumAreaPolygonalizationInstance) (c : Certificate) : Bool :=
  let P := (c.map fun e => edgePos e.2.2.1 e.2.2.2).sum
  let N := (c.map fun e => edgeNeg e.2.2.1 e.2.2.2).sum
  decide (2 * i.2.1.1 + i.2.2 * N ≤ 2 * i.2.1.2 + i.2.2 * P) ||
    decide (2 * i.2.1.1 + i.2.2 * P ≤ 2 * i.2.1.2 + i.2.2 * N)

private def check (i : MinimumAreaPolygonalizationInstance) (c : Certificate) : Bool :=
  checkStruct i c && checkSimple i c && checkArea i c

private theorem area_ineq_iff {aPos aNeg aDen P N : ℕ} (hd : 0 < aDen) :
    (2 * aPos + aDen * N ≤ 2 * aNeg + aDen * P ∨ 2 * aPos + aDen * P ≤ 2 * aNeg + aDen * N) ↔
      ratVal ((aPos, aNeg), aDen) ≤ ((|((P : ℤ) - (N : ℤ))| : ℤ) : ℚ) / 2 := by
  have hdQ : (0 : ℚ) < aDen := Nat.cast_pos.mpr hd
  have hrat : ratVal ((aPos, aNeg), aDen) ≤ ((|((P : ℤ) - (N : ℤ))| : ℤ) : ℚ) / 2 ↔
      2 * ((aPos : ℚ) - aNeg) ≤ ((|((P : ℤ) - (N : ℤ))| : ℤ) : ℚ) * aDen := by
    simp only [ratVal]
    rw [div_le_div_iff₀ hdQ (by norm_num : (0 : ℚ) < 2)]
    constructor <;> intro h <;> linarith
  rw [hrat]
  have hZ : 2 * ((aPos : ℚ) - aNeg) ≤ ((|((P : ℤ) - (N : ℤ))| : ℤ) : ℚ) * aDen ↔
      2 * ((aPos : ℤ) - aNeg) ≤ |((P : ℤ) - (N : ℤ))| * aDen := by
    rw [← Int.cast_le (R := ℚ)]
    push_cast
    rfl
  rw [hZ]
  have hd_mul : ((P : ℤ) - N) * aDen = ((aDen * P : ℕ) : ℤ) - ((aDen * N : ℕ) : ℤ) := by
    push_cast
    ring
  have hd_neg : -((P : ℤ) - N) * aDen = ((aDen * N : ℕ) : ℤ) - ((aDen * P : ℕ) : ℤ) := by
    push_cast
    ring
  have h1 : 2 * aPos + aDen * N ≤ 2 * aNeg + aDen * P ↔
      2 * ((aPos : ℤ) - aNeg) ≤ ((P : ℤ) - N) * aDen := by
    rw [hd_mul]
    constructor <;> intro h <;> omega
  have h2 : 2 * aPos + aDen * P ≤ 2 * aNeg + aDen * N ↔
      2 * ((aPos : ℤ) - aNeg) ≤ -((P : ℤ) - N) * aDen := by
    rw [hd_neg]
    constructor <;> intro h <;> omega
  rw [h1, h2]
  have hmax : |((P : ℤ) - N)| * aDen =
      max (((P : ℤ) - N) * aDen) (-((P : ℤ) - N) * aDen) := by
    rcases le_total ((P : ℤ) - N) 0 with hle | hge
    · rw [abs_of_nonpos hle, max_eq_right]
      nlinarith
    · rw [abs_of_nonneg hge, max_eq_left]
      nlinarith
  rw [hmax, le_max_iff]

private theorem checkStruct_props {i : MinimumAreaPolygonalizationInstance} {c : Certificate}
    (hs : checkStruct i c = true) :
    ∃ hlen : c.length = i.1.length, 3 ≤ i.1.length ∧ 0 < i.2.2 ∧
      (∀ k : Fin i.1.length,
        let e := c[k.val]'(hlen.symm ▸ k.isLt)
        e.1 = k.val ∧ (∃ hlt : e.2.1 < i.1.length, e.2.2.1 = i.1[e.2.1]'hlt) ∧
          e.2.2.2 =
            (c[(finRotate i.1.length k).val]'(hlen.symm ▸ (finRotate _ k).isLt)).2.2.1) := by
  simp only [checkStruct, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨h3, hden⟩, hlen⟩, hfirst⟩, hpts⟩, hrot⟩ := hs
  have hzip : ∀ k : Fin c.length,
      (c[k.val], (rotList c)[k.val]'(by rw [length_rotList]; exact k.isLt)) ∈
        c.zip (rotList c) := by
    intro k
    have hk : k.val < (c.zip (rotList c)).length := by
      rw [List.length_zip, length_rotList, min_self]
      exact k.isLt
    have hget : (c.zip (rotList c))[k.val]'hk =
        (c[k.val], (rotList c)[k.val]'(by rw [length_rotList]; exact k.isLt)) :=
      List.getElem_zip
    rw [← hget]
    exact List.getElem_mem hk
  have hidx : ∀ m (hm : m < c.length), c[m].1 = m := by
    intro m
    induction m with
    | zero =>
      intro hm
      cases c with
      | nil => simp at hm
      | cons e t => simpa [firstZero] using hfirst
    | succ m ih =>
      intro hm
      have hm' : m < c.length := by omega
      have hih := ih hm'
      have hz := hrot _ (hzip ⟨m, hm'⟩)
      have hstep := hz.2
      rw [hih, ite_eq_left (by omega)] at hstep
      simp only [decide_eq_true_eq] at hstep
      have hget := getElem_rotList c ⟨m, hm'⟩
      have hfr : (finRotate c.length ⟨m, hm'⟩).val = m + 1 := by
        rw [finRotate_val, ite_eq_left (by omega)]
      simp only [hfr] at hget
      simpa [hget] using hstep
  refine ⟨hlen, h3, hden, fun k => ?_⟩
  have hk : k.val < c.length := by omega
  have hp := hpts _ (List.getElem_mem hk)
  simp only [ptCodeEq_eq_true_iff] at hp
  have hz := hrot _ (hzip ⟨k.val, hk⟩)
  simp only [ptCodeEq_eq_true_iff] at hz
  have hget := getElem_rotList c ⟨k.val, hk⟩
  have hfr : (finRotate c.length ⟨k.val, hk⟩).val = (finRotate i.1.length k).val := by
    rw [finRotate_val, finRotate_val]
    simp [hlen]
  refine ⟨hidx k.val hk, ⟨hp.1, ?_⟩, ?_⟩
  · simpa [List.getD, List.getElem?_eq_getElem hp.1] using hp.2
  · rw [hz.1, hget]
    simp only [hfr]

private theorem check_sound {i : MinimumAreaPolygonalizationInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ MaximumAreaPolygonalizationFeasible i := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨hstruct, hsimple⟩, harea⟩ := h
  obtain ⟨hlen, h3, hden, hprop⟩ := checkStruct_props hstruct
  let f : Fin i.1.length → Fin i.1.length := fun k =>
    ⟨(c[k.val]'(by omega)).2.1, (hprop k).2.1.1⟩
  have hcoord_p : ∀ k : Fin i.1.length,
      ptCoord (c[k.val]'(by omega)).2.2.1 = coord i (f k) := fun k =>
    congrArg ptCoord (hprop k).2.1.2
  have hcoord_q : ∀ k : Fin i.1.length,
      ptCoord (c[k.val]'(by omega)).2.2.2 = coord i (f (finRotate i.1.length k)) := by
    intro k
    rw [(hprop k).2.2]
    exact hcoord_p (finRotate i.1.length k)
  simp only [checkSimple, Bool.and_eq_true, List.all_eq_true] at hsimple
  obtain ⟨hne_all, hpair_all⟩ := hsimple
  have hne : ∀ k : Fin i.1.length, (point i ∘ f) k ≠ (point i ∘ f) (finRotate i.1.length k) := by
    intro k
    have hk := hne_all _ (List.getElem_mem (by omega : k.val < c.length))
    rw [coordNeq_eq_true_iff, hcoord_p, hcoord_q] at hk
    exact toRealPt_injective.ne hk
  have hconsec : ∀ j : Fin i.1.length,
      edge (point i ∘ f) j ∩ edge (point i ∘ f) (finRotate i.1.length j) =
        {(point i ∘ f) (finRotate i.1.length j)} := by
    intro j
    let k := finRotate i.1.length j
    have hjk : j ≠ k := by
      intro heq
      exact hne j (congrArg (point i ∘ f) heq)
    have hp := hpair_all _ (List.getElem_mem (by omega : j.val < c.length)) _
      (List.getElem_mem (by omega : k.val < c.length))
    have hj1 : (c[j.val]'(by omega)).1 = j.val := (hprop j).1
    have hk1 : (c[k.val]'(by omega)).1 = k.val := (hprop k).1
    have hbr : j.val + 1 = k.val ∨ (k.val = 0 ∧ ¬j.val + 1 < i.1.length) :=
      (finRotate_eq_iff j k).mp rfl
    simp only [edgePairOk, hj1, hk1, Fin.val_ne_of_ne hjk, ↓reduceIte, hbr] at hp
    rw [hcoord_p, hcoord_q, hcoord_q] at hp
    have hne1 : coord i (f j) ≠ coord i (f k) := fun h =>
      hne j (congrArg toRealPt h)
    have hne2 : coord i (f k) ≠ coord i (f (finRotate i.1.length k)) := fun h =>
      hne k (congrArg toRealPt h)
    exact (zConsecOk_iff hne1 hne2).mp hp
  have hsimp : IsSimplePolygon (point i ∘ f) := by
    refine ⟨h3, hne, fun j k hjk => ⟨fun hk => ?_, fun hj => ?_, fun h1 h2 => ?_⟩⟩
    · subst hk
      exact hconsec j
    · subst hj
      rw [Set.inter_comm]
      exact hconsec k
    · have hp := hpair_all _ (List.getElem_mem (by omega : j.val < c.length)) _
        (List.getElem_mem (by omega : k.val < c.length))
      have hj1 : (c[j.val]'(by omega)).1 = j.val := (hprop j).1
      have hk1 : (c[k.val]'(by omega)).1 = k.val := (hprop k).1
      have hb1 : ¬(j.val + 1 = k.val ∨ (k.val = 0 ∧ ¬j.val + 1 < i.1.length)) := by
        rwa [← finRotate_eq_iff j k]
      have hb2 : ¬(k.val + 1 = j.val ∨ (j.val = 0 ∧ ¬k.val + 1 < i.1.length)) := by
        rwa [← finRotate_eq_iff k j]
      simp only [edgePairOk, hj1, hk1, Fin.val_ne_of_ne hjk, hb1, hb2, ↓reduceIte] at hp
      rw [hcoord_p, hcoord_q, hcoord_p, hcoord_q, Bool.not_eq_true'] at hp
      rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
      intro hne_int
      have ht := (zSegInter_iff _ _ _ _).mpr hne_int
      rw [hp] at ht
      exact Bool.false_ne_true ht
  have hf_comp_inj : Function.Injective (point i ∘ f) := isSimplePolygon_injective hsimp
  have hf_inj : Function.Injective f := Function.Injective.of_comp hf_comp_inj
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
  let σ : Equiv.Perm (Fin i.1.length) := Equiv.ofBijective f hf_bij
  have hσ_eq : ∀ k, σ k = f k := fun _ => rfl
  have hcoord_inj : Function.Injective (coord i) := by
    intro a b hab
    obtain ⟨a', rfl⟩ := σ.surjective a
    obtain ⟨b', rfl⟩ := σ.surjective b
    have hpt_eq : (point i ∘ f) a' = (point i ∘ f) b' := by
      simp only [Function.comp_apply, ← hσ_eq]
      exact congrArg toRealPt hab
    exact congrArg σ (hf_comp_inj hpt_eq)
  have hsum : ((c.map fun e => edgePos e.2.2.1 e.2.2.2).sum : ℤ) -
      ((c.map fun e => edgeNeg e.2.2.1 e.2.2.2).sum : ℤ) = twiceSignedArea i σ := by
    have hlist : ∀ (g : Entry → ℕ),
        (c.map g).sum = ∑ k : Fin i.1.length, g (c[k.val]'(by omega)) := by
      intro g
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem (by simp [hlen])
      intro m hm1 hm2
      simp
    rw [hlist (fun e => edgePos e.2.2.1 e.2.2.2), hlist (fun e => edgeNeg e.2.2.1 e.2.2.2)]
    unfold twiceSignedArea
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [edgePos_sub_edgeNeg, hcoord_p, hcoord_q]
    simp only [hσ_eq]
  simp only [checkArea, Bool.or_eq_true, decide_eq_true_eq] at harea
  have hbound : ratVal i.2 ≤ (|twiceSignedArea i σ| : ℚ) / 2 := by
    have h1 := (area_ineq_iff hden).mp harea
    rw [hsum, Int.cast_abs] at h1
    exact h1
  have hcomp : point i ∘ σ = point i ∘ f := funext fun k => congrArg (point i) (hσ_eq k)
  exact ⟨⟨hcoord_inj, hden⟩, σ, hcomp.symm ▸ hsimp, hbound⟩

/-- Construct the canonical certificate for a feasible permutation `σ`. -/
private def certOf (pts : List PointCode) (σ : Equiv.Perm (Fin pts.length)) : Certificate :=
  List.ofFn fun j : Fin pts.length =>
    (j.val, (σ j).val, pts[(σ j).val], pts[(σ (finRotate pts.length j)).val])

private theorem check_complete {i : MinimumAreaPolygonalizationInstance}
    (hw : WellFormed i) {σ : Equiv.Perm (Fin i.1.length)}
    (hsimp : IsSimplePolygon (point i ∘ σ))
    (hbound : ratVal i.2 ≤ (|twiceSignedArea i σ| : ℚ) / 2) :
    check i (certOf i.1 σ) = true := by
  obtain ⟨h3, hne, hinter⟩ := hsimp
  have hlen : (certOf i.1 σ).length = i.1.length := by simp [certOf]
  have hstruct : checkStruct i (certOf i.1 σ) = true := by
    simp only [checkStruct, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨h3, hw.2⟩, hlen⟩, ?_⟩, ?_⟩, ?_⟩
    · cases h0 : certOf i.1 σ with
      | nil =>
        have hlen0 : (certOf i.1 σ).length = 0 := by rw [h0]; rfl
        omega
      | cons e t =>
        have hget : (certOf i.1 σ)[0]'(by rw [hlen]; omega) = e := by simp [h0]
        simp only [firstZero, ← hget]
        simp [certOf]
    · intro e he
      rw [certOf, List.mem_ofFn] at he
      obtain ⟨j, rfl⟩ := he
      refine ⟨(σ j).isLt, (ptCodeEq_eq_true_iff _ _).mpr ?_⟩
      simp
    · intro p hp
      rw [List.mem_iff_getElem] at hp
      obtain ⟨k, hk, rfl⟩ := hp
      have hk' : k < i.1.length := by
        rw [List.length_zip, length_rotList, min_self, hlen] at hk
        exact hk
      have hget : ((certOf i.1 σ).zip (rotList (certOf i.1 σ)))[k]'hk =
          ((certOf i.1 σ)[k]'(by omega),
            (rotList (certOf i.1 σ))[k]'(by rw [length_rotList]; omega)) :=
        List.getElem_zip
      rw [hget, getElem_rotList (certOf i.1 σ) ⟨k, by omega⟩]
      have hfr : (finRotate (certOf i.1 σ).length ⟨k, by omega⟩).val =
          (finRotate i.1.length ⟨k, hk'⟩).val := by
        rw [finRotate_val, finRotate_val]
        simp [hlen]
      simp only [hfr]
      simp only [certOf, List.getElem_ofFn, ptCodeEq_eq_true_iff, true_and]
      rw [finRotate_val ⟨k, hk'⟩]
      split_ifs <;> simp
  have hsimple : checkSimple i (certOf i.1 σ) = true := by
    simp only [checkSimple, Bool.and_eq_true, List.all_eq_true]
    constructor
    · intro e he
      rw [certOf, List.mem_ofFn] at he
      obtain ⟨j, rfl⟩ := he
      rw [coordNeq_eq_true_iff]
      intro hceq
      exact hne j (congrArg toRealPt hceq)
    · intro e1 he1 e2 he2
      rw [certOf, List.mem_ofFn] at he1 he2
      obtain ⟨j, rfl⟩ := he1
      obtain ⟨k, rfl⟩ := he2
      simp only [edgePairOk]
      by_cases hjk : j = k
      · subst hjk
        simp
      · have hval : j.val ≠ k.val := Fin.val_ne_of_ne hjk
        simp only [hval, ↓reduceIte]
        by_cases hk1 : k = finRotate i.1.length j
        · have hbr : j.val + 1 = k.val ∨ (k.val = 0 ∧ ¬j.val + 1 < i.1.length) :=
            (finRotate_eq_iff j k).mp hk1
          simp only [hbr, ↓reduceIte]
          have hne1 : ptCoord i.1[(σ j).val] ≠ ptCoord i.1[(σ (finRotate i.1.length j)).val] :=
            fun h => hne j (congrArg toRealPt h)
          have hne2 : ptCoord i.1[(σ (finRotate i.1.length j)).val] ≠
              ptCoord i.1[(σ (finRotate i.1.length k)).val] := by
            simp only [← hk1]
            exact fun h => hne k (congrArg toRealPt h)
          rw [zConsecOk_iff hne1 hne2]
          have hint := (hinter j k hjk).1 hk1
          simpa [edge, hk1, toRealPt, point, coord, ptCoord] using hint
        · have hbr1 : ¬(j.val + 1 = k.val ∨ (k.val = 0 ∧ ¬j.val + 1 < i.1.length)) := by
            rwa [← finRotate_eq_iff j k]
          simp only [hbr1, ↓reduceIte]
          by_cases hj1 : j = finRotate i.1.length k
          · have hbr2 : k.val + 1 = j.val ∨ (j.val = 0 ∧ ¬k.val + 1 < i.1.length) :=
              (finRotate_eq_iff k j).mp hj1
            simp only [hbr2, ↓reduceIte]
          · have hbr2 : ¬(k.val + 1 = j.val ∨ (j.val = 0 ∧ ¬k.val + 1 < i.1.length)) := by
              rwa [← finRotate_eq_iff k j]
            simp only [hbr2, ↓reduceIte, Bool.not_eq_true']
            rw [Bool.eq_false_iff]
            intro ht
            have hne_int := (zSegInter_iff _ _ _ _).mp ht
            have hdisj := (hinter j k hjk).2.2 hk1 hj1
            exact Set.not_nonempty_iff_eq_empty.mpr (Set.disjoint_iff_inter_eq_empty.mp hdisj)
              hne_int
  have harea : checkArea i (certOf i.1 σ) = true := by
    have hsum : (((certOf i.1 σ).map fun e => edgePos e.2.2.1 e.2.2.2).sum : ℤ) -
        (((certOf i.1 σ).map fun e => edgeNeg e.2.2.1 e.2.2.2).sum : ℤ) =
          twiceSignedArea i σ := by
      simp only [certOf, List.map_ofFn, List.sum_ofFn, Function.comp_def]
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [edgePos_sub_edgeNeg]
      rfl
    simp only [checkArea, Bool.or_eq_true, decide_eq_true_eq]
    rw [area_ineq_iff hw.2, hsum, Int.cast_abs]
    exact hbound
  simp [check, hstruct, hsimple, harea]

/-! ### Certificate size bound -/

-- Normalization adds at most one bit per natural. In the nested pair the four
-- coordinates have weights 4, 2, 2 and 1, so this costs at most nine bits.
private theorem point_length {r : List Bool} {p : PointCode} (h : bitDecode r = some p) :
    (bitEncode p).length ≤ r.length + 9 := by
  obtain ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ := p
  obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts h
  obtain ⟨a, b, rfl, ha, hb⟩ := decoded_pair_parts hu
  obtain ⟨c, d, rfl, hc, hd⟩ := decoded_pair_parts hv
  have size {s : List Bool} {n : ℕ} (hs : bitDecode s = some n) : n.size ≤ s.length + 1 := by
    rw [← (show decodeNat s = n from Option.some.inj hs), ← BinaryNatEncoding.length_encodeNat,
      ← normalizeNat_eq_encode_decode]
    exact length_normalizeNat_le s
  have := size ha
  have := size hb
  have := size hc
  have := size hd
  simp only [PolyTimeKit.length_bitEncode_prod, BinaryNatEncoding.length_bitEncode,
    List.length_append, length_delimit]
  omega

private theorem length_certOf_le_of_decode {x : List Bool}
    {i : MinimumAreaPolygonalizationInstance}
    (hx : bitDecode x = some i) (σ : Equiv.Perm (Fin i.1.length)) :
    (bitEncode (certOf i.1 σ)).length ≤ 93 * (x.length + 1) ^ 2 := by
  obtain ⟨P, A, rfl, hP, -⟩ := decoded_pair_parts hx
  have hlenP : i.1.length ≤ P.length := decoded_list_length_le hP
  have hpt (p : PointCode) (hp : p ∈ i.1) : (bitEncode p).length ≤ P.length + 9 := by
    let f := fun q : PointCode => (bitEncode q).length - 9
    have hs := sum_le_of_decode f (fun _ _ h => Nat.sub_le_iff_le_add.mpr (point_length h)) hP
    exact Nat.sub_le_iff_le_add.mp ((List.le_sum_of_mem (List.mem_map_of_mem hp)).trans hs)
  have hbound : ∀ e ∈ certOf i.1 σ, (bitEncode e).length ≤ 7 * P.length + 30 := by
    intro e he
    rw [certOf, List.mem_ofFn] at he
    obtain ⟨j, rfl⟩ := he
    have := PolyTimeKit.size_le_self j.val
    have := PolyTimeKit.size_le_self (σ j).val
    have := hpt _ (List.getElem_mem (σ j).isLt)
    have := hpt _ (List.getElem_mem (σ (finRotate i.1.length j)).isLt)
    rw [PolyTimeKit.length_bitEncode_prod, PolyTimeKit.length_bitEncode_prod,
      PolyTimeKit.length_bitEncode_prod]
    simp only [BinaryNatEncoding.length_bitEncode]
    omega
  have h := PolyTimeKit.length_bitEncode_list_le hbound
  rw [show (certOf i.1 σ).length = i.1.length by simp [certOf]] at h
  refine h.trans ?_
  rw [pow_two, ← mul_assoc]
  simp only [List.length_append, length_delimit]
  rw [Nat.mul_comm i.1.length]
  exact Nat.mul_le_mul (by omega) (by omega)

/-! ### Polynomial time on decoded certificates -/

local notation "Input" => MinimumAreaPolygonalizationInstance × Certificate

private theorem polyCheckStruct : PolyRaw fun z : Input => checkStruct z.1 z.2 := by
  have hfirst : PolyRaw firstZero := by
    let d : Entry := (1, 0, ((0, 0), (0, 0)), ((0, 0), (0, 0)))
    refine (show PolyRaw (fun c : Certificate => decide ((c.headD d).1 = 0)) by fun_prop).congr ?_
    rintro (_ | e) <;> rfl
  have hrot : PolyRaw (fun c : Certificate => rotList c) := by
    refine (show PolyRaw (fun c : Certificate => c.drop 1 ++ c.take 1) by fun_prop).congr ?_
    rintro (_ | e) <;> rfl
  have hz : PolyRaw (fun c : Certificate => c.zip (rotList c)) :=
    (PolyRaw.id.pair hrot).comp PolyRaw.zip
  have h3 (n : ℕ) : decide (3 ≤ n) = !decide (n < 3) := by rw [Bool.eq_iff_iff]; simp
  simp only [checkStruct, ptCodeEq, h3]
  refine PolyRaw.and_comp (PolyRaw.and_comp (PolyRaw.and_comp ?_ (PolyRaw.snd.comp hfirst)) ?_)
    (PolyRaw.all_comp (PolyRaw.snd.comp hz) ?_)
  all_goals fun_prop

private theorem polyCheckArea : PolyRaw fun z : Input => checkArea z.1 z.2 := by
  have hsum : PolyRaw (fun l : List ℕ => l.sum) := by
    obtain ⟨S, hS, eS⟩ := (Readable.input (Γ := List ℕ)).sum
    obtain ⟨N, hN, eN⟩ := polyCanonical_nat
    exact ⟨_, hS.comp hN, fun l => eN _ _ (eS _ _ (bitDecode_bitEncode l))⟩
  have hle (a b : ℕ) : decide (a ≤ b) = !decide (b < a) := by rw [Bool.eq_iff_iff]; simp
  have hp : PolyRaw (fun c : Certificate => (c.map fun e => edgePos e.2.2.1 e.2.2.2).sum) :=
    PolyRaw.comp (g := fun l : List ℕ => l.sum) (by unfold edgePos; fun_prop) hsum
  have hn : PolyRaw (fun c : Certificate => (c.map fun e => edgeNeg e.2.2.1 e.2.2.2).sum) :=
    PolyRaw.comp (g := fun l : List ℕ => l.sum) (by unfold edgeNeg; fun_prop) hsum
  dsimp only [checkArea]
  simp only [hle]
  have hp' := (PolyRaw.snd (α := MinimumAreaPolygonalizationInstance)).comp hp
  have hn' := (PolyRaw.snd (α := MinimumAreaPolygonalizationInstance)).comp hn
  fun_prop

-- Normalize differences of natural numbers before applying the binary arithmetic rules.
private theorem polyCheckSimple : PolyRaw fun z : Input => checkSimple z.1 z.2 := by
  have sub (a b c d : ℕ) : ((a : ℤ) - b) - (c - (d : ℤ)) = ↑(a + d) - ↑(b + c) := by omega
  have add (a b c d : ℕ) : ((a : ℤ) - b) + (c - (d : ℤ)) = ↑(a + c) - ↑(b + d) := by omega
  have mul (a b c d : ℕ) : ((a : ℤ) - b) * (c - (d : ℤ)) =
      ↑(a * c + b * d) - ↑(a * d + b * c) := by push_cast; ring
  have eq0 (a b : ℕ) : decide ((a : ℤ) - b = 0) = decide (a = b) := by simp [sub_eq_zero]
  have pos (a b : ℕ) : decide (0 < (a : ℤ) - b) = decide (b < a) := by simp
  have neg (a b : ℕ) : decide ((a : ℤ) - b < 0) = decide (a < b) := by simp [sub_neg]
  have le (a b c d : ℕ) : decide ((a : ℤ) - b ≤ (c : ℤ) - d) =
      !decide (c + b < a + d) := by rw [Bool.eq_iff_iff]; simp; omega
  have eq (a b c d : ℕ) : decide ((a : ℤ) - b = (c : ℤ) - d) =
      decide (a + d = c + b) := by rw [Bool.eq_iff_iff]; simp; omega
  have hne : PolyRaw (fun e : Entry => coordNeq e.2.2.1 e.2.2.2) := by
    dsimp +instances only [coordNeq, ptCoord]
    simp only [eq]
    fun_prop
  have hcon : PolyRaw (fun p : Entry × Entry =>
      zConsecOk (ptCoord p.1.2.2.1) (ptCoord p.1.2.2.2) (ptCoord p.2.2.2.2)) := by
    simp +instances only [zConsecOk, zCross, zDot, ptCoord, sub, mul, add, eq0, pos]
    fun_prop
  have hseg : PolyRaw (fun p : Entry × Entry => zSegInter (ptCoord p.1.2.2.1)
      (ptCoord p.1.2.2.2) (ptCoord p.2.2.2.1) (ptCoord p.2.2.2.2)) := by
    dsimp only [zSegInter, zStraddles, zDir, zCross, zOnSeg, ptCoord]
    simp only [sub, mul, eq0, pos, neg, le]
    fun_prop
  have hadj (a b n : ℕ) : (a + 1 = b ∨ (b = 0 ∧ ¬a + 1 < n)) ↔
      (decide (a + 1 = b) || (decide (b = 0) && !decide (a + 1 < n))) = true := by simp
  simp only [checkSimple, edgePairOk, hadj]
  have hne' := (PolyRaw.snd (α := Input)).comp hne
  refine PolyRaw.and_comp (PolyRaw.all_comp .snd hne')
    (PolyRaw.all_comp .snd (PolyRaw.all_comp (.comp .fst .snd) ?_))
  have hp : PolyRaw (fun p : (Input × Entry) × Entry => (p.1.2, p.2)) := by fun_prop
  exact PolyRaw.ite_comp (by fun_prop) (.const true) (PolyRaw.ite (by fun_prop) (hp.comp hcon)
    (PolyRaw.ite (by fun_prop) (.const true) (hp.comp hseg).not_comp))

-- `PolyRaw` works on canonical encodings; `Test` must handle every successful decoding.
private theorem testCheck : Test fun z : Input => check z.1 z.2 = true := by
  have hpair := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hpt := polyCanonical_prod hpair hpair
  have hi := polyCanonical_prod (polyCanonical_list hpt)
    (polyCanonical_prod hpair polyCanonical_nat)
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hpt hpt)))
  obtain ⟨N, hN, eN⟩ := polyCanonical_prod hi hc
  obtain ⟨F, hF, eF⟩ := (polyCheckStruct.and_comp polyCheckSimple).and_comp polyCheckArea
  refine ⟨_, polyHead (hN.comp hF), fun s z hs => ?_⟩
  rw [Function.comp_apply, eN _ _ hs, eF, PolyRaw.encode_bool]
  rfl

/-- **MAXIMUM AREA POLYGONALIZATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem maximumAreaPolygonalization_mem_NP :
    maximumAreaPolygonalizationDec ∈ Cslib.Complexity.NP := by
  classical
  have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hpt := polyDecodable_prod hpair hpair
  have hi := polyDecodable_prod (polyDecodable_list hpt)
    (polyDecodable_prod hpair polyDecodable_nat)
  have hc := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hpt hpt)))
  obtain ⟨V, hV, h⟩ := Test.verifier (R := fun i c => check i c = true) testCheck hi hc
  refine ⟨Polynomial.C 93 * (Polynomial.X + 1) ^ 2, V, hV, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumAreaPolygonalizationInstance) x with
  | none => simp [maximumAreaPolygonalizationDec, hx, h]
  | some i =>
    simp only [maximumAreaPolygonalizationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hsimp, hbound⟩
      refine ⟨bitEncode (certOf i.1 σ), ?_, (h _ _).mpr
        ⟨i, _, hx, bitDecode_bitEncode _, check_complete hw hsimp hbound⟩⟩
      simpa using length_certOf_le_of_decode hx σ
    · rintro ⟨w, -, hv⟩
      obtain ⟨j, c, hj, -, hcheck⟩ := (h x w).mp hv
      obtain rfl := Option.some.inj (hj.symm.trans hx)
      exact check_sound hcheck

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization
