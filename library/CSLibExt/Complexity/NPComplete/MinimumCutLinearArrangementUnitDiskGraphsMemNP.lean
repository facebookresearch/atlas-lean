/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementUnitDiskGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.KeyTheorems.OWFImpliesPNeNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MINIMUM CUT LINEAR ARRANGEMENT on unit disk graphs belongs to NP

This module proves `minimumCutLinearArrangementUnitDiskGraphs_mem_NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementUnitDiskGraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.PlanarKMeans (RatCode point)
open MetaMathlibExt.Complexity.NPComplete.UnitDiskDominatingSet (unitDiskGraph)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)
open MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP (polyListEq)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open GraphColoring.Verification.Top (decode_delimit_append)
open MinimumCutLinearArrangement
  (MinimumCutLinearArrangementInstance minimumCutLinearArrangementDec)

/-! ### Closeness of two centers -/

-- The two parts `u` and `v` of the numerator `u - v` of the difference of the coordinates `r` and
-- `s` over the denominator `r.2 * s.2`, packed as `(u² + v², 2uv)`, so that the squared numerator
-- is the first component minus the second.
private def gapSq (r s : RatCode) : ℕ × ℕ :=
  let u := r.1.1 * s.2 + s.1.2 * r.2
  let v := s.1.1 * r.2 + r.1.2 * s.2
  (u * u + v * v, u * v + u * v)

-- The squared product of the denominators of two coordinates.
private def denSqN (r s : RatCode) : ℕ := r.2 * s.2 * (r.2 * s.2)

-- Two centers at Euclidean distance at most `1`, with the denominators cleared.
private def Close (p q : RatCode × RatCode) : Prop :=
  (gapSq p.1 q.1).1 * denSqN p.2 q.2 + (gapSq p.2 q.2).1 * denSqN p.1 q.1 ≤
    denSqN p.1 q.1 * denSqN p.2 q.2 + (gapSq p.1 q.1).2 * denSqN p.2 q.2 +
      (gapSq p.2 q.2).2 * denSqN p.1 q.1

-- The squared difference of two coordinates with positive denominators, over the squared product
-- of the denominators.
private theorem sq_sub_val {r s : RatCode} (hr : 0 < r.2) (hs : 0 < s.2) :
    (r.val - s.val) ^ 2 = (((gapSq r s).1 : ℚ) - (gapSq r s).2) / (denSqN r s : ℚ) := by
  have hr' : (r.2 : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs' : (s.2 : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
  simp only [RatCode.val, gapSq, denSqN]
  push_cast
  field_simp
  ring

private theorem close_iff {p q : RatCode × RatCode} (hp : 0 < p.1.2 ∧ 0 < p.2.2)
    (hq : 0 < q.1.2 ∧ 0 < q.2.2) : Close p q ↔ dist (point p) (point q) ≤ 1 := by
  have hx : (0 : ℚ) < (denSqN p.1 q.1 : ℚ) := by
    have : 0 < p.1.2 * q.1.2 := Nat.mul_pos hp.1 hq.1
    exact_mod_cast Nat.mul_pos this this
  have hy : (0 : ℚ) < (denSqN p.2 q.2 : ℚ) := by
    have : 0 < p.2.2 * q.2.2 := Nat.mul_pos hp.2 hq.2
    exact_mod_cast Nat.mul_pos this this
  have hdist : dist (point p) (point q) ≤ 1 ↔
      (p.1.val - q.1.val) ^ 2 + (p.2.val - q.2.val) ^ 2 ≤ 1 := by
    rw [EuclideanSpace.dist_eq, Real.sqrt_le_one, Fin.sum_univ_two]
    simp only [point, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.dist_eq, sq_abs]
    exact_mod_cast Iff.rfl
  rw [hdist, sq_sub_val hp.1 hq.1, sq_sub_val hp.2 hq.2, div_add_div _ _ hx.ne' hy.ne',
    div_le_one (mul_pos hx hy), Close]
  rw [← Nat.cast_le (α := ℚ)]
  push_cast
  constructor <;> intro h <;> linarith

/-! ### The test on raw bit strings -/

-- Binary sum and product of two binary naturals.
private def addB (a b : List Bool) : List Bool := encodeNat (decodeNat a + decodeNat b)
private def mulB (a b : List Bool) : List Bool := encodeNat (decodeNat a * decodeNat b)

-- The fields of a raw rational code `((a, b), d)`.
private def numPos (r : List Bool) : List Bool := firstFrame (firstFrame r)
private def numNeg (r : List Bool) : List Bool := afterFrame (firstFrame r)
private def denom (r : List Bool) : List Bool := afterFrame r

-- The parts `u` and `v` of `gapSq` on raw codes.
private def gapU (r s : List Bool) : List Bool :=
  addB (mulB (numPos r) (denom s)) (mulB (numNeg s) (denom r))
private def gapV (r s : List Bool) : List Bool :=
  addB (mulB (numPos s) (denom r)) (mulB (numNeg r) (denom s))

-- `u² + v²`, `2uv` and the squared product of the denominators.
private def gapA (r s : List Bool) : List Bool :=
  addB (mulB (gapU r s) (gapU r s)) (mulB (gapV r s) (gapV r s))
private def gapB (r s : List Bool) : List Bool :=
  addB (mulB (gapU r s) (gapV r s)) (mulB (gapU r s) (gapV r s))
private def denSq (r s : List Bool) : List Bool :=
  mulB (mulB (denom r) (denom s)) (mulB (denom r) (denom s))

-- The two sides of `Close` on raw centers.
private def closeL (p q : List Bool) : List Bool :=
  addB (mulB (gapA (firstFrame p) (firstFrame q)) (denSq (afterFrame p) (afterFrame q)))
    (mulB (gapA (afterFrame p) (afterFrame q)) (denSq (firstFrame p) (firstFrame q)))
private def closeR (p q : List Bool) : List Bool :=
  addB (addB (mulB (denSq (firstFrame p) (firstFrame q)) (denSq (afterFrame p) (afterFrame q)))
      (mulB (gapB (firstFrame p) (firstFrame q)) (denSq (afterFrame p) (afterFrame q))))
    (mulB (gapB (afterFrame p) (afterFrame q)) (denSq (firstFrame p) (firstFrame q)))

-- Two raw centers at distance at most `1`.
private def closeB (p q : List Bool) : Bool :=
  !decide (decodeNat (closeR p q) < decodeNat (closeL p q))

-- Two raw coordinates with the same value, by cross-multiplication.
private def sameCoord (r s : List Bool) : Bool :=
  decide (decodeNat (gapU r s) = decodeNat (gapV r s))

-- Two raw centers with the same coordinates.
private def sameB (p q : List Bool) : Bool :=
  sameCoord (firstFrame p) (firstFrame q) && sameCoord (afterFrame p) (afterFrame q)

@[simp] private theorem decodeNat_addB (a b : List Bool) :
    decodeNat (addB a b) = decodeNat a + decodeNat b := decode_encodeNat _

@[simp] private theorem decodeNat_mulB (a b : List Bool) :
    decodeNat (mulB a b) = decodeNat a * decodeNat b := decode_encodeNat _

private theorem ratFields {r : List Bool} {q : RatCode} (h : bitDecode r = some q) :
    decodeNat (numPos r) = q.1.1 ∧ decodeNat (numNeg r) = q.1.2 ∧ decodeNat (denom r) = q.2 := by
  obtain ⟨hn, hd⟩ := decode_pair_fields h
  obtain ⟨ha, hb⟩ := decode_pair_fields hn
  exact ⟨Option.some.inj ha, Option.some.inj hb, Option.some.inj hd⟩

private theorem gapU_V {r s : List Bool} {a b : RatCode} (hr : bitDecode r = some a)
    (hs : bitDecode s = some b) :
    decodeNat (gapU r s) = a.1.1 * b.2 + b.1.2 * a.2 ∧
      decodeNat (gapV r s) = b.1.1 * a.2 + a.1.2 * b.2 := by
  obtain ⟨r1, r2, r3⟩ := ratFields hr
  obtain ⟨s1, s2, s3⟩ := ratFields hs
  refine ⟨?_, ?_⟩ <;> simp only [gapU, gapV, decodeNat_addB, decodeNat_mulB, r1, r2, r3, s1, s2, s3]

private theorem closeB_iff {p q : List Bool} {a b : RatCode × RatCode} (hp : bitDecode p = some a)
    (hq : bitDecode q = some b) : closeB p q = true ↔ Close a b := by
  obtain ⟨px, py⟩ := decode_pair_fields hp
  obtain ⟨qx, qy⟩ := decode_pair_fields hq
  obtain ⟨ux, vx⟩ := gapU_V px qx
  obtain ⟨uy, vy⟩ := gapU_V py qy
  have dx := (ratFields px).2.2
  have dy := (ratFields py).2.2
  have ex := (ratFields qx).2.2
  have ey := (ratFields qy).2.2
  simp only [closeB, closeL, closeR, gapA, gapB, denSq, decodeNat_addB, decodeNat_mulB, ux, vx,
    uy, vy, dx, dy, ex, ey, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, Close, gapSq,
    denSqN]

-- Two raw coordinates with positive denominators have the same value exactly when `sameCoord`.
private theorem sameCoord_iff {r s : List Bool} {a b : RatCode} (hr : bitDecode r = some a)
    (hs : bitDecode s = some b) (ha : 0 < a.2) (hb : 0 < b.2) :
    sameCoord r s = true ↔ a.val = b.val := by
  obtain ⟨u, v⟩ := gapU_V hr hs
  rw [sameCoord, decide_eq_true_eq, u, v]
  have ha' : (a.2 : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b.2 : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [RatCode.val]
  push_cast
  rw [div_eq_div_iff ha' hb']
  constructor
  · intro h
    have h' := congrArg (fun n : ℕ => (n : ℚ)) h
    push_cast at h'
    linarith
  · intro h
    have h' : ((a.1.1 * b.2 + b.1.2 * a.2 : ℕ) : ℚ) = ((b.1.1 * a.2 + a.1.2 * b.2 : ℕ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h'

/-! ### The unit disk test -/

-- Positive denominators at every raw center.
private def posOk (P : List Bool) : Bool :=
  allF (fun _ p => decide (0 < decodeNat (denom (firstFrame p))) &&
    decide (0 < decodeNat (denom (afterFrame p)))) [] P

-- Raw centers with the same coordinates are the same raw frame.
private def valInj (P : List Bool) : Bool :=
  allF (fun P p => allF (fun p q => !sameB p q || decide (p = q)) p P) P P

-- An entry of the edge list with both endpoints in range and distinct joins two close centers.
private def edgeOk (P e : List Bool) : Bool :=
  !(frameLt (firstFrame e) P && frameLt (afterFrame e) P &&
      !decide (decodeNat (firstFrame e) = decodeNat (afterFrame e))) ||
    closeB (frameAt (firstFrame e) P) (frameAt (afterFrame e) P)

-- An entry of the edge list, with both endpoints in range, joins the raw centers `p` and `q`, in
-- either order; the context `c` holds the centers `P`, then `p` and `q`.
private def joins (c e : List Bool) : Bool :=
  frameLt (firstFrame e) (firstFrame c) && frameLt (afterFrame e) (firstFrame c) &&
    ((decide (frameAt (firstFrame e) (firstFrame c) = firstFrame (afterFrame c)) &&
        decide (frameAt (afterFrame e) (firstFrame c) = afterFrame (afterFrame c))) ||
      (decide (frameAt (firstFrame e) (firstFrame c) = afterFrame (afterFrame c)) &&
        decide (frameAt (afterFrame e) (firstFrame c) = firstFrame (afterFrame c))))

-- Two distinct close raw centers are joined by an entry of the edge list; the context `c` holds the
-- centers and the edge list, then the first center `p`.
private def pairOk (c q : List Bool) : Bool :=
  decide (afterFrame c = q) || !closeB (afterFrame c) q ||
    anyF joins (delimit (firstFrame (firstFrame c)) ++ (delimit (afterFrame c) ++ q))
      (afterFrame (firstFrame c))

-- Every pair of distinct close raw centers is joined by an entry of the edge list.
private def coveredOk (P E : List Bool) : Bool :=
  allF (fun c p => allF pairOk (delimit c ++ p) (firstFrame c)) (delimit P ++ E) P

-- The unit disk test on a raw instance.
private def diskB (x : List Bool) : Bool :=
  posOk (firstFrame x) && FrameCount.countCheck false (firstFrame x) [true, true] &&
    valInj (firstFrame x) && allF edgeOk (firstFrame x) (firstFrame (afterFrame x)) &&
      coveredOk (firstFrame x) (firstFrame (afterFrame x))

-- An instance passes the test: positive denominators, distinct centers, and its edge list is the
-- unit disk graph of the centers.
private def Disk (i : MinimumCutLinearArrangementUnitDiskGraphsInstance) : Prop :=
  (∀ p ∈ i.1, 0 < p.1.2 ∧ 0 < p.2.2) ∧ (i.1.map fun p => (p.1.val, p.2.val)).Nodup ∧
    Cslib.Complexity.Karp.edgeGraph i.1.length i.2.1 = unitDiskGraph i.1

/-! ### The test decides `Disk` -/

-- The center a raw frame decodes to.
private def centerOf (b : List Bool) : RatCode × RatCode := (bitDecode b).getD default

private theorem decode_centers {bs : List (List Bool)} {P : List (RatCode × RatCode)}
    (h : List.Forall₂ (fun b a => bitDecode b = some a) bs P) :
    P = bs.map centerOf ∧ ∀ b ∈ bs, bitDecode b = some (centerOf b) := by
  induction h with
  | nil => simp
  | cons hb _ ih =>
    refine ⟨by rw [ih.1, List.map_cons, centerOf, hb, Option.getD_some], fun b hb' => ?_⟩
    rcases List.mem_cons.mp hb' with rfl | hb'
    · rw [centerOf, hb, Option.getD_some]
    · exact ih.2 b hb'

private theorem close_comm {p q : RatCode × RatCode} (hp : 0 < p.1.2 ∧ 0 < p.2.2)
    (hq : 0 < q.1.2 ∧ 0 < q.2.2) : Close p q ↔ Close q p := by
  rw [close_iff hp hq, close_iff hq hp, dist_comm]

private theorem sameB_iff {p q : List Bool} {a b : RatCode × RatCode} (hp : bitDecode p = some a)
    (hq : bitDecode q = some b) (ha : 0 < a.1.2 ∧ 0 < a.2.2) (hb : 0 < b.1.2 ∧ 0 < b.2.2) :
    sameB p q = true ↔ (a.1.val, a.2.val) = (b.1.val, b.2.val) := by
  obtain ⟨px, py⟩ := decode_pair_fields hp
  obtain ⟨qx, qy⟩ := decode_pair_fields hq
  rw [sameB, Bool.and_eq_true, sameCoord_iff px qx ha.1 hb.1, sameCoord_iff py qy ha.2 hb.2,
    Prod.mk.injEq]

-- The raw frames of the centers are distinct exactly when `countCheck` passes.
private theorem countCheck_iff {x : List Bool} {bs : List (List Bool)}
    (h : undelimitBlocks x = some bs) :
    FrameCount.countCheck false x [true, true] = true ↔ bs.Nodup := by
  rw [List.nodup_iff_count_le_one]
  simp only [FrameCount.countCheck, h, List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not,
    List.length_cons, List.length_nil, not_le]
  constructor
  · intro hc b
    by_cases hb : b ∈ bs
    · exact Nat.le_of_lt_succ (hc b hb)
    · rw [List.count_eq_zero_of_not_mem hb]
      exact Nat.zero_le _
  · intro hc b _
    exact Nat.lt_succ_of_le (hc b)

private theorem posOk_iff {x : List Bool} {P : List (RatCode × RatCode)}
    (h : bitDecode x = some P) :
    posOk x = true ↔ ∀ p ∈ P, 0 < p.1.2 ∧ 0 < p.2.2 := by
  rw [posOk, allF_decode
    (Q := fun p : RatCode × RatCode => decide (0 < p.1.2) && decide (0 < p.2.2)) h fun b a hb => by
      obtain ⟨hx, hy⟩ := decode_pair_fields hb
      rw [(ratFields hx).2.2, (ratFields hy).2.2]]
  simp [List.all_eq_true]

private theorem distinct_iff {x : List Bool} {bs : List (List Bool)}
    (h : undelimitBlocks x = some bs)
    (hdec : ∀ b ∈ bs, bitDecode b = some (centerOf b))
    (hpos : ∀ b ∈ bs, 0 < (centerOf b).1.2 ∧ 0 < (centerOf b).2.2) :
    (bs.Nodup ∧ valInj x = true) ↔
      ((bs.map centerOf).map fun p => (p.1.val, p.2.val)).Nodup := by
  rw [List.map_map]
  have hinj : valInj x = true ↔ ∀ p ∈ bs, ∀ q ∈ bs,
      ((fun p => (p.1.val, p.2.val)) ∘ centerOf) p = ((fun p => (p.1.val, p.2.val)) ∘ centerOf) q →
        p = q := by
    simp only [valInj, allF, h, List.all_eq_true]
    refine forall₂_congr fun p hp => forall₂_congr fun q hq => ?_
    rw [Function.comp_apply, Function.comp_apply,
      ← sameB_iff (hdec p hp) (hdec q hq) (hpos p hp) (hpos q hq)]
    cases sameB p q <;> simp
  rw [hinj]
  constructor
  · rintro ⟨hn, hi⟩
    exact (List.nodup_map_iff_inj_on hn).mpr hi
  · intro hm
    exact ⟨hm.of_map _, (List.nodup_map_iff_inj_on (hm.of_map _)).mp hm⟩

private theorem edgesOk_iff {x X : List Bool} {bs : List (List Bool)} {E : List (ℕ × ℕ)}
    (h : undelimitBlocks x = some bs) (hE : bitDecode X = some E)
    (hdec : ∀ b ∈ bs, bitDecode b = some (centerOf b)) :
    allF edgeOk x X = true ↔ ∀ e ∈ E, ∀ (hu : e.1 < bs.length) (hv : e.2 < bs.length),
      e.1 ≠ e.2 → Close (centerOf bs[e.1]) (centerOf bs[e.2]) := by
  rw [allF_decode (Q := fun e : ℕ × ℕ => !(decide (e.1 < bs.length) && decide (e.2 < bs.length) &&
      !decide (e.1 = e.2)) || closeB (bs.getD e.1 []) (bs.getD e.2 [])) hE fun b e hb => by
    obtain ⟨hu, hv⟩ := decode_pair_fields hb
    simp only [edgeOk, frameLt, frameAt, h, Option.some.inj hu, Option.some.inj hv]]
  simp only [List.all_eq_true]
  refine forall₂_congr fun e _ => ?_
  by_cases hu : e.1 < bs.length
  · by_cases hv : e.2 < bs.length
    · have hcb := closeB_iff (hdec _ (List.getElem_mem hu)) (hdec _ (List.getElem_mem hv))
      rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv]
      by_cases he : e.1 = e.2 <;> simp [hu, hv, he, hcb]
    · simp [hu, hv]
  · simp [hu]

private theorem coveredOk_iff {x X : List Bool} {bs : List (List Bool)} {E : List (ℕ × ℕ)}
    (h : undelimitBlocks x = some bs) (hE : bitDecode X = some E)
    (hdec : ∀ b ∈ bs, bitDecode b = some (centerOf b)) (hnd : bs.Nodup) :
    coveredOk x X = true ↔ ∀ (i j : ℕ) (hi : i < bs.length) (hj : j < bs.length), i ≠ j →
      Close (centerOf bs[i]) (centerOf bs[j]) → (i, j) ∈ E ∨ (j, i) ∈ E := by
  have hany : ∀ p q, anyF joins (delimit x ++ (delimit p ++ q)) X =
      E.any fun e => decide (e.1 < bs.length) && decide (e.2 < bs.length) &&
        ((decide (bs.getD e.1 [] = p) && decide (bs.getD e.2 [] = q)) ||
          (decide (bs.getD e.1 [] = q) && decide (bs.getD e.2 [] = p))) := fun p q =>
    anyF_decode hE fun b e hb => by
      obtain ⟨hu, hv⟩ := decode_pair_fields hb
      simp only [joins, firstFrame_delimit, afterFrame_delimit, frameLt, frameAt, h,
        Option.some.inj hu, Option.some.inj hv]
  simp only [coveredOk, allF, h, firstFrame_delimit, afterFrame_delimit, List.all_eq_true, pairOk,
    hany]
  -- A raw center of the list is the frame at a unique index.
  have hidx : ∀ {u i : ℕ} (hi : i < bs.length), (u < bs.length ∧ bs.getD u [] = bs[i]) ↔ u = i := by
    intro u i hi
    constructor
    · rintro ⟨hu, he⟩
      rw [List.getD_eq_getElem _ _ hu] at he
      exact (hnd.getElem_inj_iff).mp he
    · rintro rfl
      exact ⟨hi, List.getD_eq_getElem _ _ hi⟩
  constructor
  · intro hc i j hi hj hij hclose
    have hcl :=
      (closeB_iff (hdec _ (List.getElem_mem hi)) (hdec _ (List.getElem_mem hj))).mpr hclose
    have := hc _ (List.getElem_mem hi) _ (List.getElem_mem hj)
    simp only [Bool.or_eq_true, decide_eq_true_eq, hcl, Bool.not_true, Bool.false_eq_true,
      or_false, List.any_eq_true, Bool.and_eq_true] at this
    rcases this with heq | ⟨⟨u, v⟩, he, ⟨⟨hu, hv⟩, hpq⟩⟩
    · exact absurd ((hnd.getElem_inj_iff).mp heq) hij
    · rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain rfl := (hidx hi).mp ⟨hu, h1⟩
        obtain rfl := (hidx hj).mp ⟨hv, h2⟩
        exact Or.inl he
      · obtain rfl := (hidx hj).mp ⟨hu, h1⟩
        obtain rfl := (hidx hi).mp ⟨hv, h2⟩
        exact Or.inr he
  · intro hc p hp q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    by_cases hij : i = j
    · subst hij
      simp
    have hne : bs[i] ≠ bs[j] := fun heq => hij ((hnd.getElem_inj_iff).mp heq)
    cases hcl : closeB bs[i] bs[j]
    · simp
    · have hclose :=
        (closeB_iff (hdec _ (List.getElem_mem hi)) (hdec _ (List.getElem_mem hj))).mp hcl
      simp only [Bool.or_eq_true, decide_eq_true_eq, hne, false_or, Bool.not_true,
        Bool.false_eq_true, List.any_eq_true, Bool.and_eq_true]
      rcases hc i j hi hj hij hclose with he | he
      · exact ⟨_, he, ⟨⟨hi, hj⟩, Or.inl ⟨List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj⟩⟩⟩
      · exact ⟨_, he, ⟨⟨hj, hi⟩, Or.inr ⟨List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi⟩⟩⟩

private theorem graph_iff {P : List (RatCode × RatCode)} {E : List (ℕ × ℕ)}
    (hpos : ∀ p ∈ P, 0 < p.1.2 ∧ 0 < p.2.2) :
    Cslib.Complexity.Karp.edgeGraph P.length E = unitDiskGraph P ↔
      (∀ e ∈ E, ∀ (hu : e.1 < P.length) (hv : e.2 < P.length), e.1 ≠ e.2 → Close P[e.1] P[e.2]) ∧
        ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i ≠ j → Close P[i] P[j] →
          (i, j) ∈ E ∨ (j, i) ∈ E := by
  have hc : ∀ {i j : ℕ} (hi : i < P.length) (hj : j < P.length),
      dist (point P[i]) (point P[j]) ≤ 1 ↔ Close P[i] P[j] := fun hi hj =>
    (close_iff (hpos _ (List.getElem_mem hi)) (hpos _ (List.getElem_mem hj))).symm
  have hsym : ∀ {i j : ℕ} (hi : i < P.length) (hj : j < P.length),
      Close P[i] P[j] ↔ Close P[j] P[i] := fun hi hj =>
    close_comm (hpos _ (List.getElem_mem hi)) (hpos _ (List.getElem_mem hj))
  rw [SimpleGraph.ext_iff]
  simp only [funext_iff, eq_iff_iff, Cslib.Complexity.Karp.edgeGraph, unitDiskGraph,
    SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff, Fin.forall_iff]
  constructor
  · intro H
    refine ⟨fun e he hu hv hne => ?_, fun i j hi hj hij hcl => ?_⟩
    · obtain ⟨-, hd⟩ := (H e.1 hu e.2 hv).mp ⟨hne, Or.inl he⟩
      rcases hd with hd | hd
      · exact (hc hu hv).mp hd
      · exact (hsym hu hv).mpr ((hc hv hu).mp hd)
    · exact ((H i hi j hj).mpr ⟨hij, Or.inl ((hc hi hj).mpr hcl)⟩).2
  · rintro ⟨hE, hcov⟩ i hi j hj
    constructor
    · rintro ⟨hij, hm | hm⟩
      · exact ⟨hij, Or.inl ((hc hi hj).mpr (hE (i, j) hm hi hj hij))⟩
      · exact ⟨hij, Or.inr ((hc hj hi).mpr (hE (j, i) hm hj hi (Ne.symm hij)))⟩
    · rintro ⟨hij, hd | hd⟩
      · exact ⟨hij, hcov i j hi hj hij ((hc hi hj).mp hd)⟩
      · exact ⟨hij, hcov i j hi hj hij ((hsym hi hj).mpr ((hc hj hi).mp hd))⟩

private theorem diskB_iff {x : List Bool} {i : MinimumCutLinearArrangementUnitDiskGraphsInstance}
    (hx : bitDecode x = some i) : diskB x = true ↔ Disk i := by
  obtain ⟨P, E, K⟩ := i
  obtain ⟨hP, hEK⟩ := decode_pair_fields hx
  obtain ⟨hE, -⟩ := decode_pair_fields hEK
  obtain ⟨bs, hPx, hF⟩ := MaximumWeightConnectedSubgraph.frames_of_decode hP
  have hbs : undelimitBlocks (firstFrame x) = some bs := by
    rw [hPx]
    exact undelimitBlocks_flatten_delimit bs
  obtain ⟨rfl, hdec⟩ := decode_centers hF
  have hpos_iff : (∀ p ∈ bs.map centerOf, 0 < p.1.2 ∧ 0 < p.2.2) ↔
      ∀ b ∈ bs, 0 < (centerOf b).1.2 ∧ 0 < (centerOf b).2.2 := List.forall_mem_map
  simp only [diskB, Bool.and_eq_true, Disk]
  rw [posOk_iff hP]
  constructor
  · rintro ⟨⟨⟨⟨hpos, hcc⟩, hvi⟩, heo⟩, hco⟩
    have hnd := (countCheck_iff hbs).mp hcc
    refine ⟨hpos, (distinct_iff hbs hdec (hpos_iff.mp hpos)).mp ⟨hnd, hvi⟩,
      (graph_iff hpos).mpr ⟨?_, ?_⟩⟩
    · simpa [List.getElem_map] using (edgesOk_iff hbs hE hdec).mp heo
    · simpa [List.getElem_map] using (coveredOk_iff hbs hE hdec hnd).mp hco
  · rintro ⟨hpos, hvals, hgraph⟩
    obtain ⟨hnd, hvi⟩ := (distinct_iff hbs hdec (hpos_iff.mp hpos)).mpr hvals
    obtain ⟨hE', hcov⟩ := (graph_iff hpos).mp hgraph
    refine ⟨⟨⟨⟨hpos, (countCheck_iff hbs).mpr hnd⟩, hvi⟩, ?_⟩, ?_⟩
    · exact (edgesOk_iff hbs hE hdec).mpr (by simpa [List.getElem_map] using hE')
    · exact (coveredOk_iff hbs hE hdec hnd).mpr (by simpa [List.getElem_map] using hcov)

/-! ### The test runs in polynomial time -/

private theorem polyGap {r s : List Bool → List Bool} (hr : IsPolyTime r) (hs : IsPolyTime s) :
    IsPolyTime (fun x => gapU (r x) (s x)) ∧ IsPolyTime (fun x => gapV (r x) (s x)) ∧
      IsPolyTime (fun x => denSq (r x) (s x)) := by
  have hpr := (hr.comp polyFirstFrame).comp polyFirstFrame
  have hnr := (hr.comp polyFirstFrame).comp polyAfterFrame
  have hdr := hr.comp polyAfterFrame
  have hps := (hs.comp polyFirstFrame).comp polyFirstFrame
  have hns := (hs.comp polyFirstFrame).comp polyAfterFrame
  have hds := hs.comp polyAfterFrame
  exact ⟨polyEncodeAdd (polyEncodeMul hpr hds) (polyEncodeMul hns hdr),
    polyEncodeAdd (polyEncodeMul hps hdr) (polyEncodeMul hnr hds),
    polyEncodeMul (polyEncodeMul hdr hds) (polyEncodeMul hdr hds)⟩

private theorem polyCloseB {p q : List Bool → List Bool} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun x => closeB (p x) (q x) := by
  obtain ⟨ux, vx, dx⟩ := polyGap (hp.comp polyFirstFrame) (hq.comp polyFirstFrame)
  obtain ⟨uy, vy, dy⟩ := polyGap (hp.comp polyAfterFrame) (hq.comp polyAfterFrame)
  have ax := polyEncodeAdd (polyEncodeMul ux ux) (polyEncodeMul vx vx)
  have ay := polyEncodeAdd (polyEncodeMul uy uy) (polyEncodeMul vy vy)
  have bx := polyEncodeAdd (polyEncodeMul ux vx) (polyEncodeMul ux vx)
  have by' := polyEncodeAdd (polyEncodeMul uy vy) (polyEncodeMul uy vy)
  exact polyNotB (polyNatLt
    (polyEncodeAdd (polyEncodeAdd (polyEncodeMul dx dy) (polyEncodeMul bx dy))
      (polyEncodeMul by' dx))
    (polyEncodeAdd (polyEncodeMul ax dy) (polyEncodeMul ay dx)))

private theorem polySameB {p q : List Bool → List Bool} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun x => sameB (p x) (q x) := by
  obtain ⟨ux, vx, -⟩ := polyGap (hp.comp polyFirstFrame) (hq.comp polyFirstFrame)
  obtain ⟨uy, vy, -⟩ := polyGap (hp.comp polyAfterFrame) (hq.comp polyAfterFrame)
  exact combine Bool.and (polyNatEq ux vx) (polyNatEq uy vy)

private theorem polyDiskB : IsPolyTime diskB := by
  have hid : IsPolyTime fun x : List Bool => x := polyDecode polyEncode
  have C := polyFirstFrame
  have X := polyAfterFrame
  have hP := C
  have hE := X.comp C
  -- Positive denominators.
  have h0 : ∀ {r : List Bool → List Bool}, IsPolyTime r →
      IsPolyTime fun x => decide (0 < decodeNat (r x)) :=
    fun hr => polyNatLt (a := fun _ => []) (polyConst []) hr
  have hpos : IsPolyTime fun x => posOk (firstFrame x) :=
    polyAllF (P := fun _ p => decide (0 < decodeNat (denom (firstFrame p))) &&
      decide (0 < decodeNat (denom (afterFrame p))))
      (combine Bool.and (h0 ((X.comp C).comp X)) (h0 ((X.comp X).comp X))) (polyConst []) hP
  -- Distinct raw frames.
  have hcc : IsPolyTime fun x => FrameCount.countCheck false (firstFrame x) [true, true] :=
    (polyPair hP (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false)
  -- Equal coordinates give equal raw frames.
  have hvi : IsPolyTime fun x => valInj (firstFrame x) :=
    polyAllF (P := fun P p => allF (fun p q => !sameB p q || decide (p = q)) p P)
      (polyAllF (P := fun p q => !sameB p q || decide (p = q))
        (combine Bool.or (polyNotB (polySameB C X)) ((polyPair C X).comp polyListEq)) X C) hP hP
  -- Edges join close centers.
  have hed : IsPolyTime fun x => allF edgeOk (firstFrame x) (firstFrame (afterFrame x)) := by
    have h1 := X.comp C
    have h2 := X.comp X
    exact polyAllF (P := edgeOk) (combine Bool.or (polyNotB (combine Bool.and (combine Bool.and
      (polyFrameLt h1 C) (polyFrameLt h2 C)) (polyNotB (polyNatEq h1 h2))))
      (polyCloseB (polyFrameAt h1 C) (polyFrameAt h2 C))) hP hE
  -- Close pairs are edges.
  have hco : IsPolyTime fun x => coveredOk (firstFrame x) (firstFrame (afterFrame x)) := by
    -- `joins` on a context `c` and an entry `e`.
    have hj : IsPolyTime fun s => joins (firstFrame s) (afterFrame s) := by
      have e1 := X.comp C
      have e2 := X.comp X
      have cP := C.comp C
      have cp := (C.comp X).comp C
      have cq := (C.comp X).comp X
      exact combine Bool.and (combine Bool.and (polyFrameLt e1 cP) (polyFrameLt e2 cP))
        (combine Bool.or
          (combine Bool.and ((polyPair (polyFrameAt e1 cP) cp).comp polyListEq)
            ((polyPair (polyFrameAt e2 cP) cq).comp polyListEq))
          (combine Bool.and ((polyPair (polyFrameAt e1 cP) cq).comp polyListEq)
            ((polyPair (polyFrameAt e2 cP) cp).comp polyListEq)))
    -- `pairOk` on a context `c` and a center `q`.
    have hpair : IsPolyTime fun s => pairOk (firstFrame s) (afterFrame s) := by
      have cp := C.comp X
      have cP := (C.comp C).comp C
      have cE := (C.comp C).comp X
      exact combine Bool.or
        (combine Bool.or ((polyPair cp X).comp polyListEq) (polyNotB (polyCloseB cp X)))
        (polyAnyF (P := joins) hj
          (polyAppend (cP.comp polyDelimit) (polyAppend (cp.comp polyDelimit) X)) cE)
    exact polyAllF (P := fun c p => allF pairOk (delimit c ++ p) (firstFrame c))
      (polyAllF (P := pairOk) hpair (polyAppend (C.comp polyDelimit) X) (C.comp C))
      (polyAppend (hP.comp polyDelimit) hE) hP
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hpos hcc) hvi) hed)
    hco

/-! ### The reduction -/

-- The number of raw centers, in unary: each frame becomes the single bit `false`.
private def countP (x : List Bool) : ℕ :=
  (FrameMap.frameMap (fun (_ : Unit) _ => ((), [])) (fun _ => []) () (firstFrame x)).length

-- A decodable instance that passes the unit disk test goes to `(|P|, E, K)`, reusing the raw edge
-- list and bound; anything else goes to a fixed instance whose bound `0` is not positive.
private def reduce (x : List Bool) : List Bool :=
  if (bitDecode (α := MinimumCutLinearArrangementUnitDiskGraphsInstance) x).isSome && diskB x then
    delimit (bitEncode (countP x)) ++ afterFrame x
  else bitEncode ((0, [], 0) : MinimumCutLinearArrangementInstance)

private theorem countP_eq {x : List Bool} {P : List (RatCode × RatCode)}
    (h : bitDecode (firstFrame x) = some P) : countP x = P.length := by
  obtain ⟨bs, hx, hF⟩ := MaximumWeightConnectedSubgraph.frames_of_decode h
  have hnil : ∀ b : List Bool, scan (fun (_ : Unit) _ => ((), [])) (fun _ => []) () b = [] := by
    intro b
    induction b with
    | nil => rfl
    | cons _ _ ih => simpa [scan] using ih
  rw [countP, hx, FrameMap.frameMap_frames, ← hF.length_eq]
  simp [hnil, delimit]

private theorem polyReduce : IsPolyTime reduce := by
  have hid : IsPolyTime fun x : List Bool => x := polyDecode polyEncode
  have hn := polyDecodable_nat
  have hr := polyDecodable_prod (polyDecodable_prod hn hn) hn
  have hi := polyDecodable_prod (polyDecodable_list (polyDecodable_prod hr hr))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn)
  have hc : PolyCount countP :=
    PolyCount.length (polyFirstFrame.comp (FrameMap.polyFrameMap _ _ _))
  exact polyIte (combine Bool.and (hi _ hid) polyDiskB)
    (polyAppend (hc.binary.comp polyDelimit) polyAfterFrame) (polyConst _)

private theorem reduce_correct (x : List Bool) :
    minimumCutLinearArrangementUnitDiskGraphsDec x = minimumCutLinearArrangementDec (reduce x) := by
  have hno : minimumCutLinearArrangementDec
      (bitEncode ((0, [], 0) : MinimumCutLinearArrangementInstance)) = false := by
    simp [minimumCutLinearArrangementDec, bitDecode_bitEncode,
      MinimumCutLinearArrangement.WellFormed]
  cases hx : bitDecode (α := MinimumCutLinearArrangementUnitDiskGraphsInstance) x with
  | none =>
    simp only [minimumCutLinearArrangementUnitDiskGraphsDec, hx, reduce, Option.isSome_none,
      Bool.false_and, Bool.false_eq_true, ite_false, hno]
  | some i =>
    obtain ⟨P, E, K⟩ := i
    obtain ⟨hP, hEK⟩ := decode_pair_fields hx
    by_cases hd : diskB x = true
    · have hdisk := (diskB_iff hx).mp hd
      have hdec : bitDecode (α := MinimumCutLinearArrangementInstance) (reduce x) =
          some (P.length, E, K) := by
        simp only [reduce, hx, Option.isSome_some, hd, Bool.and_self, ite_true]
        rw [decode_delimit_append, bitDecode_bitEncode, countP_eq hP]
        simp [hEK]
      simp only [minimumCutLinearArrangementUnitDiskGraphsDec, hx, minimumCutLinearArrangementDec,
        hdec, WellFormed, MinimumCutLinearArrangementUnitDiskGraphsFeasible,
        toMinimumCutLinearArrangement]
      exact decide_eq_decide.mpr ⟨fun h => ⟨h.1.2.2.1, h.2⟩,
        fun h => ⟨⟨hdisk.1, hdisk.2.1, h.1, hdisk.2.2⟩, h.2⟩⟩
    · have hr : reduce x = bitEncode ((0, [], 0) : MinimumCutLinearArrangementInstance) := by
        simp [reduce, hd]
      rw [hr, hno]
      simp only [minimumCutLinearArrangementUnitDiskGraphsDec, hx, decide_eq_false_iff_not]
      rintro ⟨⟨hpos, hnd, -, hg⟩, -⟩
      exact hd ((diskB_iff hx).mpr ⟨hpos, hnd, hg⟩)

/-- **MINIMUM CUT LINEAR ARRANGEMENT (CUTWIDTH) on unit disk graphs belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumCutLinearArrangementUnitDiskGraphs_mem_NP :
    minimumCutLinearArrangementUnitDiskGraphsDec ∈ Cslib.Complexity.NP :=
  mem_NP_of_polyManyOneRed MinimumCutLinearArrangement.minimumCutLinearArrangement_mem_NP
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementUnitDiskGraphs
