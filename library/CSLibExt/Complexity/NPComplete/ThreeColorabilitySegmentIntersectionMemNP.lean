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
import Mathlib.Analysis.Convex.Basic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# GRAPH 3-COLORABILITY of segment intersection graphs belongs to NP

This module proves `threeColorabilitySegmentIntersection_mem_NP`: a certificate is a colouring, and
the check decides meetings with `Cslib.Algorithms.Lean.Geometry.segmentsIntersect`.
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

-- A certificate: a `(label, colour)` pair for each segment, in the order of the instance.
private abbrev Cert : Type := List (ℕ × ℕ)

-- The decoded check. Distinct pairs with a label determining the colour have distinct labels, so
-- equal labels mean the same position.
private def Valid (i : ThreeColorabilitySegmentIntersectionInstance) (q : Cert) : Prop :=
  q.Nodup ∧ (∀ e ∈ q, ∀ f ∈ q, e.1 = f.1 → e.2 = f.2) ∧ (∀ e ∈ q, e.2 < 3) ∧
    (∀ σ ∈ i, endsB σ = true) ∧ i.length = q.length ∧
    ∀ p ∈ i.zip q, i.length = q.length ∧ ∀ p' ∈ i.zip q, p.2.1 = p'.2.1 ∨
      (sameB p.1 p'.1 = false ∧ (meetsB p.1 p'.1 = true → p.2.2 ≠ p'.2.2))

private theorem mem_zip_get {i : ThreeColorabilitySegmentIntersectionInstance} {q : Cert}
    (hlen : i.length = q.length) (a : Fin i.length) :
    (i[a.val], q[a.val]'(hlen ▸ a.isLt)) ∈ i.zip q := by
  rw [List.mem_iff_getElem]
  exact ⟨a.val, by rw [List.length_zip, ← hlen, min_self]; exact a.isLt, List.getElem_zip⟩

private theorem sound_of_valid {i : ThreeColorabilitySegmentIntersectionInstance} {q : Cert}
    (h : Valid i q) : WellFormed i ∧ ThreeColorabilitySegmentIntersectionFeasible i := by
  obtain ⟨hnd, hfun, hcol, hends, hlen, hpair⟩ := h
  have hsep (a b : Fin i.length) (hab : a ≠ b) : sameB i[a.val] i[b.val] = false ∧
      (meetsB i[a.val] i[b.val] = true →
        (q[a.val]'(hlen ▸ a.isLt)).2 ≠ (q[b.val]'(hlen ▸ b.isLt)).2) := by
    refine ((hpair _ (mem_zip_get hlen a)).2 _ (mem_zip_get hlen b)).resolve_left fun hl => hab ?_
    have hc := hfun _ (List.getElem_mem _) _ (List.getElem_mem _) hl
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (Prod.ext hl hc))
  refine ⟨⟨fun σ hσ => (endsB_iff σ).mp (hends σ hσ), ?_⟩, ?_⟩
  · rw [List.nodup_iff_injective_get]
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    rw [List.length_map] at ha hb
    simp only [List.get_eq_getElem, List.getElem_map] at hab
    by_contra hne
    have hne' : (⟨a, ha⟩ : Fin i.length) ≠ ⟨b, hb⟩ := fun h' =>
      hne (Fin.ext (show a = b from congrArg Fin.val h'))
    have h₁ := (hsep _ _ hne').1
    rw [← Bool.not_eq_true, sameB_iff] at h₁
    exact h₁ hab
  · refine ⟨SimpleGraph.Coloring.mk
      (fun a => ⟨(q[a.val]'(hlen ▸ a.isLt)).2, hcol _ (List.getElem_mem _)⟩) fun {a b} hadj => ?_⟩
    intro hc
    have hc' := congrArg Fin.val hc
    obtain ⟨hab, hr | hr⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hadj
    · exact (hsep a b hab).2 ((meetsB_iff _ _).mpr hr) hc'
    · exact (hsep b a (Ne.symm hab)).2 ((meetsB_iff _ _).mpr hr) hc'.symm

private theorem valid_of_feasible {i : ThreeColorabilitySegmentIntersectionInstance}
    (hw : WellFormed i) (hf : ThreeColorabilitySegmentIntersectionFeasible i) :
    ∃ q, Valid i q ∧ ∀ e ∈ q, e.1 < i.length ∧ e.2 < 3 := by
  obtain ⟨hends, hnd⟩ := hw
  obtain ⟨C⟩ := hf
  let q : Cert := List.ofFn fun a : Fin i.length => (a.val, (C a).val)
  have hlen : i.length = q.length := by simp [q]
  have hq (k : ℕ) (hk : k < q.length) : q[k] = (k, (C ⟨k, hlen ▸ hk⟩).val) := by
    simp [q]
  have hzip (p : Seg × (ℕ × ℕ)) (hp : p ∈ i.zip q) :
      ∃ a : Fin i.length, p = (i[a.val], (a.val, (C a).val)) := by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hki : k < i.length := by simpa [hlen] using hk
    refine ⟨⟨k, hki⟩, ?_⟩
    rw [List.getElem_zip, hq k (by simpa [hlen] using hk)]
  refine ⟨q, ⟨?_, ?_, ?_, fun σ hσ => (endsB_iff σ).mpr (hends σ hσ), hlen,
    fun p hp => ⟨hlen, fun p' hp' => ?_⟩⟩, ?_⟩
  · exact List.nodup_ofFn_ofInjective fun a b h => Fin.ext (congrArg Prod.fst h)
  · intro e he f hf' hef
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp he
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hf'
    obtain rfl : a = b := Fin.ext hef
    rfl
  · intro e he
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp he
    exact (C a).isLt
  · obtain ⟨a, rfl⟩ := hzip p hp
    obtain ⟨b, rfl⟩ := hzip p' hp'
    by_cases hab : a.val = b.val
    · exact Or.inl hab
    · right
      have hne : a ≠ b := fun h' => hab (congrArg Fin.val h')
      refine ⟨?_, fun hm hc => ?_⟩
      · rw [← Bool.not_eq_true, sameB_iff]
        intro hs
        have := (List.Nodup.getElem_inj_iff hnd (i := a.val) (j := b.val)
          (hi := by simp) (hj := by simp)).mp (by simpa using hs)
        exact hab this
      · have hadj : (Graph i).Adj a b :=
          (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inl ((meetsB_iff _ _).mp hm)⟩
        exact C.valid hadj (Fin.ext hc)
  · intro e he
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp he
    exact ⟨a.isLt, (C a).isLt⟩

/-! ### The check on raw bit strings -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open BanksWinner (natEqRaw nodupRaw nodupRaw_pair polyNodupRaw)

-- The point and the segment read from raw bits, field by field.
private def rawPt (p : List Bool) : IntPoint :=
  let x := firstFrame p
  let y := afterFrame p
  ((decodeNat (firstFrame x), decodeNat (afterFrame x)),
    (decodeNat (firstFrame y), decodeNat (afterFrame y)))

private def rawSeg (s : List Bool) : Seg := (rawPt (firstFrame s), rawPt (afterFrame s))

-- In the context `δ(σ) e` of a segment and its pair, the segment `t` with the pair `f`: the same
-- label, or a different point set, and different colours if the segments meet.
private def pairRaw (d t f : List Bool) : Bool :=
  natEqRaw (firstFrame (afterFrame d)) (firstFrame f) ||
    (!sameB (rawSeg (firstFrame d)) (rawSeg t) &&
      (!meetsB (rawSeg (firstFrame d)) (rawSeg t) ||
        !natEqRaw (afterFrame (afterFrame d)) (afterFrame f)))

-- The raw instance `x` (the segments) against the raw certificate `w` (the pairs).
private def checkRaw (x w : List Bool) : Bool :=
  nodupRaw false w &&
    allF (fun C e => allF (fun e f => !natEqRaw (firstFrame e) (firstFrame f) ||
      natEqRaw (afterFrame e) (afterFrame f)) e C) w w &&
    allF (fun _ e => decide (decodeNat (afterFrame e) < 3)) [] w &&
    allF (fun _ s => endsB (rawSeg s)) [] x &&
    all2 (fun c s e => all2 pairRaw (delimit s ++ e) (firstFrame c) (afterFrame c))
      (delimit x ++ w) x w

private theorem rawPt_of {p : List Bool} {P : IntPoint} (h : bitDecode p = some P) :
    rawPt p = P := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₁
  obtain ⟨h₅, h₆⟩ := decode_pair_fields h₂
  simp only [rawPt, Option.some.inj h₃, Option.some.inj h₄, Option.some.inj h₅,
    Option.some.inj h₆]

private theorem rawSeg_of {s : List Bool} {σ : Seg} (h : bitDecode s = some σ) :
    rawSeg s = σ := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  rw [rawSeg, rawPt_of h₁, rawPt_of h₂]

private theorem checkRaw_eq {x w : List Bool} {i : ThreeColorabilitySegmentIntersectionInstance}
    {q : Cert} (hx : bitDecode x = some i) (hw : bitDecode w = some q) :
    checkRaw x w = true ↔ Valid i q := by
  classical
  have dn {p : List Bool} {k : ℕ} (h : bitDecode p = some k) : decodeNat p = k :=
    Option.some.inj h
  have d1 {p : List Bool} {a : ℕ × ℕ} (h : bitDecode p = some a) :
      decodeNat (firstFrame p) = a.1 := dn (decode_pair_fields h).1
  have d2 {p : List Bool} {a : ℕ × ℕ} (h : bitDecode p = some a) :
      decodeNat (afterFrame p) = a.2 := dn (decode_pair_fields h).2
  have hfun : allF (fun C e => allF (fun e f => !natEqRaw (firstFrame e) (firstFrame f) ||
      natEqRaw (afterFrame e) (afterFrame f)) e C) w w =
      q.all fun e => q.all fun f => decide (e.1 = f.1 → e.2 = f.2) := by
    refine allF_decode hw fun b e hb => allF_decode hw fun b' f hb' => ?_
    rw [natEqRaw, natEqRaw, d1 hb, d2 hb, d1 hb', d2 hb', Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    exact ⟨fun h h' => (h.resolve_left (not_not.mpr h'.symm)).symm,
      fun h => (em (f.1 = e.1)).elim (fun h' => Or.inr (h h'.symm).symm) Or.inl⟩
  have hcol : allF (fun _ e => decide (decodeNat (afterFrame e) < 3)) [] w =
      q.all fun e => decide (e.2 < 3) :=
    allF_decode hw fun b e hb => by rw [d2 hb]
  have hends : allF (fun _ s => endsB (rawSeg s)) [] x = i.all fun σ => endsB σ :=
    allF_decode hx fun b σ hb => by rw [rawSeg_of hb]
  have hpairs : all2 (fun c s e => all2 pairRaw (delimit s ++ e) (firstFrame c) (afterFrame c))
      (delimit x ++ w) x w = (decide (i.length = q.length) && (i.zip q).all fun p =>
        decide (i.length = q.length) && (i.zip q).all fun p' => decide (p.2.1 = p'.2.1 ∨
          (sameB p.1 p'.1 = false ∧ (meetsB p.1 p'.1 = true → p.2.2 ≠ p'.2.2)))) := by
    refine all2_decode (Q := fun σ c => decide (i.length = q.length) && (i.zip q).all fun p' =>
      decide (c.1 = p'.2.1 ∨ (sameB σ p'.1 = false ∧ (meetsB σ p'.1 = true → c.2 ≠ p'.2.2))))
      hx hw fun s e σ c hs he => ?_
    simp only [firstFrame_delimit, afterFrame_delimit]
    refine all2_decode (Q := fun τ c' => decide (c.1 = c'.1 ∨
      (sameB σ τ = false ∧ (meetsB σ τ = true → c.2 ≠ c'.2)))) hx hw fun t f τ c' ht hf => ?_
    simp only [pairRaw, firstFrame_delimit, afterFrame_delimit, rawSeg_of hs, rawSeg_of ht,
      natEqRaw, d1 he, d2 he, d1 hf, d2 hf]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
    constructor
    · rintro (h | ⟨h, h'⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨h, fun hm hc => h'.elim (fun h'' => by simp [h''] at hm)
          fun h'' => h'' hc.symm⟩
    · rintro (h | ⟨h, h'⟩)
      · exact Or.inl h.symm
      · refine Or.inr ⟨h, ?_⟩
        cases hm : meetsB σ τ
        · exact Or.inl rfl
        · exact Or.inr fun hc => h' hm hc.symm
  simp only [checkRaw]
  rw [nodupRaw_pair hw, hfun, hcol, hends, hpairs]
  simp only [Valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

/-! ### The raw check takes polynomial time -/

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

-- `direction` on three raw points, as its two halves.
private theorem pDir {A B C : List Bool → List Bool} (hA : IsPolyTime A) (hB : IsPolyTime B)
    (hC : IsPolyTime C) :
    (IsPolyTime fun s => encodeNat (dirP (rawPt (A s)) (rawPt (B s)) (rawPt (C s)))) ∧
      IsPolyTime fun s => encodeNat (dirN (rawPt (A s)) (rawPt (B s)) (rawPt (C s))) := by
  have a₁ := (hA.comp polyFirstFrame).comp polyFirstFrame
  have a₂ := (hA.comp polyFirstFrame).comp polyAfterFrame
  have a₃ := (hA.comp polyAfterFrame).comp polyFirstFrame
  have a₄ := (hA.comp polyAfterFrame).comp polyAfterFrame
  have b₁ := (hB.comp polyFirstFrame).comp polyFirstFrame
  have b₂ := (hB.comp polyFirstFrame).comp polyAfterFrame
  have b₃ := (hB.comp polyAfterFrame).comp polyFirstFrame
  have b₄ := (hB.comp polyAfterFrame).comp polyAfterFrame
  have c₁ := (hC.comp polyFirstFrame).comp polyFirstFrame
  have c₂ := (hC.comp polyFirstFrame).comp polyAfterFrame
  have c₃ := (hC.comp polyAfterFrame).comp polyFirstFrame
  have c₄ := (hC.comp polyAfterFrame).comp polyAfterFrame
  have hp := polyEncodeAdd
    (polyEncodeAdd (polyEncodeMul (polyEncodeAdd c₁ a₂) (polyEncodeAdd b₃ a₄))
      (polyEncodeMul (polyEncodeAdd c₂ a₁) (polyEncodeAdd b₄ a₃)))
    (polyEncodeAdd (polyEncodeMul (polyEncodeAdd b₁ a₂) (polyEncodeAdd c₄ a₃))
      (polyEncodeMul (polyEncodeAdd b₂ a₁) (polyEncodeAdd c₃ a₄)))
  have hn := polyEncodeAdd
    (polyEncodeAdd (polyEncodeMul (polyEncodeAdd c₁ a₂) (polyEncodeAdd b₄ a₃))
      (polyEncodeMul (polyEncodeAdd c₂ a₁) (polyEncodeAdd b₃ a₄)))
    (polyEncodeAdd (polyEncodeMul (polyEncodeAdd b₁ a₂) (polyEncodeAdd c₃ a₄))
      (polyEncodeMul (polyEncodeAdd b₂ a₁) (polyEncodeAdd c₄ a₃)))
  simp only [decode_encodeNat, Function.comp_apply] at hp hn
  exact ⟨hp, hn⟩

-- `onSegment` on three raw points.
private theorem pBox {A B C : List Bool → List Bool} (hA : IsPolyTime A) (hB : IsPolyTime B)
    (hC : IsPolyTime C) : IsPolyTime fun s => boxB (rawPt (A s)) (rawPt (B s)) (rawPt (C s)) := by
  have a₁ := (hA.comp polyFirstFrame).comp polyFirstFrame
  have a₂ := (hA.comp polyFirstFrame).comp polyAfterFrame
  have a₃ := (hA.comp polyAfterFrame).comp polyFirstFrame
  have a₄ := (hA.comp polyAfterFrame).comp polyAfterFrame
  have b₁ := (hB.comp polyFirstFrame).comp polyFirstFrame
  have b₂ := (hB.comp polyFirstFrame).comp polyAfterFrame
  have b₃ := (hB.comp polyAfterFrame).comp polyFirstFrame
  have b₄ := (hB.comp polyAfterFrame).comp polyAfterFrame
  have c₁ := (hC.comp polyFirstFrame).comp polyFirstFrame
  have c₂ := (hC.comp polyFirstFrame).comp polyAfterFrame
  have c₃ := (hC.comp polyAfterFrame).comp polyFirstFrame
  have c₄ := (hC.comp polyAfterFrame).comp polyAfterFrame
  have h := combine Bool.and (combine Bool.and
      (combine Bool.or (polyNotB (polyNatLt (polyEncodeAdd c₁ a₂) (polyEncodeAdd a₁ c₂)))
        (polyNotB (polyNatLt (polyEncodeAdd c₁ b₂) (polyEncodeAdd b₁ c₂))))
      (combine Bool.or (polyNotB (polyNatLt (polyEncodeAdd a₁ c₂) (polyEncodeAdd c₁ a₂)))
        (polyNotB (polyNatLt (polyEncodeAdd b₁ c₂) (polyEncodeAdd c₁ b₂)))))
    (combine Bool.and
      (combine Bool.or (polyNotB (polyNatLt (polyEncodeAdd c₃ a₄) (polyEncodeAdd a₃ c₄)))
        (polyNotB (polyNatLt (polyEncodeAdd c₃ b₄) (polyEncodeAdd b₃ c₄))))
      (combine Bool.or (polyNotB (polyNatLt (polyEncodeAdd a₃ c₄) (polyEncodeAdd c₃ a₄)))
        (polyNotB (polyNatLt (polyEncodeAdd b₃ c₄) (polyEncodeAdd c₃ b₄)))))
  simp only [decode_encodeNat, Function.comp_apply] at h
  exact h

private theorem pMeets {S T : List Bool → List Bool} (hS : IsPolyTime S) (hT : IsPolyTime T) :
    IsPolyTime fun s => meetsB (rawSeg (S s)) (rawSeg (T s)) := by
  have s₁ := hS.comp polyFirstFrame
  have s₂ := hS.comp polyAfterFrame
  have t₁ := hT.comp polyFirstFrame
  have t₂ := hT.comp polyAfterFrame
  obtain ⟨d₁, e₁⟩ := pDir t₁ t₂ s₁
  obtain ⟨d₂, e₂⟩ := pDir t₁ t₂ s₂
  obtain ⟨d₃, e₃⟩ := pDir s₁ s₂ t₁
  obtain ⟨d₄, e₄⟩ := pDir s₁ s₂ t₂
  have h := combine Bool.or (combine Bool.or (combine Bool.or (combine Bool.or
    (combine Bool.and
      (combine Bool.or (combine Bool.and (polyNatLt e₁ d₁) (polyNatLt d₂ e₂))
        (combine Bool.and (polyNatLt d₁ e₁) (polyNatLt e₂ d₂)))
      (combine Bool.or (combine Bool.and (polyNatLt e₃ d₃) (polyNatLt d₄ e₄))
        (combine Bool.and (polyNatLt d₃ e₃) (polyNatLt e₄ d₄))))
    (combine Bool.and (polyNatEq d₁ e₁) (pBox t₁ t₂ s₁)))
    (combine Bool.and (polyNatEq d₂ e₂) (pBox t₁ t₂ s₂)))
    (combine Bool.and (polyNatEq d₃ e₃) (pBox s₁ s₂ t₁)))
    (combine Bool.and (polyNatEq d₄ e₄) (pBox s₁ s₂ t₂))
  simp only [decode_encodeNat, Function.comp_apply] at h
  exact h

private theorem pIn {A B C : List Bool → List Bool} (hA : IsPolyTime A) (hB : IsPolyTime B)
    (hC : IsPolyTime C) :
    IsPolyTime fun s => inB (rawPt (A s), rawPt (B s)) (rawPt (C s)) := by
  simpa only [decode_encodeNat, inB] using
    combine Bool.and (polyNatEq (pDir hA hB hC).1 (pDir hA hB hC).2) (pBox hA hB hC)

private theorem pSame {S T : List Bool → List Bool} (hS : IsPolyTime S) (hT : IsPolyTime T) :
    IsPolyTime fun s => sameB (rawSeg (S s)) (rawSeg (T s)) := by
  have s₁ := hS.comp polyFirstFrame
  have s₂ := hS.comp polyAfterFrame
  have t₁ := hT.comp polyFirstFrame
  have t₂ := hT.comp polyAfterFrame
  exact combine Bool.and (combine Bool.and (pIn s₁ s₂ t₁) (pIn s₁ s₂ t₂))
    (combine Bool.and (pIn t₁ t₂ s₁) (pIn t₁ t₂ s₂))

private theorem polyCheckRaw : IsPolyTime fun s => checkRaw (firstFrame s) (afterFrame s) := by
  have pF {a : List Bool → List Bool} (ha : IsPolyTime a) : IsPolyTime fun s => firstFrame (a s) :=
    ha.comp polyFirstFrame
  have pA {a : List Bool → List Bool} (ha : IsPolyTime a) : IsPolyTime fun s => afterFrame (a s) :=
    ha.comp polyAfterFrame
  have f1 : IsPolyTime fun s => firstFrame s := polyFirstFrame
  have a1 : IsPolyTime fun s => afterFrame s := polyAfterFrame
  have pNE {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun s => natEqRaw (a s) (b s) :=
    polyNatEq hb ha
  have pEnds : IsPolyTime fun s => endsB (rawSeg (afterFrame s)) := by
    have h := polyNotB (combine Bool.and
      (polyNatEq (polyEncodeAdd (pF (pF (pF a1))) (pA (pF (pA a1))))
        (polyEncodeAdd (pF (pF (pA a1))) (pA (pF (pF a1)))))
      (polyNatEq (polyEncodeAdd (pF (pA (pF a1))) (pA (pA (pA a1))))
        (polyEncodeAdd (pF (pA (pA a1))) (pA (pA (pF a1))))))
    simp only [decode_encodeNat] at h
    exact h
  have pCol : IsPolyTime fun s => decide (decodeNat (afterFrame (afterFrame s)) < 3) := by
    simpa only [decode_encodeNat] using polyNatLt (pA a1) (polyConst (encodeNat 3))
  have pPair : IsPolyTime fun s =>
      pairRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.or (pNE (pF (pA f1)) (pF (pA a1)))
      (combine Bool.and (polyNotB (pSame (pF f1) (pF a1)))
        (combine Bool.or (polyNotB (pMeets (pF f1) (pF a1)))
          (polyNotB (pNE (pA (pA f1)) (pA (pA a1))))))
  simp only [checkRaw]
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNodupRaw false a1)
    (polyAllF (P := fun C e => allF (fun e f => !natEqRaw (firstFrame e) (firstFrame f) ||
      natEqRaw (afterFrame e) (afterFrame f)) e C)
      (polyAllF (P := fun e f => !natEqRaw (firstFrame e) (firstFrame f) ||
        natEqRaw (afterFrame e) (afterFrame f))
        (combine Bool.or (polyNotB (pNE (pF f1) (pF a1))) (pNE (pA f1) (pA a1))) a1 f1) a1 a1))
    (polyAllF (P := fun _ e => decide (decodeNat (afterFrame e) < 3)) pCol (polyConst []) a1))
    (polyAllF (P := fun _ s => endsB (rawSeg s)) pEnds (polyConst []) f1))
    (polyAll2 (P := fun c s e => all2 pairRaw (delimit s ++ e) (firstFrame c) (afterFrame c))
      (polyAll2 (P := pairRaw) pPair (polyPack (pF a1) (pA a1)) (pF f1) (pA f1))
      (polyPack f1 a1) f1 a1)

/-! ### Membership -/

-- A certificate with labels below `n` and colours below `3` has an encoding quadratic in the
-- length of the encoded instance, which has at least `n` entries.
private theorem length_cert_le {x : List Bool} {i : ThreeColorabilitySegmentIntersectionInstance}
    {q : Cert} (hx : bitDecode x = some i) (hlen : i.length = q.length)
    (hq : ∀ e ∈ q, e.1 < i.length ∧ e.2 < 3) :
    (bitEncode q).length ≤ 20 * (x.length + 1) ^ 2 := by
  have hn : i.length ≤ x.length := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hx
  have hsz (a : ℕ) : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self
  have hpt (e : ℕ × ℕ) (he : e ∈ q) : (bitEncode e).length ≤ 2 * x.length + 3 := by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have h₁ := hsz e.1
    have h₂ := hsz e.2
    have h₃ := hq e he
    omega
  have h := MinimumEquivalentDigraph.length_encode_list_le q _ hpt
  rw [← hlen] at h
  have h₂ : i.length * (2 * (2 * x.length + 3) + 1) ≤ (x.length + 1) * (7 * (x.length + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **GRAPH 3-COLORABILITY of segment intersection graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem threeColorabilitySegmentIntersection_mem_NP :
    threeColorabilitySegmentIntersectionDec ∈ Cslib.Complexity.NP := by
  -- The check: the instance and the certificate decode, and the raw check passes.
  let check : List Bool × List Bool → Bool := fun q =>
    (bitDecode (α := ThreeColorabilitySegmentIntersectionInstance) q.1).isSome &&
      (bitDecode (α := Cert) q.2).isSome && checkRaw q.1 q.2
  have hcheck : IsPolyTime check := by
    have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
      Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
    have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
    have hpt := polyDecodable_prod hp hp
    have hI : PolyDecodable ThreeColorabilitySegmentIntersectionInstance :=
      polyDecodable_list (polyDecodable_prod hpt hpt)
    have hQ : PolyDecodable Cert := polyDecodable_list hp
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have hc : IsPolyTime fun s =>
        checkRaw (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits (firstFrame s))
          (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits (afterFrame s)) := by
      simpa [Function.comp_def] using (polyPack hx hw).comp polyCheckRaw
    refine polyFromRaw (combine Bool.and (combine Bool.and (hI _ hx) (hQ _ hw)) hc) fun q => ?_
    obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, check]
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, check, hcheck, fun x => ?_⟩
  cases hx : bitDecode (α := ThreeColorabilitySegmentIntersectionInstance) x with
  | none => simp [threeColorabilitySegmentIntersectionDec, hx, check]
  | some i =>
    simp only [threeColorabilitySegmentIntersectionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨q, hv, hs⟩ := valid_of_feasible hw hf
      refine ⟨bitEncode q, by simpa using length_cert_le hx hv.2.2.2.2.1 hs, ?_⟩
      simp only [check, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (checkRaw_eq hx (bitDecode_bitEncode q)).mpr hv
    · rintro ⟨w, -, hv⟩
      cases hq : bitDecode (α := Cert) w with
      | none => simp [check, hq] at hv
      | some q =>
        simp only [check, hx, hq, Option.isSome_some, Bool.true_and] at hv
        exact sound_of_valid ((checkRaw_eq hx hq).mp hv)

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilitySegmentIntersection
