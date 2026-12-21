/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumAreaPolygonalizationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition

/-!
# MINIMUM AREA POLYGONALIZATION belongs to NP

A certificate is a list of point indices in cyclic order. The verifier accepts exactly when the
instance is well-formed, the order lists every index once, its polygon is simple, and its area
is at most the given rational bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumAreaPolygonalization

open Cslib.Algorithms.Lean.Geometry
open Cslib.Complexity.PolynomialEncoding
open MathlibExt.Geometry.SegmentVisibilityShared (edge IsSimplePolygon)
open MetaMathlibExt BitstringEncoding BinaryNatEncoding ComplexityTheory
open QuadraticProgramming (RatCode ratVal)

private abbrev Signed := ℕ × ℕ
private abbrev PointCode := Signed × Signed

private def value {K : Type*} [Ring K] (p : Signed) : K := (p.1 : K) - p.2

private def neg (p : Signed) : Signed := (p.2, p.1)
private def add (p q : Signed) : Signed := (p.1 + q.1, p.2 + q.2)
private def mul (p q : Signed) : Signed := (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1)
private def sub (p q : Signed) : Signed := add p (neg q)
private def lt (p q : Signed) : Bool := decide (p.1 + q.2 < q.1 + p.2)
private def le (p q : Signed) : Bool := !lt q p
private def eq (p q : Signed) : Bool := !(lt p q || lt q p)

@[simp] private theorem value_neg {K : Type*} [Ring K] (p : Signed) :
    value (neg p) = -(value p : K) := by simp [neg, value, neg_sub]

@[simp] private theorem value_add {K : Type*} [Ring K] (p q : Signed) :
    value (add p q) = (value p : K) + value q := by
  simp only [value, add, Nat.cast_add]
  abel

@[simp] private theorem value_mul {K : Type*} [CommRing K] (p q : Signed) :
    value (mul p q) = (value p : K) * value q := by
  simp only [value, mul, Nat.cast_add, Nat.cast_mul]
  ring

@[simp] private theorem value_sub {K : Type*} [Ring K] (p q : Signed) :
    value (sub p q) = (value p : K) - value q := by simp [sub, sub_eq_add_neg]

private theorem lt_spec {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q : Signed) : lt p q = true ↔ (value p : K) < value q := by
  rw [lt, decide_eq_true_eq, value, value, sub_lt_sub_iff]
  exact_mod_cast (Iff.rfl : p.1 + q.2 < q.1 + p.2 ↔ p.1 + q.2 < q.1 + p.2)

private theorem le_spec {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q : Signed) : le p q = true ↔ (value p : K) ≤ value q := by
  simp only [le, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, lt_spec (K := K), not_lt]

private theorem eq_spec {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q : Signed) : eq p q = true ↔ (value p : K) = value q := by
  simp only [eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.or_eq_true, lt_spec (K := K),
    not_or, not_lt]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

private def plane (p : PointCode) : ℝ × ℝ := (value p.1, value p.2)
private def pointEq (p q : PointCode) : Bool := eq p.1 q.1 && eq p.2 q.2

private theorem pointEq_spec (p q : PointCode) : pointEq p q = true ↔ plane p = plane q := by
  simp [pointEq, plane, eq_spec (K := ℝ), Prod.ext_iff]

private def det (p q : PointCode) : Signed := sub (mul p.1 q.2) (mul q.1 p.2)
private def vector (p q : PointCode) : PointCode := (sub p.1 q.1, sub p.2 q.2)
private def orient (p q r : PointCode) : Signed := det (vector r p) (vector q p)

private theorem value_orient (p q r : PointCode) :
    (value (orient p q r) : ℝ) = direction (plane p) (plane q) (plane r) := by
  simp [orient, det, vector, direction, cross_apply, plane]

private def between (a b c : Signed) : Bool := (le a c && le c b) || (le b c && le c a)

private theorem between_spec (a b c : Signed) : between a b c = true ↔
    min (value a : ℝ) (value b) ≤ value c ∧ value c ≤ max (value a : ℝ) (value b) := by
  simp only [between, Bool.or_eq_true, Bool.and_eq_true, le_spec (K := ℝ)]
  rcases le_total (value a : ℝ) (value b) with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact ⟨fun h' => h'.elim id (fun ⟨hb, ha⟩ => ⟨h.trans hb, ha.trans h⟩), Or.inl⟩
  · rw [min_eq_right h, max_eq_left h]
    exact ⟨fun h' => h'.elim (fun ⟨ha, hb⟩ => ⟨h.trans ha, hb.trans h⟩) id, Or.inr⟩

private def hits (p q r : PointCode) : Bool :=
  eq (orient p q r) (0, 0) && (between p.1 q.1 r.1 && between p.2 q.2 r.2)

private theorem hits_spec (p q r : PointCode) : hits p q r = true ↔
    direction (plane p) (plane q) (plane r) = 0 ∧ onSegment (plane p) (plane q) (plane r) := by
  simp only [hits, Bool.and_eq_true, eq_spec (K := ℝ), value_orient, between_spec, onSegment,
    decide_eq_true_eq]
  simp only [value, Nat.cast_zero, sub_zero, plane, and_assoc]

private theorem hits_mem (p q r : PointCode) :
    hits p q r = true ↔ plane r ∈ segment ℝ (plane p) (plane q) := by
  rw [hits_spec]
  exact ⟨fun h => mem_segment_of_direction_eq_zero h.1 h.2,
    fun h => ⟨direction_eq_zero_of_mem h, onSegment_of_mem h⟩⟩

private def opposite (d e : Signed) : Bool :=
  (lt (0, 0) d && lt e (0, 0)) || (lt d (0, 0) && lt (0, 0) e)

private theorem opposite_spec (d e : Signed) : opposite d e = true ↔
    Straddles (value d : ℝ) (value e) := by
  simp [opposite, Straddles, lt_spec (K := ℝ), value]

private def intersects (a b c d : PointCode) : Bool :=
  (opposite (orient c d a) (orient c d b) && opposite (orient a b c) (orient a b d)) ||
    hits c d a || hits c d b || hits a b c || hits a b d

private theorem intersects_spec (a b c d : PointCode) : intersects a b c d = true ↔
    (segment ℝ (plane a) (plane b) ∩ segment ℝ (plane c) (plane d)).Nonempty := by
  rw [← segmentsIntersect_ret_eq_true_iff, segmentsIntersect_ret]
  simp only [intersects, Bool.or_eq_true, Bool.and_eq_true, opposite_spec, value_orient, hits_spec,
    decide_eq_true_eq]

-- If two segments from the same endpoint overlap further, one contains the other's far endpoint.
private theorem endpoint_mem_of_overlap {a b c z : ℝ × ℝ}
    (ha : z ∈ segment ℝ b a) (hc : z ∈ segment ℝ b c) (hz : z ≠ b) :
    c ∈ segment ℝ b a ∨ a ∈ segment ℝ b c := by
  rw [segment_eq_image'] at ha hc
  obtain ⟨t, ht, hat⟩ := ha
  obtain ⟨u, hu, hcu⟩ := hc
  have ht0 : t ≠ 0 := fun he => hz (by simpa [he] using hat.symm)
  have hu0 : u ≠ 0 := fun he => hz (by simpa [he] using hcu.symm)
  have h : t • (a - b) = u • (c - b) := add_left_cancel (hat.trans hcu.symm)
  have step {v w : ℝ × ℝ} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (hrs : r ≤ s)
      (hvw : r • (v - b) = s • (w - b)) : w ∈ segment ℝ b v := by
    rw [segment_eq_image']
    refine ⟨r / s, ⟨div_nonneg hr hs.le, (div_le_one hs).2 hrs⟩, ?_⟩
    change b + (r / s) • (v - b) = w
    rw [div_eq_inv_mul, ← smul_smul, hvw, smul_smul, inv_mul_cancel₀ hs.ne', one_smul,
      add_comm b, sub_add_cancel]
  rcases le_total t u with htu | hut
  · exact Or.inl (step ht.1 (lt_of_le_of_ne hu.1 hu0.symm) htu h)
  · exact Or.inr (step hu.1 (lt_of_le_of_ne ht.1 ht0.symm) hut h.symm)

private def adjacentOK (a b c : PointCode) : Bool := !(hits b c a || hits a b c)

private theorem adjacentOK_spec {a b c : PointCode} (hab : plane a ≠ plane b)
    (hbc : plane b ≠ plane c) : adjacentOK a b c = true ↔
      segment ℝ (plane a) (plane b) ∩ segment ℝ (plane b) (plane c) = {plane b} := by
  simp only [adjacentOK, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.or_eq_true, hits_mem]
  constructor
  · intro h
    apply Set.Subset.antisymm
    · intro z hz
      rw [Set.mem_singleton_iff]
      by_contra hne
      have ha : z ∈ segment ℝ (plane b) (plane a) := by
        rw [segment_symm]; exact hz.1
      rcases endpoint_mem_of_overlap ha hz.2 hne with h₁ | h₂
      · exact h (Or.inr (by rwa [segment_symm]))
      · exact h (Or.inl h₂)
    · exact Set.singleton_subset_iff.mpr ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩
  · intro h hs
    rcases hs with ha | hc
    · apply hab
      have hm : plane a ∈ segment ℝ (plane a) (plane b) ∩ segment ℝ (plane b) (plane c) :=
        ⟨left_mem_segment _ _ _, ha⟩
      rw [h] at hm
      exact Set.mem_singleton_iff.mp hm
    · apply hbc.symm
      have hm : plane c ∈ segment ℝ (plane a) (plane b) ∩ segment ℝ (plane b) (plane c) :=
        ⟨hc, right_mem_segment _ _ _⟩
      rw [h] at hm
      exact Set.mem_singleton_iff.mp hm

private def next (n j : ℕ) : ℕ := if j + 1 < n then j + 1 else 0

private theorem next_eq_rotate {n : ℕ} (j : Fin n) : next n j = (finRotate n j).val := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    rw [coe_finRotate, next]
    have he : j = Fin.last n ↔ j.val = n := ⟨congrArg Fin.val, fun h => Fin.ext h⟩
    have hj := j.isLt
    by_cases h : j = Fin.last n
    · rw [ite_eq_left h, ite_eq_right (by have := he.mp h; omega)]
    · rw [ite_eq_right h, ite_eq_left (by have := mt he.mpr h; omega)]

private def allIdx (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).all f

private theorem allIdx_spec {n : ℕ} {f : ℕ → Bool} :
    allIdx n f = true ↔ ∀ j : Fin n, f j = true := by
  simp only [allIdx, List.all_eq_true, List.mem_range]
  exact ⟨fun h j => h j j.isLt, fun h j hj => h ⟨j, hj⟩⟩

private def simpleOK (n : ℕ) (v : ℕ → PointCode) : Bool :=
  decide (3 ≤ n) &&
    (allIdx n fun j =>
      let k := next n j
      !pointEq (v j) (v k) && adjacentOK (v j) (v k) (v (next n k))) &&
    (allIdx n fun j => allIdx n fun k =>
      decide (j = k ∨ k = next n j ∨ j = next n k) ||
        !intersects (v j) (v (next n j)) (v k) (v (next n k)))

private theorem simpleOK_spec (n : ℕ) (v : ℕ → PointCode) :
    simpleOK n v = true ↔ IsSimplePolygon (fun j : Fin n => plane (v j)) := by
  let u : Fin n → ℝ × ℝ := fun j => plane (v j)
  change _ ↔ IsSimplePolygon u
  simp only [simpleOK, Bool.and_eq_true, decide_eq_true_eq, allIdx_spec, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, pointEq_spec, Bool.or_eq_true, intersects_spec, next_eq_rotate,
    Fin.val_inj]
  have hpair (j k : Fin n) :
      ¬ (segment ℝ (u j) (u (finRotate n j)) ∩
        segment ℝ (u k) (u (finRotate n k))).Nonempty ↔ Disjoint (edge u j) (edge u k) := by
    rw [Set.not_nonempty_iff_eq_empty, Set.disjoint_iff_inter_eq_empty, edge, edge]
  have hadj (j : Fin n) (h : ∀ k, u k ≠ u (finRotate n k)) :
      adjacentOK (v j) (v (finRotate n j)) (v (finRotate n (finRotate n j))) = true ↔
        edge u j ∩ edge u (finRotate n j) = {u (finRotate n j)} :=
    adjacentOK_spec (h j) (h (finRotate n j))
  constructor
  · rintro ⟨⟨hn, hs⟩, hp⟩
    have hne : ∀ j, u j ≠ u (finRotate n j) := fun j => (hs j).1
    refine ⟨hn, hne, fun j k hjk => ⟨?_, ?_, ?_⟩⟩
    · rintro rfl
      exact (hadj j hne).1 (hs j).2
    · rintro rfl
      rw [Set.inter_comm]
      exact (hadj k hne).1 (hs k).2
    · intro h₁ h₂
      exact (hpair j k).1 ((hp j k).resolve_left (by tauto))
  · rintro ⟨hn, hne, hp⟩
    refine ⟨⟨hn, fun j => ⟨hne j, (hadj j hne).2 ?_⟩⟩, ?_⟩
    · have hj : j ≠ finRotate n j := fun h => hne j (congrArg u h)
      exact (hp j _ hj).1 rfl
    · intro j k
      by_cases h : j = k ∨ k = finRotate n j ∨ j = finRotate n k
      · exact Or.inl h
      · rw [not_or, not_or] at h
        exact Or.inr ((hpair j k).2 ((hp j k h.1).2.2 h.2.1 h.2.2))

private def distinct {α : Type} (cmp : α → α → Bool) (n : ℕ) (get : ℕ → α) : Bool :=
  allIdx n fun j => allIdx n fun k => decide (j = k) || !cmp (get j) (get k)

private theorem distinct_spec {α β : Type} {cmp : α → α → Bool} {f : α → β}
    (h : ∀ a b, cmp a b = true ↔ f a = f b) (n : ℕ) (get : ℕ → α) :
    distinct cmp n get = true ↔ Function.Injective (fun j : Fin n => f (get j)) := by
  simp only [distinct, allIdx_spec, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, h, Fin.val_inj, Function.Injective]
  exact ⟨fun hd j k hjk => (hd j k).resolve_right (fun hn => hn hjk), fun hd j k =>
    or_iff_not_imp_right.mpr fun hn => hd (not_not.mp hn)⟩

private def entries (i : MinimumAreaPolygonalizationInstance) (j : ℕ) : PointCode :=
  i.1.getD j ((0, 0), (0, 0))

private theorem plane_entries (i : MinimumAreaPolygonalizationInstance) (j : Fin i.1.length) :
    plane (entries i j) = point i j := by
  simp [plane, entries, point, coord, value, Int.cast_sub]

private theorem point_injective_iff (i : MinimumAreaPolygonalizationInstance) :
    Function.Injective (point i) ↔ Function.Injective (coord i) := by
  have h (j k : Fin i.1.length) : point i j = point i k ↔ coord i j = coord i k := by
    simp [point, Prod.ext_iff]
  exact ⟨fun hi _ _ hjk => hi ((h _ _).2 hjk), fun hi _ _ hjk => hi ((h _ _).1 hjk)⟩

private def formedOK (i : MinimumAreaPolygonalizationInstance) : Bool :=
  distinct pointEq i.1.length (entries i) && decide (0 < i.2.2)

private theorem formedOK_spec (i : MinimumAreaPolygonalizationInstance) :
    formedOK i = true ↔ WellFormed i := by
  simp only [formedOK, Bool.and_eq_true, decide_eq_true_eq, distinct_spec pointEq_spec,
    plane_entries, point_injective_iff, WellFormed]

private def order {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun j => (σ j).val

@[simp] private theorem get_order {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (order σ).getD j 0 = (σ j).val := by simp [order]

private def orderOK (n : ℕ) (w : List ℕ) : Bool :=
  decide (w.length = n) && w.all (fun a => decide (a < n)) &&
    distinct (fun a b => decide (a = b)) n (w.getD · 0)

private theorem orderOK_spec {n : ℕ} {w : List ℕ} :
    orderOK n w = true ↔ ∃ σ : Equiv.Perm (Fin n), w = order σ := by
  have hd (a b : ℕ) : decide (a = b) = true ↔ id a = id b := by simp
  simp only [orderOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, distinct_spec hd, id]
  constructor
  · rintro ⟨⟨rfl, hb⟩, hu⟩
    let f (j : Fin w.length) : Fin w.length := ⟨w.getD j 0, by
      rw [List.getD_eq_getElem _ _ j.isLt]
      exact hb _ (List.getElem_mem j.isLt)⟩
    have hf : Function.Injective f := fun _ _ h => hu (congrArg Fin.val h)
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
    have he : (fun j : Fin w.length => (f j).val) = w.get := by
      funext j
      exact List.getD_eq_getElem _ _ j.isLt
    simpa only [order, Equiv.ofBijective_apply, he] using (List.ofFn_get w).symm
  · rintro ⟨σ, rfl⟩
    refine ⟨⟨List.length_ofFn, ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact (σ j).isLt
    · intro j k hjk
      exact σ.injective (Fin.ext (by simpa only [get_order] using hjk))

private def twiceArea (n : ℕ) (v : ℕ → PointCode) : Signed :=
  let ds := (List.range n).map fun j => det (v j) (v (next n j))
  ((ds.map Prod.fst).sum, (ds.map Prod.snd).sum)

private theorem value_twiceArea {K : Type*} [CommRing K] (n : ℕ) (v : ℕ → PointCode) :
    (value (twiceArea n v) : K) = ∑ j : Fin n, value (det (v j) (v (finRotate n j))) := by
  have h (l : List Signed) : (value ((l.map Prod.fst).sum, (l.map Prod.snd).sum) : K) =
      (l.map (value (K := K))).sum := by
    induction l with
    | nil => simp [value]
    | cons a l ih =>
      rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons]
      exact (value_add a _).trans (congrArg _ ih)
  rw [twiceArea, h, List.map_map]
  have he : (List.range n).map (fun j => (value (det (v j) (v (next n j))) : K)) =
      List.ofFn (fun j : Fin n => (value (det (v j) (v (finRotate n j))) : K)) := by
    apply List.ext_getElem (by simp)
    intro j hj hk
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [next_eq_rotate (⟨j, by simpa using hk⟩ : Fin n)]
  change ((List.range n).map (fun j => (value (det (v j) (v (next n j))) : K))).sum = _
  rw [he, List.sum_ofFn]

private def areaOK (n : ℕ) (v : ℕ → PointCode) (A : RatCode) : Bool :=
  let t := mul (twiceArea n v) (A.2, 0)
  let b := mul (2, 0) A.1
  le t b && le (neg t) b

private theorem areaOK_spec (i : MinimumAreaPolygonalizationInstance) (w : List ℕ)
    (σ : Equiv.Perm (Fin i.1.length)) (hw : w = order σ) (hA : 0 < i.2.2) :
    areaOK i.1.length (fun j => entries i (w.getD j 0)) i.2 = true ↔
      (|twiceSignedArea i σ| : ℚ) / 2 ≤ ratVal i.2 := by
  have hsum : (value (twiceArea i.1.length (fun j => entries i (w.getD j 0))) : ℚ) =
      (twiceSignedArea i σ : ℚ) := by
    rw [value_twiceArea, twiceSignedArea, Int.cast_sum]
    simp only [hw, get_order, det, value_mul, value_sub]
    apply Finset.sum_congr rfl
    intro j _
    simp [entries, coord, value, Int.cast_sub, Int.cast_mul]
  have hAq : (0 : ℚ) < i.2.2 := by exact_mod_cast hA
  simp only [areaOK, Bool.and_eq_true, le_spec (K := ℚ), value_neg, value_mul, hsum]
  rw [ratVal, div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) hAq]
  have h : |(twiceSignedArea i σ : ℚ) * i.2.2| = |(twiceSignedArea i σ : ℚ)| * i.2.2 := by
    rw [abs_mul, abs_of_pos hAq]
  rw [← h, abs_le]
  norm_num only [value, Nat.cast_zero, sub_zero, Nat.cast_ofNat]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private def check (q : MinimumAreaPolygonalizationInstance × List ℕ) : Bool :=
  let i := q.1
  let w := q.2
  let v := fun j => entries i (w.getD j 0)
  formedOK i && orderOK i.1.length w && simpleOK i.1.length v && areaOK i.1.length v i.2

private theorem check_spec (i : MinimumAreaPolygonalizationInstance) (w : List ℕ) :
    check (i, w) = true ↔ WellFormed i ∧ ∃ σ : Equiv.Perm (Fin i.1.length),
      w = order σ ∧ IsSimplePolygon (point i ∘ σ) ∧
        (|twiceSignedArea i σ| : ℚ) / 2 ≤ ratVal i.2 := by
  simp only [check, Bool.and_eq_true, formedOK_spec, orderOK_spec, simpleOK_spec]
  have hv (σ : Equiv.Perm (Fin i.1.length)) (hw : w = order σ) :
      (fun j : Fin i.1.length => plane (entries i (w.getD j 0))) = point i ∘ σ := by
    funext j
    simpa only [hw, get_order, Function.comp_apply] using plane_entries i (σ j)
  constructor
  · rintro ⟨⟨⟨hf, σ, hw⟩, hs⟩, ha⟩
    exact ⟨hf, σ, hw, hv σ hw ▸ hs, (areaOK_spec i w σ hw hf.2).1 ha⟩
  · rintro ⟨hf, σ, hw, hs, ha⟩
    exact ⟨⟨⟨hf, σ, hw⟩, (hv σ hw).symm ▸ hs⟩, (areaOK_spec i w σ hw hf.2).2 ha⟩

abbrev Bits := List Bool

def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := MinimumAreaPolygonalizationInstance × List ℕ) (delimit q.1 ++ q.2)).elim
    false check

/-! ### Polynomial time on the canonical bit encodings -/

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (unframeBits unframeBits_encode polyBlocks)
open Cslib.Complexity.PolynomialEncoding.PolyRaw (encode_pair encode_cons)

section PolyTime

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem pfst {f : α → β × γ} (hf : PolyRaw f) :
    PolyRaw (fun a => (f a).1) := hf.comp PolyRaw.fst

private theorem psnd {f : α → β × γ} (hf : PolyRaw f) :
    PolyRaw (fun a => (f a).2) := hf.comp PolyRaw.snd

private theorem pLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) := (hf.pair hg).comp PolyRaw.natLt

private theorem pEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) := (hf.pair hg).comp PolyRaw.natEq

private theorem pNot {f : α → Bool} (hf : PolyRaw f) : PolyRaw (fun a => !(f a)) :=
  PolyRaw.boolOp (fun b _ => !b) hf (PolyRaw.const false)

private theorem pLength {f : α → List β} (hf : PolyRaw f) :
    PolyRaw (fun a => (f a).length) := hf.comp PolyRaw.length

private theorem pGetD {l : α → List β} {j : α → ℕ} (hl : PolyRaw l) (hj : PolyRaw j) (d : β) :
    PolyRaw (fun a => (l a).getD (j a) d) := by
  have h : PolyRaw (fun xs : List β => xs.headD d) := by
    refine ⟨fun w => if w.isEmpty then bitEncode d else firstFrame w,
      polyIte polyIsEmpty (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst _)
        polyFirstFrame, ?_⟩
    intro xs
    cases xs with
    | nil => rfl
    | cons x xs =>
      have he : (delimit (bitEncode x) ++ bitEncode xs).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff]
        intro hz
        have := congrArg List.length hz
        simp [length_delimit] at this
      simp [encode_cons, he]
  refine (((hl.pair hj).comp PolyRaw.dropTakeOne).comp h).congr fun a => ?_
  simp [List.getD, List.head?_take]

private theorem pAll {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw (fun p : α × β => f p.1 p.2)) : PolyRaw (fun a => (l a).all (f a)) := by
  have h : PolyRaw (fun xs : List Bool => xs.all id) := by
    let P : Bits → Bits → Bool := fun _ s => s.headD false
    refine ⟨fun w => [allF P [] w], polyBit (polyAllF (polyHead polyAfterFrame)
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) polyId), ?_⟩
    intro xs
    change [allF P [] (bitEncode xs)] = [xs.all id]
    rw [allF_decode (Q := id) (bitDecode_bitEncode xs)]
    intro s b hb
    rw [bool_eq_of_decode hb]
    rfl
  refine (PolyRaw.listMap hl hf |>.comp h).congr (fun a => ?_)
  simp [List.all_map]

private theorem pAllIdx {l : α → List β} {f : α → ℕ → Bool} (hl : PolyRaw l)
    (hf : PolyRaw (fun p : α × ℕ => f p.1 p.2)) :
    PolyRaw (fun a => allIdx (l a).length (f a)) := pAll (hl.comp PolyRaw.rangeLength) hf

private theorem pNext {n j : α → ℕ} (hn : PolyRaw n) (hj : PolyRaw j) :
    PolyRaw (fun a => next (n a) (j a)) := by
  have hs := hj.comp PolyRaw.succ
  exact (PolyRaw.ite (pLt hs hn) hs (PolyRaw.const 0)).congr fun a => by simp [next]

private theorem pDistinct {l : α → List β} {get : α → ℕ → γ} {cmp : γ → γ → Bool}
    (hl : PolyRaw l) (hg : PolyRaw (fun p : α × ℕ => get p.1 p.2))
    (hc : PolyRaw (fun p : γ × γ => cmp p.1 p.2)) :
    PolyRaw (fun a => distinct cmp (l a).length (get a)) := by
  refine pAllIdx hl (pAllIdx (PolyRaw.fst.comp hl) ?_)
  exact PolyRaw.boolOp Bool.or (pEq (psnd PolyRaw.fst) PolyRaw.snd) (pNot
    (((PolyRaw.fst.comp hg).pair ((pfst PolyRaw.fst |>.pair PolyRaw.snd).comp hg)).comp hc))

private theorem pAdd {f g : α → Signed} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => add (f a) (g a)) :=
  (pfst hf |>.natAdd (pfst hg)).pair (psnd hf |>.natAdd (psnd hg))

private theorem pNeg {f : α → Signed} (hf : PolyRaw f) : PolyRaw (fun a => neg (f a)) :=
  (psnd hf).pair (pfst hf)

private theorem pSub {f g : α → Signed} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => sub (f a) (g a)) := pAdd hf (pNeg hg)

private theorem pMul {f g : α → Signed} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => mul (f a) (g a)) :=
  ((pfst hf |>.natMul (pfst hg)).natAdd (psnd hf |>.natMul (psnd hg))).pair
    ((pfst hf |>.natMul (psnd hg)).natAdd (psnd hf |>.natMul (pfst hg)))

private theorem pLtSigned {f g : α → Signed} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => lt (f a) (g a)) :=
  pLt (pfst hf |>.natAdd (psnd hg)) (pfst hg |>.natAdd (psnd hf))

private theorem pLe {f g : α → Signed} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => le (f a) (g a)) := pNot (pLtSigned hg hf)

private theorem pEqSigned {f g : α → Signed} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => eq (f a) (g a)) :=
  pNot (PolyRaw.boolOp Bool.or (pLtSigned hf hg) (pLtSigned hg hf))

private theorem pPointEq {f g : α → PointCode} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => pointEq (f a) (g a)) :=
  PolyRaw.boolOp Bool.and (pEqSigned (pfst hf) (pfst hg)) (pEqSigned (psnd hf) (psnd hg))

private theorem pDet {f g : α → PointCode} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => det (f a) (g a)) :=
  pSub (pMul (pfst hf) (psnd hg)) (pMul (pfst hg) (psnd hf))

private theorem pOrient {f g h : α → PointCode} (hf : PolyRaw f) (hg : PolyRaw g) (hh : PolyRaw h) :
    PolyRaw (fun a => orient (f a) (g a) (h a)) :=
  pDet ((pSub (pfst hh) (pfst hf)).pair (pSub (psnd hh) (psnd hf)))
    ((pSub (pfst hg) (pfst hf)).pair (pSub (psnd hg) (psnd hf)))

private theorem pBetween {f g h : α → Signed} (hf : PolyRaw f) (hg : PolyRaw g) (hh : PolyRaw h) :
    PolyRaw (fun a => between (f a) (g a) (h a)) :=
  PolyRaw.boolOp Bool.or (PolyRaw.boolOp Bool.and (pLe hf hh) (pLe hh hg))
    (PolyRaw.boolOp Bool.and (pLe hg hh) (pLe hh hf))

private theorem pHits {f g h : α → PointCode} (hf : PolyRaw f) (hg : PolyRaw g) (hh : PolyRaw h) :
    PolyRaw (fun a => hits (f a) (g a) (h a)) :=
  PolyRaw.boolOp Bool.and (pEqSigned (pOrient hf hg hh) (PolyRaw.const (0, 0)))
    (PolyRaw.boolOp Bool.and (pBetween (pfst hf) (pfst hg) (pfst hh))
      (pBetween (psnd hf) (psnd hg) (psnd hh)))

private theorem pOpposite {f g : α → Signed} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => opposite (f a) (g a)) :=
  let h₀ : PolyRaw (fun _ : α => ((0, 0) : Signed)) := PolyRaw.const _
  PolyRaw.boolOp Bool.or (PolyRaw.boolOp Bool.and (pLtSigned h₀ hf) (pLtSigned hg h₀))
    (PolyRaw.boolOp Bool.and (pLtSigned hf h₀) (pLtSigned h₀ hg))

private theorem pIntersects {a b c d : α → PointCode} (ha : PolyRaw a) (hb : PolyRaw b)
    (hc : PolyRaw c) (hd : PolyRaw d) :
    PolyRaw (fun x => intersects (a x) (b x) (c x) (d x)) :=
  PolyRaw.boolOp Bool.or (PolyRaw.boolOp Bool.or (PolyRaw.boolOp Bool.or
    (PolyRaw.boolOp Bool.or (PolyRaw.boolOp Bool.and
      (pOpposite (pOrient hc hd ha) (pOrient hc hd hb))
      (pOpposite (pOrient ha hb hc) (pOrient ha hb hd)))
      (pHits hc hd ha)) (pHits hc hd hb)) (pHits ha hb hc)) (pHits ha hb hd)

private theorem pSimple {l : α → List β} {v : α → ℕ → PointCode} (hl : PolyRaw l)
    (hv : PolyRaw (fun p : α × ℕ => v p.1 p.2)) :
    PolyRaw (fun a => simpleOK (l a).length (v a)) := by
  have h₁ := pNext (pLength (PolyRaw.fst.comp hl)) PolyRaw.snd
  have h₂ := pNext (pLength (PolyRaw.fst.comp hl)) h₁
  have hv₁ := (PolyRaw.fst.pair h₁).comp hv
  have hv₂ := (PolyRaw.fst.pair h₂).comp hv
  have hstep := PolyRaw.boolOp Bool.and (pNot (pPointEq hv hv₁))
    (pNot (PolyRaw.boolOp Bool.or (pHits hv₁ hv₂ hv) (pHits hv hv₁ hv₂)))
  have hlen := pLength ((pfst (PolyRaw.fst (α := α × ℕ) (β := ℕ))).comp hl)
  have hj : PolyRaw (fun p : (α × ℕ) × ℕ => p.1.2) := psnd PolyRaw.fst
  have hk : PolyRaw (fun p : (α × ℕ) × ℕ => p.2) := PolyRaw.snd
  have houter : PolyRaw (fun p : (α × ℕ) × ℕ => p.1) := PolyRaw.fst
  have hj' := pNext hlen hj
  have hk' := pNext hlen hk
  have hvj := houter.comp hv
  have hvj' := houter.comp hv₁
  have hvk := ((pfst houter).pair hk).comp hv
  have hvk' := ((pfst houter).pair hk').comp hv
  have hpair := PolyRaw.boolOp Bool.or (PolyRaw.boolOp Bool.or (pEq hj hk)
    (PolyRaw.boolOp Bool.or (pEq hk hj') (pEq hj hk')))
    (pNot (pIntersects hvj hvj' hvk hvk'))
  have h₃ : PolyRaw (fun a => decide (3 ≤ (l a).length)) := by
    refine (pNot (pLt (pLength hl) (PolyRaw.const 3))).congr fun a => ?_
    by_cases h : 3 ≤ (l a).length
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_ge h]
  refine PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and h₃ (pAllIdx hl hstep))
    (pAllIdx hl (pAllIdx (PolyRaw.fst.comp hl) ?_))
  exact hpair.congr fun p => by simp

private theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  have ha : a + 1 ≤ 2 ^ a.size := Nat.size_le.mp le_rfl
  have hb : b + 1 ≤ 2 ^ b.size := Nat.size_le.mp le_rfl
  have h := Nat.mul_le_mul ha hb
  nlinarith

private theorem pSum : PolyRaw (fun l : List ℕ => l.sum) := by
  have hsize (l : List ℕ) (a : ℕ) : (l.foldl (· + ·) a).size ≤ a.size + (l.map Nat.size).sum := by
    induction l generalizing a with
    | nil => simp
    | cons b l ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have h := size_add_le a b
      exact (ih (a + b)).trans (by omega)
  have henc (l : List ℕ) : (l.map Nat.size).sum ≤ (bitEncode l).length := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons b l ih =>
      simp only [List.map_cons, List.sum_cons, encode_cons, List.length_append, length_delimit,
        PolyRaw.encode_nat, length_encodeNat]
      omega
  have hf : PolyRaw (fun p : ℕ × List ℕ => p.2.foldl (· + ·) p.1) :=
    PolyRaw.foldl (PolyRaw.natAdd PolyRaw.fst PolyRaw.snd) Polynomial.X fun a l => by
      simp only [encode_pair, List.length_append, length_delimit, PolyRaw.encode_nat,
        length_encodeNat, Polynomial.eval_X]
      have := (hsize l a).trans (Nat.add_le_add_left (henc l) _)
      omega
  exact ((PolyRaw.const 0 |>.pair PolyRaw.id).comp hf).congr (fun l => by rw [List.sum_eq_foldl])

private theorem pArea {l : α → List β} {v : α → ℕ → PointCode} {A : α → RatCode} (hl : PolyRaw l)
    (hv : PolyRaw (fun p : α × ℕ => v p.1 p.2)) (hA : PolyRaw A) :
    PolyRaw (fun a => areaOK (l a).length (v a) (A a)) := by
  have hnext := pNext (pLength (PolyRaw.fst.comp hl)) PolyRaw.snd
  have hds := PolyRaw.listMap (f := fun a j => det (v a j) (v a (next (l a).length j)))
    (hl.comp PolyRaw.rangeLength) (pDet hv ((PolyRaw.fst.pair hnext).comp hv))
  have htotal := ((PolyRaw.listMap (f := fun _ (s : Signed) => s.1) hds PolyRaw.snd_fst).comp
    pSum).pair ((PolyRaw.listMap (f := fun _ (s : Signed) => s.2) hds PolyRaw.snd_snd).comp pSum)
  have ht := pMul htotal ((psnd hA).pair (PolyRaw.const 0))
  have hb := pMul (PolyRaw.const (2, 0)) (pfst hA)
  exact PolyRaw.boolOp Bool.and (pLe ht hb) (pLe (pNeg ht) hb)

end PolyTime

private theorem pFormed : PolyRaw formedOK := by
  have hget : PolyRaw (fun p : MinimumAreaPolygonalizationInstance × ℕ => entries p.1 p.2) :=
    pGetD (pfst PolyRaw.fst) PolyRaw.snd ((0, 0), (0, 0))
  exact PolyRaw.boolOp Bool.and (pDistinct PolyRaw.fst hget (pPointEq PolyRaw.fst PolyRaw.snd))
    (pLt (PolyRaw.const 0) (psnd PolyRaw.snd))

private theorem pOrder : PolyRaw (fun q : List PointCode × List ℕ => orderOK q.1.length q.2) := by
  have hl : PolyRaw (fun q : List PointCode × List ℕ => q.1) := PolyRaw.fst
  have hw : PolyRaw (fun q : List PointCode × List ℕ => q.2) := PolyRaw.snd
  have hidx : PolyRaw (fun p : (List PointCode × List ℕ) × ℕ => p.1.2.getD p.2 0) :=
    pGetD (psnd PolyRaw.fst) PolyRaw.snd 0
  have hvalid := pAll hw (f := fun q a => decide (a < q.1.length))
    (pLt PolyRaw.snd (pLength (PolyRaw.fst.comp hl)))
  have hlen := pEq (pLength hw) (pLength hl)
  exact PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and hlen hvalid)
    (pDistinct hl hidx PolyRaw.natEq)

private abbrev CheckInput := MinimumAreaPolygonalizationInstance × List ℕ

private theorem polyCheck : PolyRaw (α := CheckInput) check := by
  have hi : PolyRaw (fun q : CheckInput => q.1) := PolyRaw.fst
  have hl := pfst hi
  have hw : PolyRaw (fun q : CheckInput => q.2) := PolyRaw.snd
  have hA := psnd hi
  have hget : PolyRaw (fun p : CheckInput × ℕ => entries p.1.1 p.2) :=
    pGetD (PolyRaw.fst.comp hl) PolyRaw.snd ((0, 0), (0, 0))
  have hidx : PolyRaw (fun p : CheckInput × ℕ => p.1.2.getD p.2 0) :=
    pGetD (PolyRaw.fst.comp hw) PolyRaw.snd 0
  let vertices (q : CheckInput) (j : ℕ) := entries q.1 (q.2.getD j 0)
  have hfst : PolyRaw (fun p : CheckInput × ℕ => p.1) := PolyRaw.fst
  have hv : PolyRaw (fun p : CheckInput × ℕ => vertices p.1 p.2) := (hfst.pair hidx).comp hget
  have hformed := hi.comp pFormed
  have horder := (hl.pair hw).comp pOrder
  have hs := pSimple (v := vertices) hl hv
  have ha := pArea (v := vertices) hl hv hA
  exact PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and hformed horder)
    hs) ha

private theorem polyVerify : IsPolyTime verify := by
  have hn := polyCanonical_nat
  have hp := polyCanonical_prod hn hn
  have hi := polyCanonical_prod (polyCanonical_list (polyCanonical_prod hp hp))
    (polyCanonical_prod hp hn)
  have hn' := polyDecodable_nat
  have hp' := polyDecodable_prod hn' hn'
  have hi' := polyDecodable_prod (polyDecodable_list (polyDecodable_prod hp' hp'))
    (polyDecodable_prod hp' hn')
  have hd := PolyRaw.decodeElim (polyCanonical_prod hi (polyCanonical_list hn))
    (polyDecodable_prod hi' (polyDecodable_list hn')) polyCheck false
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  exact MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    ((polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp hd)
    (by
      rintro ⟨x, w⟩
      simp only [Function.comp_apply, encode_pair, firstFrame_delimit, afterFrame_delimit,
        unframeBits_encode, verify])

private theorem verify_decode (x w : Bits) : verify (x, w) =
    match bitDecode (α := MinimumAreaPolygonalizationInstance) x, bitDecode (α := List ℕ) w with
    | some i, some order => check (i, order)
    | _, _ => false := by
  rw [verify, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  simp only [Option.bind_some]
  cases bitDecode (α := MinimumAreaPolygonalizationInstance) x <;>
    cases bitDecode (α := List ℕ) w <;> rfl

/-- **MINIMUM AREA POLYGONALIZATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumAreaPolygonalization_mem_NP :
    minimumAreaPolygonalizationDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumAreaPolygonalizationInstance) x with
  | none => simp [minimumAreaPolygonalizationDec, hx, verify_decode]
  | some i =>
    simp only [minimumAreaPolygonalizationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hf, σ, hs, ha⟩
      refine ⟨bitEncode (order σ), ?_, ?_⟩
      · have h := decoded_fst_list_length_le hx
        simpa using bounded_nat_list_encode_length_le (order σ) x.length
          (by simpa [order] using h) (by
            intro a ha
            obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
            exact (σ j).isLt.trans_le h)
      · simp only [verify_decode, hx, bitDecode_bitEncode, check_spec]
        exact ⟨hf, σ, rfl, hs, ha⟩
    · rintro ⟨w, -, hv⟩
      rw [verify_decode, hx] at hv
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [hw] at hv
      | some ws =>
        obtain ⟨hf, σ, -, hs, ha⟩ := (check_spec i ws).1 (by simpa [hw] using hv)
        exact ⟨hf, σ, hs, ha⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumAreaPolygonalization
