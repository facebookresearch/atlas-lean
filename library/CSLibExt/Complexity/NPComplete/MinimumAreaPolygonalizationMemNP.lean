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
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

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
open MetaMathlibExt BitstringEncoding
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

/-! ### Polynomial time on the canonical bit encodings -/

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [formedOK, orderOK, simpleOK, distinct, allIdx, Bool.decide_or]
  fun_prop [areaOK, twiceArea, entries, next, pointEq, adjacentOK, intersects, hits, opposite,
    between, orient, det, vector, eq, le, lt, sub, mul, add, neg]

open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- **MINIMUM AREA POLYGONALIZATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumAreaPolygonalization_mem_NP :
    minimumAreaPolygonalizationDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have hp := polyCanonical_prod hn hn
  have hi := polyCanonical_prod (polyCanonical_list (polyCanonical_prod hp hp))
    (polyCanonical_prod hp hn)
  have hn' := polyDecodable_nat
  have hp' := polyDecodable_prod hn' hn'
  have hi' := polyDecodable_prod (polyDecodable_list (polyDecodable_prod hp' hp'))
    (polyDecodable_prod hp' hn')
  refine mem_NP_of_polyRaw hi hi' (polyCanonical_list hn) (polyDecodable_list hn')
    (P := fun i => WellFormed i ∧ MinimumAreaPolygonalizationFeasible i)
    ?_ polyCheck ?_ (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := MinimumAreaPolygonalizationInstance) x <;>
      simp [minimumAreaPolygonalizationDec, hx]
  · intro i w hw
    obtain ⟨hf, σ, -, hs, ha⟩ := (check_spec i w).1 hw
    exact ⟨hf, σ, hs, ha⟩
  · rintro i ⟨hf, σ, hs, ha⟩
    refine ⟨order σ, (check_spec i _).2 ⟨hf, σ, rfl, hs, ha⟩, ?_⟩
    have h : i.1.length ≤ (bitEncode i).length :=
      decoded_fst_list_length_le (bitDecode_bitEncode i)
    simpa using bounded_nat_list_encode_length_le (order σ) (bitEncode i).length
      (by simpa [order] using h) (by
        intro a ha
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        exact (σ j).isLt.trans_le h)

end MetaMathlibExt.Complexity.NPComplete.MinimumAreaPolygonalization
