/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanarHardness.Geometry
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gluing rectilinear charts

A drawing is assembled from a family of disjoint boxes, each with another family of
segments outside it. The non-strict coordinate inequalities at the endpoints become strict
in the relative interiors. Thus the local crossing checks need not compare pairs of edges
from different charts.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar.Layout

open FlipDistancePointSetTriangulation.Internal.Geometry (segment_eq_segment)
open Set

@[expose] public section

abbrev Site := ℤ × ℤ
abbrev Stroke := Site × Site

noncomputable def castPt (z : Site) : ℝ × ℝ := (z.1, z.2)

def Clear (e f : Stroke) := Clean (castPt e.1) (castPt e.2) (castPt f.1) (castPt f.2)

/-- A family of nondegenerate strokes meeting only at endpoints common to both strokes. -/
def Drawing (S : Set Stroke) : Prop :=
  (∀ e ∈ S, e.1 ≠ e.2) ∧ ∀ e ∈ S, ∀ f ∈ S, e ≠ f → Clear e f

/-- Four coordinate projections, positive and negative. -/
def coord (i : Fin 4) (p : Site) : ℤ :=
  if i = 0 then p.1 else if i = 1 then -p.1 else if i = 2 then p.2 else -p.2

private noncomputable def axis (i : Fin 4) (p : ℝ × ℝ) : ℝ :=
  if i = 0 then p.1 else if i = 1 then -p.1 else if i = 2 then p.2 else -p.2

/-- Every point except possibly an endpoint lies in the open box. -/
def InBox (c : Site) (r : ℤ) (e : Stroke) : Prop :=
  ∀ i, coord i e.1 ≤ coord i c + r ∧ coord i e.2 ≤ coord i c + r ∧
    (coord i e.1 < coord i c + r ∨ coord i e.2 < coord i c + r)

/-- Some supporting line of the box separates the open segment from the closed box. -/
def Beyond (c : Site) (r : ℤ) (e : Stroke) : Prop :=
  ∃ i, coord i c + r ≤ coord i e.1 ∧ coord i c + r ≤ coord i e.2 ∧
    (coord i c + r < coord i e.1 ∨ coord i c + r < coord i e.2)

instance instDecidableInBox (c : Site) (r : ℤ) (e : Stroke) : Decidable (InBox c r e) := by
  unfold InBox; infer_instance

instance instDecidableBeyond (c : Site) (r : ℤ) (e : Stroke) : Decidable (Beyond c r e) := by
  unfold Beyond; infer_instance

private theorem interp_mem (e : Stroke) (i : Fin 4) (p : ℝ × ℝ)
    (h : p ∈ SimpleGraph.Segment (castPt e.1) (castPt e.2)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      axis i p = (1 - t) * (coord i e.1 : ℝ) + t * (coord i e.2 : ℝ) ∧
      (t = 0 → p = castPt e.1) ∧ (t = 1 → p = castPt e.2) := by
  obtain ⟨t, ht, ht', hx, hy⟩ := h
  refine ⟨t, ht, ht', ?_, ?_, ?_⟩
  · simp only [axis, coord, hx, hy, castPt, apply_ite Int.cast, Int.cast_neg]
    split_ifs <;> ring
  · rintro rfl; exact Prod.ext (by simpa using hx) (by simpa using hy)
  · rintro rfl; exact Prod.ext (by simpa using hx) (by simpa using hy)

private theorem strict_interp {a b k t : ℝ} (h : a ≤ k) (h' : b ≤ k) (hs : a < k ∨ b < k)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1 - t) * a + t * b ≤ k ∧ ((1 - t) * a + t * b = k → t = 0 ∨ t = 1) := by
  have h₁ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht')
  have h₂ := mul_le_mul_of_nonneg_left h' ht
  refine ⟨by linarith, fun he => ?_⟩
  by_cases h0 : t = 0
  · exact Or.inl h0
  right
  by_contra h1
  rcases hs with ha | hb
  · linarith [mul_lt_mul_of_pos_left ha (sub_pos.mpr (ht'.lt_of_ne h1))]
  · linarith [mul_lt_mul_of_pos_left hb (ht.lt_of_ne (Ne.symm h0))]

/-- A stroke in a box and one beyond a supporting line of the same box can meet only at
an endpoint common to both. -/
theorem clear_box {c : Site} {r : ℤ} {e f : Stroke} (h : InBox c r e) (h' : Beyond c r f) :
    Clear e f := by
  obtain ⟨i, ha, hb, hs⟩ := h'
  obtain ⟨hc, hd, hu⟩ := h i
  intro p hp
  obtain ⟨t, ht, ht', he, e₀, e₁⟩ := interp_mem e i p hp.1
  obtain ⟨u, hv, hv', hf, f₀, f₁⟩ := interp_mem f i p hp.2
  let z : ℝ := ((coord i c + r : ℤ) : ℝ)
  have hl := strict_interp (a := (coord i e.1 : ℝ)) (b := (coord i e.2 : ℝ)) (k := z)
    (Int.cast_le.mpr hc) (Int.cast_le.mpr hd) (hu.imp Int.cast_lt.mpr Int.cast_lt.mpr) ht ht'
  have hr := strict_interp (a := -(coord i f.1 : ℝ)) (b := -(coord i f.2 : ℝ)) (k := -z)
    (neg_le_neg (Int.cast_le.mpr ha)) (neg_le_neg (Int.cast_le.mpr hb))
    (hs.imp (fun e => neg_lt_neg (Int.cast_lt.mpr e))
      (fun e => neg_lt_neg (Int.cast_lt.mpr e))) hv hv'
  exact ⟨(hl.2 (by linarith [hl.1, hr.1])).imp e₀ e₁,
    (hr.2 (by linarith [hl.1, hr.1])).imp f₀ f₁⟩

/-- A box separates the interior drawing from the exterior drawing. -/
theorem Drawing.glue {A B : Set Stroke} {c : Site} {r : ℤ} (ha : Drawing A) (hb : Drawing B)
    (hi : ∀ e ∈ A, InBox c r e) (ho : ∀ f ∈ B, Beyond c r f) : Drawing (A ∪ B) := by
  refine ⟨fun e h => h.elim (ha.1 e) (hb.1 e), ?_⟩
  rintro e (he | he) f (hf | hf) hn
  · exact ha.2 e he f hf hn
  · exact clear_box (hi _ he) (ho _ hf)
  · exact Clean.exchange (clear_box (hi _ hf) (ho _ he))
  · exact hb.2 e he f hf hn

/-- A family of boxes and an exterior drawing. Each local drawing lies within its box and
outside all the other boxes. -/
theorem glue_boxes {I : Type} (C : I → Site) (r : ℤ) (A : I → Set Stroke) (B : Set Stroke)
    (ha : ∀ i, Drawing (A i)) (hb : Drawing B)
    (hi : ∀ i, ∀ e ∈ A i, InBox (C i) r e)
    (ho : ∀ i j, i ≠ j → ∀ e ∈ A i, Beyond (C j) r e)
    (hout : ∀ i, ∀ e ∈ B, Beyond (C i) r e) : Drawing ((⋃ i, A i) ∪ B) := by
  simp only [Drawing, Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro e (⟨i, he⟩ | he)
    · exact (ha i).1 e he
    · exact hb.1 e he
  rintro e (⟨i, he⟩ | he) f (⟨j, hf⟩ | hf) hn
  · by_cases h : i = j
    · subst j; exact (ha i).2 e he f hf hn
    exact clear_box (hi i _ he) (ho j i (Ne.symm h) _ hf)
  · exact clear_box (hi i _ he) (hout i _ hf)
  · exact Clean.exchange (clear_box (hi j _ hf) (hout j _ he))
  · exact hb.2 e he f hf hn

/-- Scale a stroke by an integer factor, then translate it by `o`. -/
def put (o : Site) (m : ℤ) (e : Stroke) : Stroke :=
  ((o.1 + m * e.1.1, o.2 + m * e.1.2), (o.1 + m * e.2.1, o.2 + m * e.2.2))

theorem Drawing.put {A : Set Stroke} (ha : Drawing A) (o : Site) (m : ℤ) (hm : 0 < m) :
    Drawing (Layout.put o m '' A) := by
  constructor
  · rintro _ ⟨e, he, rfl⟩ h
    simp only [Layout.put, Prod.mk.injEq, add_right_inj, mul_right_inj' hm.ne'] at h
    exact ha.1 e he (Prod.ext h.1 h.2)
  rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ hn
  let g := chart (castPt o) (m, 0) (0, m)
  have hg : Function.Injective g := chart_injective _ _ _ (by
    simp [hm.ne'])
  have h := Clean.map (ha.2 _ he _ hf (ne_of_apply_ne _ hn)) g hg
  unfold Clear Layout.put
  simpa [g, chart_apply, castPt, Prod.ext_iff, Prod.smul_mk, mul_comm, Prod.mk_add_mk] using h

private theorem coord_add (o p : Site) (m : ℤ) (i : Fin 4) :
    coord i (o.1 + m * p.1, o.2 + m * p.2) = coord i o + m * coord i p := by
  unfold coord
  split_ifs <;> ring

private theorem coord_zero (i : Fin 4) : coord i (0, 0) = 0 := by simp [coord]

theorem InBox.put {r : ℤ} {e : Stroke} (h : InBox (0, 0) r e) (o : Site) (m : ℤ) (hm : 0 < m) :
    InBox o (m * r) (Layout.put o m e) := by
  intro i
  have h' := h i
  rw [coord_zero, zero_add] at h'
  simp only [Layout.put, coord_add o e.1, coord_add o e.2, add_le_add_iff_left,
    add_lt_add_iff_left, mul_le_mul_iff_right₀ hm, mul_lt_mul_iff_right₀ hm]
  exact h'

theorem Beyond.put {r : ℤ} {e : Stroke} (h : Beyond (0, 0) r e) (o : Site) (m : ℤ) (hm : 0 < m) :
    Beyond o (m * r) (Layout.put o m e) := by
  obtain ⟨i, hi⟩ := h
  rw [coord_zero, zero_add] at hi
  refine ⟨i, ?_⟩
  simp only [Layout.put, coord_add o e.1, coord_add o e.2, add_le_add_iff_left,
    add_lt_add_iff_left, mul_le_mul_iff_right₀ hm, mul_lt_mul_iff_right₀ hm]
  exact hi

/-- Even when the boundaries touch, a gap between the interiors suffices. -/
def Apart (o p : Site) (r : ℤ) : Prop :=
  o.1 + r ≤ p.1 - r ∨ p.1 + r ≤ o.1 - r ∨ o.2 + r ≤ p.2 - r ∨ p.2 + r ≤ o.2 - r

instance instDecidableApart (o p : Site) (r : ℤ) : Decidable (Apart o p r) := by
  unfold Apart; infer_instance

theorem InBox.beyond {o p : Site} {r : ℤ} {e : Stroke} (h : InBox o r e)
    (hs : Apart o p r) : Beyond p r e := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  norm_num [coord] at h₀ h₁ h₂ h₃
  rcases hs with hx | hx | hy | hy
  · refine ⟨1, ?_⟩; norm_num [coord]; omega
  · refine ⟨0, ?_⟩; norm_num [coord]; omega
  · refine ⟨3, ?_⟩; norm_num [coord]; omega
  · refine ⟨2, ?_⟩; norm_num [coord]; omega

/-! ### Subdividing the straight sections of polygonal wires -/

/-- A directed stroke may be traversed in either direction. -/
def Uses (A : Set Stroke) (e : Stroke) : Prop := e ∈ A ∨ e.swap ∈ A

theorem Drawing.nonzero {A : Set Stroke} (ha : Drawing A) {e : Stroke} (h : Uses A e) :
    castPt e.1 ≠ castPt e.2 := by
  intro he
  have eq : e.1 = e.2 := by simpa [castPt, Prod.ext_iff] using he
  rcases h with h | h
  · exact ha.1 _ h eq
  · exact ha.1 _ h eq.symm

theorem Drawing.clear {A : Set Stroke} (ha : Drawing A) {e f : Stroke}
    (he : Uses A e) (hf : Uses A f) (hn : e ≠ f) (hs : e ≠ f.swap) : Clear e f := by
  rcases he with he | he <;> rcases hf with hf | hf
  · exact ha.2 _ he _ hf hn
  · exact (Clean.exchange (ha.2 _ he _ hf hs)).swap.exchange
  · exact Clean.swap (ha.2 _ he _ hf (fun h => hs (by rw [← h]; rfl)))
  · exact (Clean.swap (ha.2 _ he _ hf
      (fun h => hn (by simpa using congrArg Prod.swap h)))).exchange.swap.exchange

/-- The `j`th knot of a stroke cut into `n` equal intervals. -/
noncomputable def knot (e : Stroke) (n j : ℕ) : ℝ × ℝ :=
  AffineMap.lineMap (castPt e.1) (castPt e.2) ((j : ℝ) / n)

theorem knot_zero (e : Stroke) (n : ℕ) : knot e n 0 = castPt e.1 := by simp [knot]

theorem knot_last (e : Stroke) {n : ℕ} (hn : 0 < n) : knot e n n = castPt e.2 := by
  simp [knot, hn.ne']

theorem knot_inj {e : Stroke} {n : ℕ} (he : castPt e.1 ≠ castPt e.2) (hn : 0 < n) :
    Function.Injective (knot e n) := by
  intro i j hij
  have h := AffineMap.lineMap_injective ℝ he hij
  exact Nat.cast_injective (R := ℝ) (div_left_inj₀ (by positivity : (n : ℝ) ≠ 0) |>.mp h)

private theorem stroke_part {e : Stroke} {n j : ℕ} (hj : j < n)
    (he : castPt e.1 ≠ castPt e.2) {x : ℝ × ℝ}
    (h : x ∈ SimpleGraph.Segment (knot e n j) (knot e n (j + 1))) :
    x ∈ SimpleGraph.Segment (castPt e.1) (castPt e.2) ∧
      (x ∈ ({castPt e.1, castPt e.2} : Set _) → x ∈ ({knot e n j, knot e n (j + 1)} : Set _)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hj
  have hle : (j : ℝ) / n ≤ ((j + 1 : ℕ) : ℝ) / n := by gcongr; omega
  rw [segment_eq_segment, knot, knot, ← image_segment, segment_eq_Icc hle] at h
  obtain ⟨u, hu, rfl⟩ := h
  have h0 : (0 : ℝ) ≤ (j : ℝ) / n := by positivity
  have h1 : ((j + 1 : ℕ) : ℝ) / n ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hj)
  constructor
  · rw [segment_eq_segment, segment_eq_image_lineMap]
    exact ⟨u, Icc_subset_Icc h0 h1 hu, rfl⟩
  · intro hm
    have hinj := AffineMap.lineMap_injective ℝ he
    rcases hm with h | h
    · have eq := hinj (h.trans (AffineMap.lineMap_apply_zero _ _).symm)
      exact Or.inl (congrArg _ (le_antisymm (eq.le.trans h0) hu.1))
    · change _ = castPt e.2 at h
      have eq := hinj (h.trans (AffineMap.lineMap_apply_one _ _).symm)
      exact Or.inr (congrArg _ (le_antisymm hu.2 (h1.trans eq.ge)))

private theorem consecutive {e : Stroke} {n i j : ℕ} (he : castPt e.1 ≠ castPt e.2)
    (hi : i < n) (hij : i < j) :
    Clean (knot e n i) (knot e n (i + 1)) (knot e n j) (knot e n (j + 1)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hi
  have mono {a b : ℕ} (h : a ≤ b) : (a : ℝ) / n ≤ (b : ℝ) / n := by gcongr
  intro p hp
  simp only [segment_eq_segment, knot, ← image_segment,
    segment_eq_Icc (mono (Nat.le_succ _))] at hp
  obtain ⟨⟨u, hu, rfl⟩, ⟨v, hv, h⟩⟩ := hp
  obtain rfl := AffineMap.lineMap_injective ℝ he h
  have eq := le_antisymm hu.2 (le_trans (mono hij) hv.1)
  have eq' := le_antisymm (le_trans hu.2 (mono hij)) hv.1
  exact ⟨Or.inr (congrArg _ eq), Or.inl (congrArg _ eq')⟩

/-- Intervals from different noncrossing strokes or different intervals in one cut
meet only at common endpoints. -/
theorem Drawing.cut {A : Set Stroke} (ha : Drawing A) {e f : Stroke} {n m i j : ℕ}
    (he : Uses A e) (hf : Uses A f) (hi : i < n) (hj : j < m) (hs : e ≠ f.swap)
    (hn : e = f → n = m ∧ i ≠ j) :
    Clean (knot e n i) (knot e n (i + 1)) (knot f m j) (knot f m (j + 1)) := by
  by_cases hef : e = f
  · obtain ⟨rfl, hne⟩ := hn hef
    subst f
    rcases lt_or_gt_of_ne hne with h | h
    · exact consecutive (ha.nonzero he) hi h
    · exact Clean.exchange (consecutive (ha.nonzero he) hj h)
  intro p hp
  have h₁ := stroke_part hi (ha.nonzero he) hp.1
  have h₂ := stroke_part hj (ha.nonzero hf) hp.2
  have hx := ha.clear he hf hef hs ⟨h₁.1, h₂.1⟩
  exact ⟨h₁.2 hx.1, h₂.2 hx.2⟩

/-- A symbolic knot, given by a site or by a stroke, a subdivision count, and an index.
The intended interior indices satisfy `0 < i ∧ i < n`. -/
inductive Mark where
  | site (p : Site)
  | mid (e : Stroke) (n i : ℕ)
  deriving DecidableEq

noncomputable def Mark.point : Mark → ℝ × ℝ
  | .site p => castPt p
  | .mid e n i => knot e n i

def mark (e : Stroke) (n j : ℕ) : Mark :=
  if j = 0 then .site e.1 else if j = n then .site e.2 else .mid e n j

theorem point_mark (e : Stroke) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (mark e n j).point = knot e n j := by
  unfold mark
  split
  · subst j; exact (knot_zero _ _).symm
  split
  · subst j; exact (knot_last _ hn).symm
  rfl

private theorem vertex_only {e : Stroke} {n j : ℕ} (he : castPt e.1 ≠ castPt e.2)
    (hn : 0 < n) (hj : j ≤ n) :
    knot e n j ∈ SimpleGraph.Segment (castPt e.1) (castPt e.2) ∧
      (knot e n j ∈ ({castPt e.1, castPt e.2} : Set _) → ∃ p, mark e n j = .site p) := by
  constructor
  · rw [segment_eq_segment, segment_eq_image_lineMap]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨(j : ℝ) / n, ⟨by positivity, (div_le_one hn').mpr (by exact_mod_cast hj)⟩, rfl⟩
  · rintro (h | h)
    · have e₁ := knot_inj he hn (h.trans (knot_zero e n).symm)
      exact ⟨e.1, by simp [mark, e₁]⟩
    · change knot e n j = castPt e.2 at h
      have e₂ := knot_inj he hn (h.trans (knot_last e hn).symm)
      exact ⟨e.2, by simp [mark, e₂, hn.ne']⟩

/-- In a drawing, symbolic knots on different strokes can collide only at original
sites. For a single stroke the subdivision count must agree. -/
theorem Drawing.mark_eq {A : Set Stroke} (ha : Drawing A) {e f : Stroke} {n m i j : ℕ}
    (he : Uses A e) (hf : Uses A f) (hn : 0 < n) (hm : 0 < m) (hi : i ≤ n) (hj : j ≤ m)
    (hs : e ≠ f.swap) (hl : e = f → n = m)
    (h : (mark e n i).point = (mark f m j).point) : mark e n i = mark f m j := by
  have eq := h
  rw [point_mark e hn, point_mark f hm] at eq
  by_cases ht : e = f
  · obtain rfl := hl ht
    subst f
    rw [knot_inj (ha.nonzero he) hn eq]
  have h₁ := vertex_only (ha.nonzero he) hn hi
  have h₂ := vertex_only (ha.nonzero hf) hm hj
  have hx := ha.clear he hf ht hs ⟨h₁.1, eq.symm ▸ h₂.1⟩
  obtain ⟨x, ex⟩ := h₁.2 hx.1
  obtain ⟨y, ey⟩ := h₂.2 (eq ▸ hx.2)
  rw [ex, ey] at h ⊢
  simpa [Mark.point, castPt, Prod.ext_iff] using h

/-- A compressed stroke in a path of `b+1` strokes. The first `b` each take one
link. The last stroke takes the remaining `32-b` links. -/
structure Slice where
  edge : Stroke
  n : ℕ
  j : ℕ
  lt : j < n

def Slice.start (s : Slice) := mark s.edge s.n s.j

def Slice.stop (s : Slice) := mark s.edge s.n (s.j + 1)

/-- For `b < 32`, split a polyline with `b` interior bends into a total of 32 links. -/
def sectionAt (p : ℕ → Site) (b : ℕ) (j : Fin 32) : Slice :=
  if h : j.val < b then ⟨(p j, p (j.val + 1)), 1, 0, by decide⟩
  else ⟨(p b, p 32), 32 - b, j.val - b, by omega⟩

def atKnot (p : ℕ → Site) (b k : ℕ) :=
  if k ≤ b then Mark.site (p k) else mark (p b, p 32) (32 - b) (k - b)

theorem sectionAt_start (p : ℕ → Site) (b : ℕ) (j : Fin 32) :
    (sectionAt p b j).start = atKnot p b j.val := by
  by_cases h : j.val < b
  · simp [sectionAt, h, atKnot, h.le, Slice.start, mark]
  by_cases e : j.val = b
  · subst b; simp [sectionAt, atKnot, Slice.start, mark]
  simp [sectionAt, h, Slice.start, atKnot, show ¬j.val ≤ b by omega]

theorem sectionAt_stop (p : ℕ → Site) (b : ℕ) (j : Fin 32) :
    (sectionAt p b j).stop = atKnot p b (j.val + 1) := by
  by_cases h : j.val < b
  · simp [sectionAt, h, atKnot, show j.val + 1 ≤ b from h, Slice.stop, mark]
  simp [sectionAt, h, Slice.stop, atKnot, show j.val + 1 - b = j.val - b + 1 by omega]

theorem atKnot_last (p : ℕ → Site) {b : ℕ} (hb : b < 32) :
    atKnot p b 32 = .site (p 32) := by
  simp [atKnot, mark, hb.not_ge, show 32 - b ≠ 0 by omega]

end

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar.Layout
