/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognitionWeakRectangleVisibilityRecognitionMemNP
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push

/-!
# Bands of visibility between rectangles

`HBand` and `VBand` record where opposite sides of a rectangle attach, not whether the
rectangle is nondegenerate or free of obstacles. In a layout, every band of visibility has
one of these two forms, in one of the two directions. Conversely, either attachment gives
a band if the rectangle is nondegenerate and avoids all rectangle interiors.

Exchanging the axes preserves layouts. An injective edge-preserving map into a weak
rectangle visibility graph lets us pull its layout back to the domain.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition

/-- Exchange the two coordinate axes. -/
def Rect.swap (r : Rect) : Rect := (r.2.2.1, r.2.2.2, r.1, r.2.1)

namespace Internal

/-- Side attachments of `B` from the right side of `a` to the left side of `b`. -/
def HBand (a b B : Rect) : Prop :=
  B.1 = a.2.1 ∧ B.2.1 = b.1 ∧ a.2.2.1 ≤ B.2.2.1 ∧ B.2.2.2 ≤ a.2.2.2 ∧
    b.2.2.1 ≤ B.2.2.1 ∧ B.2.2.2 ≤ b.2.2.2

/-- Side attachments of `B` from the top of `a` to the bottom of `b`. -/
def VBand (a b B : Rect) : Prop := HBand a.swap b.swap B.swap

/-- A closed and an open interval are disjoint exactly when one ends before the other starts. -/
private theorem icc_disjoint_ioo {p q r s : ℝ} (hpq : p < q) (hrs : r < s) :
    Disjoint (Set.Icc p q) (Set.Ioo r s) ↔ q ≤ r ∨ s ≤ p := by
  rw [Set.disjoint_left]
  constructor
  · contrapose!
    rintro ⟨hr, hs⟩
    obtain ⟨t, hl, hu⟩ := exists_between (show max p r < min q s from
      max_lt (lt_min hpq hs) (lt_min hr hrs))
    rw [max_lt_iff] at hl
    rw [lt_min_iff] at hu
    exact ⟨t, ⟨hl.1.le, hu.1.le⟩, hl.2, hu.2⟩
  · simp only [Set.mem_Icc, Set.mem_Ioo]
    grind

/-- A closed rectangle misses an open one exactly when they are separated along one axis. -/
theorem region_disjoint_interior {a b : Rect} (ha : a.NonDegenerate) (hb : b.NonDegenerate) :
    Disjoint a.region b.interiorRegion ↔
      a.2.1 ≤ b.1 ∨ b.2.1 ≤ a.1 ∨ a.2.2.2 ≤ b.2.2.1 ∨ b.2.2.2 ≤ a.2.2.1 := by
  rw [Rect.region, Rect.interiorRegion, Set.disjoint_prod, icc_disjoint_ioo ha.1 hb.1,
    icc_disjoint_ioo ha.2 hb.2, or_assoc]

/-- Two closed intervals are disjoint exactly when one ends strictly before the other starts. -/
private theorem icc_disjoint_icc {p q r s : ℝ} (hpq : p ≤ q) (hrs : r ≤ s) :
    Disjoint (Set.Icc p q) (Set.Icc r s) ↔ q < r ∨ s < p := by
  rw [Set.disjoint_iff_inter_eq_empty, Set.Icc_inter_Icc, Set.Icc_eq_empty_iff]
  simp only [sup_le_iff, le_inf_iff, hpq, hrs, true_and, and_true, not_and_or, not_le]

/-- Two closed rectangles are disjoint exactly when they are strictly separated along one axis. -/
theorem region_disjoint_region {a b : Rect} (ha : a.NonDegenerate) (hb : b.NonDegenerate) :
    Disjoint a.region b.region ↔
      a.2.1 < b.1 ∨ b.2.1 < a.1 ∨ a.2.2.2 < b.2.2.1 ∨ b.2.2.2 < a.2.2.1 := by
  rw [Rect.region, Rect.region, Set.disjoint_prod, icc_disjoint_icc ha.1.le hb.1.le,
    icc_disjoint_icc ha.2.le hb.2.le, or_assoc]

private theorem segment_not_singleton {l h x : ℝ} (hlh : l < h) : ¬ Set.Icc l h ⊆ {x} := by
  intro hs
  have hl : l = x := hs (Set.left_mem_Icc.mpr hlh.le)
  have hh : h = x := hs (Set.right_mem_Icc.mpr hlh.le)
  exact hlh.ne (hl.trans hh.symm)

/-- Characterise containment of a nondegenerate vertical segment in a rectangle side. -/
private theorem vseg_subset_side {r : Rect} {x l h : ℝ} (hlh : l < h) (j : Fin 4) :
    ({x} ×ˢ Set.Icc l h : Set (ℝ × ℝ)) ⊆ r.side j ↔
      (j = 0 ∧ x = r.1 ∧ r.2.2.1 ≤ l ∧ h ≤ r.2.2.2) ∨
      (j = 1 ∧ x = r.2.1 ∧ r.2.2.1 ≤ l ∧ h ≤ r.2.2.2) := by
  have hne := (Set.singleton_nonempty x).prod (Set.nonempty_Icc.mpr hlh.le)
  fin_cases j <;> simp [Rect.side, Set.prod_subset_prod_iff' hne, Set.Icc_subset_Icc_iff hlh.le,
    segment_not_singleton hlh]

/-- Characterise containment of a nondegenerate horizontal segment in a rectangle side. -/
private theorem hseg_subset_side {r : Rect} {a b y : ℝ} (hab : a < b) (j : Fin 4) :
    (Set.Icc a b ×ˢ {y} : Set (ℝ × ℝ)) ⊆ r.side j ↔
      (j = 2 ∧ y = r.2.2.1 ∧ r.1 ≤ a ∧ b ≤ r.2.1) ∨
      (j = 3 ∧ y = r.2.2.2 ∧ r.1 ≤ a ∧ b ≤ r.2.1) := by
  have hne := (Set.nonempty_Icc.mpr hab.le).prod (Set.singleton_nonempty y)
  fin_cases j <;> simp [Rect.side, Set.prod_subset_prod_iff' hne, Set.Icc_subset_Icc_iff hab.le,
    segment_not_singleton hab, and_comm]

/-- Every visibility band in a layout has horizontal or vertical attachments, in either order. -/
theorem band_cases {V : Type*} {R : V → Rect} (hR : IsRectangleLayout R) {u v : V} {B : Rect}
    (h : IsBandOfVisibility R u v B) :
    HBand (R u) (R v) B ∨ HBand (R v) (R u) B ∨ VBand (R u) (R v) B ∨ VBand (R v) (R u) B := by
  obtain ⟨hB, ⟨k, ⟨j₁, h₁⟩, ⟨j₂, h₂⟩⟩, hav⟩ := h
  have hu := (region_disjoint_interior hB (hR.1 u)).mp (hav u)
  have hv := (region_disjoint_interior hB (hR.1 v)).mp (hav v)
  obtain ⟨nu₁, nu₂⟩ := hR.1 u
  obtain ⟨nv₁, nv₂⟩ := hR.1 v
  obtain ⟨nB₁, nB₂⟩ := hB
  fin_cases k
  · left
    have left := (vseg_subset_side (x := B.1) nB₂ j₁).mp h₁
    have right := (vseg_subset_side (x := B.2.1) nB₂ j₂).mp h₂
    unfold HBand
    grind
  · right; left
    have right := (vseg_subset_side (x := B.2.1) nB₂ j₁).mp h₁
    have left := (vseg_subset_side (x := B.1) nB₂ j₂).mp h₂
    unfold HBand
    grind
  · right; right; left
    have bottom := (hseg_subset_side (y := B.2.2.1) nB₁ j₁).mp h₁
    have top := (hseg_subset_side (y := B.2.2.2) nB₁ j₂).mp h₂
    simp only [VBand, HBand, Rect.swap]
    grind
  · right; right; right
    have top := (hseg_subset_side (y := B.2.2.2) nB₁ j₁).mp h₁
    have bottom := (hseg_subset_side (y := B.2.2.1) nB₁ j₂).mp h₂
    simp only [VBand, HBand, Rect.swap]
    grind

/-- A nondegenerate horizontal attachment avoiding every interior is a band. -/
theorem isBand_of_hband {V : Type*} {R : V → Rect} {u v : V} {B : Rect} (hB : B.NonDegenerate)
    (h : HBand (R u) (R v) B) (hav : ∀ w, Disjoint B.region (R w).interiorRegion) :
    IsBandOfVisibility R u v B := by
  obtain ⟨e₁, e₂, a₁, b₁, a₂, b₂⟩ := h
  refine ⟨hB, ⟨0, ⟨1, ?_⟩, ⟨0, ?_⟩⟩, hav⟩
  · exact (vseg_subset_side (x := B.1) hB.2 1).mpr (.inr ⟨rfl, e₁, a₁, b₁⟩)
  · exact (vseg_subset_side (x := B.2.1) hB.2 0).mpr (.inl ⟨rfl, e₂, a₂, b₂⟩)

/-- A nondegenerate vertical attachment avoiding every interior is a band. -/
theorem isBand_of_vband {V : Type*} {R : V → Rect} {u v : V} {B : Rect} (hB : B.NonDegenerate)
    (h : VBand (R u) (R v) B) (hav : ∀ w, Disjoint B.region (R w).interiorRegion) :
    IsBandOfVisibility R u v B := by
  obtain ⟨e₁, e₂, a₁, b₁, a₂, b₂⟩ := h
  refine ⟨hB, ⟨2, ⟨3, ?_⟩, ⟨2, ?_⟩⟩, hav⟩
  · exact (hseg_subset_side (y := B.2.2.1) hB.1 3).mpr (.inr ⟨rfl, e₁, a₁, b₁⟩)
  · exact (hseg_subset_side (y := B.2.2.2) hB.1 2).mpr (.inl ⟨rfl, e₂, a₂, b₂⟩)

/-- Exchanging the axes keeps rectangles nondegenerate. -/
theorem nonDegenerate_swap {r : Rect} : r.swap.NonDegenerate ↔ r.NonDegenerate := by
  simp only [Rect.NonDegenerate, Rect.swap, and_comm]

/-- Exchanging the axes keeps a region disjoint from an interior. -/
theorem disjoint_interior_swap {a b : Rect} (ha : a.NonDegenerate) (hb : b.NonDegenerate) :
    Disjoint a.swap.region b.swap.interiorRegion ↔ Disjoint a.region b.interiorRegion := by
  rw [region_disjoint_interior (nonDegenerate_swap.mpr ha) (nonDegenerate_swap.mpr hb),
    region_disjoint_interior ha hb]
  simp only [Rect.swap]
  tauto

/-- Exchanging the axes keeps regions disjoint. -/
private theorem disjoint_region_swap {a b : Rect} (ha : a.NonDegenerate) (hb : b.NonDegenerate) :
    Disjoint a.swap.region b.swap.region ↔ Disjoint a.region b.region := by
  rw [region_disjoint_region (nonDegenerate_swap.mpr ha) (nonDegenerate_swap.mpr hb),
    region_disjoint_region ha hb]
  simp only [Rect.swap]
  tauto

/-- Exchanging the axes keeps a layout a layout. -/
theorem isRectangleLayout_swap {V : Type*} {R : V → Rect} (hR : IsRectangleLayout R) :
    IsRectangleLayout fun v => (R v).swap :=
  ⟨fun v => nonDegenerate_swap.mpr (hR.1 v), fun u v huv =>
    (disjoint_region_swap (hR.1 u) (hR.1 v)).mpr (hR.2 u v huv)⟩

/-- Horizontal attachment of a nondegenerate `B` forces an `x` gap and positive `y` overlap. -/
theorem HBand.facts {a b B : Rect} (hB : B.NonDegenerate) (h : HBand a b B) :
    a.2.1 < b.1 ∧ a.2.2.1 < b.2.2.2 ∧ b.2.2.1 < a.2.2.2 := by
  obtain ⟨e₁, e₂, a₁, b₁, a₂, b₂⟩ := h
  obtain ⟨h₁, h₂⟩ := hB
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end Internal

/-- An injective edge-preserving map into a weak rectangle visibility graph pulls back a layout. -/
theorem IsWeakRectangleVisibilityGraph.comap {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : V → W) (hf : Function.Injective f)
    (hadj : ∀ u v, G.Adj u v → H.Adj (f u) (f v)) (hH : IsWeakRectangleVisibilityGraph H) :
    IsWeakRectangleVisibilityGraph G := by
  obtain ⟨R, hR, hb⟩ := hH
  refine ⟨R ∘ f, ⟨fun v => hR.1 (f v), fun u v huv => hR.2 (f u) (f v) (hf.ne huv)⟩,
    fun u v huv => ?_⟩
  obtain ⟨B, hB, hside, hav⟩ := hb (f u) (f v) (hadj u v huv)
  exact ⟨B, hB, hside, fun w => hav (f w)⟩

/-- Bands of visibility are symmetric in their two rectangles. -/
theorem IsBandOfVisibility.symm {V : Type*} {R : V → Rect} {u v : V} {B : Rect}
    (h : IsBandOfVisibility R u v B) : IsBandOfVisibility R v u B := by
  obtain ⟨hB, ⟨k, ⟨j₁, h₁⟩, ⟨j₂, h₂⟩⟩, hav⟩ := h
  refine ⟨hB, ⟨oppositeSide k, ⟨j₂, h₂⟩, ⟨j₁, ?_⟩⟩, hav⟩
  fin_cases k <;> exact h₁

end MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition
