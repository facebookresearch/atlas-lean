/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.CrossingTrapezoidalMap
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Shape of a face in the crossing-segment trapezoidal map

Let `S` be a finite set of segments in general position in the closed unit square. Every face of
`trapezoidalMap S` is a trapezoid, possibly a triangle.

## Main results

* `face_hasTrapezoidalBounds_of_meetKind`: every face `F` of `trapezoidalMap S` satisfies
  `HasTrapezoidalBounds S F` if each segment of `S` starts strictly to the left of its end and
  lies in the closed unit square, and two distinct segments meet in at most one point, which is
  an endpoint of both or has abscissa strictly between the endpoint abscissas of each.
* `face_hasTrapezoidalBounds`: the same for `S` in general position (`InGeneralPosition S`),
  which also asks that no three segments share a point and that distinct events have distinct
  abscissas.

## Proof outline

The supports are the input segments and the two horizontal sides of the square. Call an abscissa
clear for two supports `b` and `t` if both are active there away from their endpoints, `b` is
below `t`, and no other support reaches the closed gap between them. At a clear abscissa no event
lies in the closed gap, so the open strip between `b` and `t` is free. Every free point lies in
such a strip: take the highest support active below it and the lowest one active above it,
preferring a side of the square on a tie. Strips of distinct pairs are disjoint and open, so a
face is the strip over a connected component $(l, r)$ of the clear abscissas. The two heights are
affine and differ inside, so they agree at most at one of $l$ and $r$.

## Implementation notes

The clear gaps and strips adapt the private argument of
`CSLibExt.Algorithms.Lean.Geometry.TrapezoidalMap`, which treats segments that do not cross.
There, distinct supports never have the same height inside a span; with crossings that fails, and
the events at a clear abscissa take its place.

An input segment may lie on a horizontal side of the square. It has the height of that side, so
it does not count as reaching a gap bounded by that side. Two such segments on the same side
share no interior abscissa, since distinct input segments meet at most once.

## References

* [ETH Zürich, *Computational Geometry* (§10.1, Definition 10.1 and the remarks after it,
  p. 100)][ethz2013cg]
-/

namespace Cslib.Algorithms.Lean.Geometry.CrossingTrapezoidalMap

open Set

local notation "Pt" => ℝ × ℝ
local notation "Seg" => Pt × Pt
local notation "seg[" s "]" => segment ℝ (s : Seg).1 s.2
local notation "Y[" s "]" => lineY (s : Seg).1 s.2
local notation "span[" s "]" => Icc (s : Seg).1.1 s.2.1
local notation "span°[" s "]" => Ioo (s : Seg).1.1 s.2.1

/-- The four conditions of `InGeneralPosition` that the proof uses: it needs neither that no three
segments share a point nor that distinct events have distinct abscissas. -/
private structure WeakGeneralPosition (S : Finset Seg) : Prop where
  ordered : ∀ s ∈ S, s.1.1 < s.2.1
  inside : ∀ s ∈ S, seg[s] ⊆ Icc 0 1 ×ˢ Icc 0 1
  uniqueMeet : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (seg[s] ∩ seg[t]).Subsingleton
  meetKind : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ p ∈ seg[s] ∩ seg[t],
    ((p = s.1 ∨ p = s.2) ∧ (p = t.1 ∨ p = t.2)) ∨
    (s.1.1 < p.1 ∧ p.1 < s.2.1 ∧ t.1.1 < p.1 ∧ p.1 < t.2.1)

private abbrev bottomSide : Seg := ((0, 0), (1, 0))
private abbrev topSide : Seg := ((0, 1), (1, 1))

/-- The input segments together with the two horizontal sides of the unit square. -/
private noncomputable def supports (S : Finset Seg) : Finset Seg := by
  classical
  exact insert bottomSide (insert topSide S)

private theorem mem_supports {S : Finset Seg} {s : Seg} :
    s ∈ supports S ↔ s = bottomSide ∨ s = topSide ∨ s ∈ S := by
  classical
  simp [supports]

private theorem mem_supports_set {S : Finset Seg} {s : Seg} (hs : s ∈ supports S) :
    s ∈ (S : Set Seg) ∪ {((0, 0), (1, 0)), ((0, 1), (1, 1))} := by
  rcases mem_supports.mp hs with rfl | rfl | h
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl h

private theorem bottom_height (x : ℝ) : Y[bottomSide] x = 0 := by simp [lineY]

private theorem top_height (x : ℝ) : Y[topSide] x = 1 := by simp [lineY]

private theorem support_ordered {S : Finset Seg} (hS : WeakGeneralPosition S) {s : Seg}
    (hs : s ∈ supports S) : s.1.1 < s.2.1 := by
  rcases mem_supports.mp hs with rfl | rfl | hs
  · exact zero_lt_one
  · exact zero_lt_one
  · exact hS.ordered s hs

private theorem vertical_point_mem {S : Finset Seg} (hS : WeakGeneralPosition S) {s : Seg}
    (hs : s ∈ supports S) {x : ℝ} (hx : x ∈ span[s]) : (x, Y[s] x) ∈ seg[s] :=
  (mem_segment_iff_lineY (support_ordered hS hs)).2 ⟨hx.1, hx.2, rfl⟩

private theorem endpoint_height {S : Finset Seg} (hS : WeakGeneralPosition S) {s : Seg}
    (hs : s ∈ S) {e : Pt} (he : e = s.1 ∨ e = s.2) : e.2 = Y[s] e.1 := by
  refine ((mem_segment_iff_lineY (hS.ordered s hs)).1 ?_).2.2
  rcases he with rfl | rfl
  · exact left_mem_segment ℝ _ _
  · exact right_mem_segment ℝ _ _

private theorem endpoint_heights_mem {S : Finset Seg} (hS : WeakGeneralPosition S) {s : Seg}
    (hs : s ∈ S) : s.1.2 ∈ Icc (0 : ℝ) 1 ∧ s.2.2 ∈ Icc (0 : ℝ) 1 :=
  ⟨(hS.inside s hs (left_mem_segment ℝ _ _)).2, (hS.inside s hs (right_mem_segment ℝ _ _)).2⟩

private theorem support_height_mem {S : Finset Seg} (hS : WeakGeneralPosition S) {s : Seg}
    (hs : s ∈ supports S) {x : ℝ} (hx : x ∈ span[s]) : Y[s] x ∈ Icc (0 : ℝ) 1 := by
  rcases mem_supports.mp hs with rfl | rfl | hs'
  · rw [bottom_height]
    exact ⟨le_rfl, zero_le_one⟩
  · rw [top_height]
    exact ⟨zero_le_one, le_rfl⟩
  · exact (hS.inside s hs' (vertical_point_mem hS hs hx)).2

/-- A segment with both endpoints weakly on one side of the line `y = c` that meets this line
at an interior abscissa lies on it. -/
private theorem endpoints_eq_of_lineY_eq {s : Seg} {x c : ℝ} (hx : x ∈ span°[s])
    (h : Y[s] x = c) (hc : (c ≤ s.1.2 ∧ c ≤ s.2.2) ∨ (s.1.2 ≤ c ∧ s.2.2 ≤ c)) :
    s.1.2 = c ∧ s.2.2 = c := by
  have hd : s.2.1 - s.1.1 ≠ 0 := (sub_pos.mpr (hx.1.trans hx.2)).ne'
  have ha := sub_pos.mpr hx.2
  have hb := sub_pos.mpr hx.1
  have e : (s.1.2 - c) * (s.2.1 - x) + (s.2.2 - c) * (x - s.1.1) = 0 := by
    rw [← h]
    simp only [lineY]
    field_simp
    ring
  rcases hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> constructor <;>
    nlinarith [mul_nonneg (sub_nonneg.2 h₁) ha.le, mul_nonneg (sub_nonneg.2 h₂) hb.le]

private theorem flat_bottom {S : Finset Seg} (hS : WeakGeneralPosition S) {s : Seg} (hs : s ∈ S)
    {x : ℝ} (hx : x ∈ span°[s]) (h : Y[s] x = 0) : s.1.2 = 0 ∧ s.2.2 = 0 :=
  endpoints_eq_of_lineY_eq hx h
    (Or.inl ⟨(endpoint_heights_mem hS hs).1.1, (endpoint_heights_mem hS hs).2.1⟩)

private theorem flat_top {S : Finset Seg} (hS : WeakGeneralPosition S) {s : Seg} (hs : s ∈ S)
    {x : ℝ} (hx : x ∈ span°[s]) (h : Y[s] x = 1) : s.1.2 = 1 ∧ s.2.2 = 1 :=
  endpoints_eq_of_lineY_eq hx h
    (Or.inr ⟨(endpoint_heights_mem hS hs).1.2, (endpoint_heights_mem hS hs).2.2⟩)

/-- Two distinct input segments on a common horizontal line share no interior abscissa. -/
private theorem not_flat_overlap {S : Finset Seg} (hS : WeakGeneralPosition S) {w v : Seg}
    (hw : w ∈ S) (hv : v ∈ S) (hwv : w ≠ v) {c x : ℝ} (hwc : w.1.2 = c ∧ w.2.2 = c)
    (hvc : v.1.2 = c ∧ v.2.2 = c) (hxw : x ∈ span°[w]) (hxv : x ∈ span°[v]) : False := by
  have hmem (z : ℝ) (hzw : z ∈ span[w]) (hzv : z ∈ span[v]) : (z, c) ∈ seg[w] ∩ seg[v] :=
    ⟨(mem_segment_iff_lineY (hS.ordered w hw)).2 ⟨hzw.1, hzw.2, by simp [lineY, hwc.1, hwc.2]⟩,
      (mem_segment_iff_lineY (hS.ordered v hv)).2 ⟨hzv.1, hzv.2, by simp [lineY, hvc.1, hvc.2]⟩⟩
  have hm : max w.1.1 v.1.1 < x := max_lt hxw.1 hxv.1
  have hz := hS.uniqueMeet w hw v hv hwv
    (hmem x (Ioo_subset_Icc_self hxw) (Ioo_subset_Icc_self hxv))
    (hmem ((max w.1.1 v.1.1 + x) / 2)
      ⟨by linarith [le_max_left w.1.1 v.1.1], by linarith [hxw.2]⟩
      ⟨by linarith [le_max_right w.1.1 v.1.1], by linarith [hxv.2]⟩)
  have hx := congrArg Prod.fst hz
  simp only at hx
  linarith

/-- An input segment lying on a horizontal side of the square meets no other input segment at a
point over one of its interior abscissas. -/
private theorem flat_meet_false {S : Finset Seg} (hS : WeakGeneralPosition S) {w v : Seg}
    (hw : w ∈ S) (hv : v ∈ S) (hwv : w ≠ v) {c : ℝ} (hc : c = 0 ∨ c = 1)
    (hwc : w.1.2 = c ∧ w.2.2 = c) {z : Pt} (hzw : z.1 ∈ span°[w]) (hzc : z.2 = c)
    (hzv : z ∈ seg[v]) : False := by
  have hzw' : z ∈ seg[w] := (mem_segment_iff_lineY (hS.ordered w hw)).2
    ⟨hzw.1.le, hzw.2.le, by simp [lineY, hwc.1, hwc.2, hzc]⟩
  rcases hS.meetKind w hw v hv hwv z ⟨hzw', hzv⟩ with ⟨h | h, -⟩ | ⟨-, -, h₁, h₂⟩
  · exact hzw.1.ne' (congrArg Prod.fst h)
  · exact hzw.2.ne (congrArg Prod.fst h)
  · obtain ⟨-, -, hy⟩ := (mem_segment_iff_lineY (hS.ordered v hv)).1 hzv
    have hvc : v.1.2 = c ∧ v.2.2 = c := by
      rcases hc with rfl | rfl
      · exact flat_bottom hS hv ⟨h₁, h₂⟩ (hy.symm.trans hzc)
      · exact flat_top hS hv ⟨h₁, h₂⟩ (hy.symm.trans hzc)
    exact not_flat_overlap hS hw hv hwv hwc hvc hzw ⟨h₁, h₂⟩

private theorem continuous_lineHeight (s : Seg) : Continuous Y[s] := by
  unfold lineY
  fun_prop

/-- Abscissas where `b` and `t` span an open gap that no other support reaches, even at its
rims, except an input segment lying on the side of the square that bounds the gap. -/
private def clearGap (S : Finset Seg) (b t : Seg) : Set ℝ :=
  {x | x ∈ Ioo 0 1 ∧ x ∈ span°[b] ∧ x ∈ span°[t] ∧ Y[b] x < Y[t] x ∧
    ∀ s ∈ supports S, s ≠ b → s ≠ t →
      x < s.1.1 ∨ s.2.1 < x ∨ Y[s] x < Y[b] x ∨ Y[t] x < Y[s] x ∨
        ((b = bottomSide ∧ s.1.2 = 0 ∧ s.2.2 = 0 ∨ t = topSide ∧ s.1.2 = 1 ∧ s.2.2 = 1) ∧
          x ∈ span°[s])}

private theorem isOpen_clearGap (S : Finset Seg) (b t : Seg) : IsOpen (clearGap S b t) := by
  classical
  have ho : IsOpen (⋂ s ∈ (supports S).filter (fun s ↦ s ≠ b ∧ s ≠ t),
      (Iio s.1.1 ∪ Ioi s.2.1 ∪ {x | Y[s] x < Y[b] x} ∪ {x | Y[t] x < Y[s] x} ∪
        ({_x | b = bottomSide ∧ s.1.2 = 0 ∧ s.2.2 = 0 ∨ t = topSide ∧ s.1.2 = 1 ∧ s.2.2 = 1} ∩
          span°[s]))) := by
    apply isOpen_biInter_finset
    intro s _
    exact (((isOpen_Iio.union isOpen_Ioi).union
      (isOpen_lt (continuous_lineHeight s) (continuous_lineHeight b))).union
      (isOpen_lt (continuous_lineHeight t) (continuous_lineHeight s))).union
      (isOpen_const.inter isOpen_Ioo)
  convert (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).inter
    ((isOpen_Ioo (a := b.1.1) (b := b.2.1)).inter ((isOpen_Ioo (a := t.1.1) (b := t.2.1)).inter
      ((isOpen_lt (continuous_lineHeight b) (continuous_lineHeight t)).inter ho))) using 1
  ext x
  simp only [clearGap, mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_filter, mem_union,
    mem_Iio, mem_Ioi, or_assoc, and_imp]

/-- A support other than `b` and `t` that is active at a clear abscissa lies strictly below `b`
or strictly above `t` there, or has the height of `b` if `b` is the bottom side of the square, or
of `t` if `t` is its top side. -/
private theorem clearGap_height {S : Finset Seg} {b t s : Seg} {x : ℝ}
    (hx : x ∈ clearGap S b t) (hs : s ∈ supports S) (hsb : s ≠ b) (hst : s ≠ t)
    (hact : x ∈ span[s]) :
    Y[s] x < Y[b] x ∨ Y[t] x < Y[s] x ∨ (b = bottomSide ∧ Y[s] x = Y[b] x) ∨
      (t = topSide ∧ Y[s] x = Y[t] x) := by
  rcases hx.2.2.2.2 s hs hsb hst with h | h | h | h | ⟨⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩, -⟩
  · exact (h.not_ge hact.1).elim
  · exact (h.not_ge hact.2).elim
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp [lineY, h₁, h₂]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, by simp [lineY, h₁, h₂]⟩))

private def strip (J : Set ℝ) (b t : Seg) : Set Pt :=
  {p | p.1 ∈ J ∧ p.2 ∈ Ioo (Y[b] p.1) (Y[t] p.1)}

private theorem isOpen_strip {J : Set ℝ} (hJ : IsOpen J) (b t : Seg) : IsOpen (strip J b t) :=
  (hJ.preimage continuous_fst).inter <|
    (isOpen_lt ((continuous_lineHeight b).comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd ((continuous_lineHeight t).comp continuous_fst))

-- No event at a clear abscissa lies in the closed gap, so no wall crosses the open strip.
private theorem strip_subset_free {S : Finset Seg} (hS : WeakGeneralPosition S) {b t : Seg}
    (hb : b ∈ supports S) (ht : t ∈ supports S) :
    strip (clearGap S b t) b t ⊆ freeRegion S := by
  intro p ⟨hgap, hl, hu⟩
  obtain ⟨hx, hbx, htx, hbt, hclear⟩ := id hgap
  have hbl := support_height_mem hS hb (Ioo_subset_Icc_self hbx)
  have htl := support_height_mem hS ht (Ioo_subset_Icc_self htx)
  have hn (s : Seg) (hs : s ∈ supports S) (hact : p.1 ∈ span[s]) :
      Y[s] p.1 ≤ Y[b] p.1 ∨ Y[t] p.1 ≤ Y[s] p.1 := by
    by_cases hsb : s = b
    · subst hsb
      exact Or.inl le_rfl
    by_cases hst : s = t
    · subst hst
      exact Or.inr le_rfl
    rcases clearGap_height hgap hs hsb hst hact with h | h | h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
    · exact Or.inl h.2.le
    · exact Or.inr h.2.ge
  refine ⟨⟨hx, hbl.1.trans_lt hl, hu.trans_le htl.2⟩, ?_⟩
  rintro (hst | hw)
  · obtain ⟨s, hs, hps⟩ := mem_iUnion₂.1 hst
    obtain ⟨ha, hz, heq⟩ := (mem_segment_iff_lineY (hS.ordered s hs)).1 hps
    rcases hn s (mem_supports.2 (Or.inr (Or.inr hs))) ⟨ha, hz⟩ with h | h <;> linarith
  obtain ⟨e, he, -, hxe, hno⟩ := mem_iUnion₂.1 hw
  have hout : e.2 < Y[b] p.1 ∨ Y[t] p.1 < e.2 := by
    by_contra! hin
    obtain ⟨hin₁, hin₂⟩ := hin
    rcases mem_events_iff.1 he with ⟨s, hs, hes⟩ | ⟨s, hs, u, hu, hsu, hes, heu⟩
    · have hord := hS.ordered s hs
      have hey : e.2 = Y[s] p.1 := by
        rw [← hxe]
        exact endpoint_height hS hs hes
      have hend : p.1 = s.1.1 ∨ p.1 = s.2.1 := by
        rcases hes with rfl | rfl
        · exact Or.inl hxe.symm
        · exact Or.inr hxe.symm
      have hact : p.1 ∈ span[s] := by
        rcases hend with h | h <;> rw [h]
        · exact ⟨le_rfl, hord.le⟩
        · exact ⟨hord.le, le_rfl⟩
      have hns : p.1 ∉ span°[s] := by
        rintro ⟨h₁, h₂⟩
        rcases hend with h | h <;> linarith
      have hsb : s ≠ b := fun h ↦ hns (by rw [h]; exact hbx)
      have hst : s ≠ t := fun h ↦ hns (by rw [h]; exact htx)
      rcases hclear s (mem_supports.2 (Or.inr (Or.inr hs))) hsb hst with h | h | h | h | ⟨-, h⟩
      · exact h.not_ge hact.1
      · exact h.not_ge hact.2
      · linarith
      · linarith
      · exact hns h
    · have hsY : e.2 = Y[s] p.1 := by
        rw [← hxe]
        exact ((mem_segment_iff_lineY (hS.ordered s hs)).1 hes).2.2
      have huY : e.2 = Y[u] p.1 := by
        rw [← hxe]
        exact ((mem_segment_iff_lineY (hS.ordered u hu)).1 heu).2.2
      have key (w : Seg) (hw : w ∈ S) (v : Seg) (hv : v ∈ S) (hwv : w ≠ v) (hew : e ∈ seg[w])
          (hev : e ∈ seg[v]) (hwb : w ≠ b) (hwt : w ≠ t) : False := by
        obtain ⟨hw₁, hw₂, hwY⟩ := (mem_segment_iff_lineY (hS.ordered w hw)).1 hew
        rw [hxe] at hw₁ hw₂ hwY
        have hspan' (h : p.1 ∈ span°[w]) : e.1 ∈ span°[w] := by
          rw [hxe]
          exact h
        rcases hclear w (mem_supports.2 (Or.inr (Or.inr hw))) hwb hwt with
          h | h | h | h | ⟨⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩, hspan⟩
        · exact h.not_ge hw₁
        · exact h.not_ge hw₂
        · linarith
        · linarith
        · exact flat_meet_false hS hw hv hwv (Or.inl rfl) ⟨h₁, h₂⟩ (hspan' hspan)
            (by rw [hwY]; simp [lineY, h₁, h₂]) hev
        · exact flat_meet_false hS hw hv hwv (Or.inr rfl) ⟨h₁, h₂⟩ (hspan' hspan)
            (by rw [hwY]; simp [lineY, h₁, h₂]) hev
      by_cases hsb : s = b
      · refine key u hu s hs (Ne.symm hsu) heu hes (fun h ↦ hsu (hsb.trans h.symm)) fun h ↦ ?_
        have : Y[b] p.1 = Y[t] p.1 := by rw [← hsb, ← h, ← hsY, ← huY]
        exact hbt.ne this
      by_cases hst : s = t
      · refine key u hu s hs (Ne.symm hsu) heu hes (fun h ↦ ?_) fun h ↦ hsu (hst.trans h.symm)
        have : Y[b] p.1 = Y[t] p.1 := by rw [← hst, ← h, ← hsY, ← huY]
        exact hbt.ne this
      exact key s hs u hu hsu hes heu hsb hst
  apply hno
  rcases hout with h | h
  · refine ⟨Y[b] p.1, ⟨min_lt_of_left_lt h, lt_max_of_lt_right hl⟩, ?_⟩
    rcases mem_supports.mp hb with rfl | rfl | hb'
    · exact Or.inr (Or.inr (Or.inl (bottom_height _)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (top_height _))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨b, hb', vertical_point_mem hS hb (Ioo_subset_Icc_self hbx)⟩)))
  · refine ⟨Y[t] p.1, ⟨min_lt_of_right_lt hu, lt_max_of_lt_left h⟩, ?_⟩
    rcases mem_supports.mp ht with rfl | rfl | ht'
    · exact Or.inr (Or.inr (Or.inl (bottom_height _)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (top_height _))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨t, ht', vertical_point_mem hS ht (Ioo_subset_Icc_self htx)⟩)))

-- At a free point take the highest active support below and the lowest one above, preferring a
-- side of the square on a tie.
private theorem free_in_strip {S : Finset Seg} (hS : WeakGeneralPosition S) {p : Pt}
    (hp : p ∈ freeRegion S) :
    ∃ b ∈ supports S, ∃ t ∈ supports S, p ∈ strip (clearGap S b t) b t := by
  classical
  obtain ⟨⟨hx, hy⟩, hfree⟩ := hp
  have hseg (s : Seg) (hs : s ∈ S) : p ∉ seg[s] :=
    fun h ↦ hfree (Or.inl (mem_iUnion₂.2 ⟨s, hs, h⟩))
  let below := (supports S).filter (fun s ↦ p.1 ∈ span[s] ∧ Y[s] p.1 < p.2)
  let above := (supports S).filter (fun s ↦ p.1 ∈ span[s] ∧ p.2 < Y[s] p.1)
  have hbot : bottomSide ∈ below := Finset.mem_filter.2 ⟨mem_supports.2 (Or.inl rfl),
    Ioo_subset_Icc_self hx, by rw [bottom_height]; exact hy.1⟩
  have htop : topSide ∈ above := Finset.mem_filter.2 ⟨mem_supports.2 (Or.inr (Or.inl rfl)),
    Ioo_subset_Icc_self hx, by rw [top_height]; exact hy.2⟩
  obtain ⟨b₀, hb₀, hmax₀⟩ := below.exists_max_image (fun s ↦ Y[s] p.1) ⟨_, hbot⟩
  obtain ⟨t₀, ht₀, hmin₀⟩ := above.exists_min_image (fun s ↦ Y[s] p.1) ⟨_, htop⟩
  obtain ⟨b, hb, hmax, hbbot⟩ : ∃ b ∈ below, (∀ s ∈ below, Y[s] p.1 ≤ Y[b] p.1) ∧
      (Y[b] p.1 = 0 → b = bottomSide) := by
    by_cases h0 : Y[b₀] p.1 = 0
    · exact ⟨bottomSide, hbot, fun s hs ↦ (hmax₀ s hs).trans
        (h0.trans (bottom_height _).symm).le, fun _ ↦ rfl⟩
    · exact ⟨b₀, hb₀, hmax₀, fun h ↦ (h0 h).elim⟩
  obtain ⟨t, ht, hmin, httop⟩ : ∃ t ∈ above, (∀ s ∈ above, Y[t] p.1 ≤ Y[s] p.1) ∧
      (Y[t] p.1 = 1 → t = topSide) := by
    by_cases h1 : Y[t₀] p.1 = 1
    · exact ⟨topSide, htop, fun s hs ↦ ((top_height _).trans h1.symm).le.trans
        (hmin₀ s hs), fun _ ↦ rfl⟩
    · exact ⟨t₀, ht₀, hmin₀, fun h ↦ (h1 h).elim⟩
  obtain ⟨hbs, hbx, hby⟩ := Finset.mem_filter.mp hb
  obtain ⟨hts, htx, hty⟩ := Finset.mem_filter.mp ht
  have hnone (s : Seg) (hs : s ∈ supports S) (ha : p.1 ∈ span[s]) :
      Y[s] p.1 ≤ Y[b] p.1 ∨ Y[t] p.1 ≤ Y[s] p.1 := by
    rcases lt_trichotomy (Y[s] p.1) p.2 with h | h | h
    · exact Or.inl (hmax s (Finset.mem_filter.mpr ⟨hs, ha, h⟩))
    · rcases mem_supports.mp hs with rfl | rfl | hs'
      · rw [bottom_height] at h
        exact (hy.1.ne h).elim
      · rw [top_height] at h
        exact (hy.2.ne h.symm).elim
      · exact (hseg s hs' ((mem_segment_iff_lineY (hS.ordered s hs')).2
          ⟨ha.1, ha.2, h.symm⟩)).elim
    · exact Or.inr (hmin s (Finset.mem_filter.mpr ⟨hs, ha, h⟩))
  have hbl := support_height_mem hS hbs hbx
  have htl := support_height_mem hS hts htx
  have no_event (e : Pt) (he : e ∈ events S) (heq : e.1 = p.1) :
      e.2 ∉ Icc (Y[b] p.1) (Y[t] p.1) := by
    intro hey
    refine hfree (Or.inr (mem_iUnion₂.2 ⟨e, he, ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy⟩,
      heq, ?_⟩))
    rintro ⟨y, hy', hblock⟩
    have hyLt : y < Y[t] p.1 := hy'.2.trans_le (max_le hey.2 hty.le)
    have hyGt : Y[b] p.1 < y := (le_min hey.1 hby.le).trans_lt hy'.1
    rcases hblock with h | h | h | h | ⟨s, hs, hsy⟩
    · exact hx.1.ne' h
    · exact hx.2.ne h
    · linarith [hbl.1]
    · linarith [htl.2]
    · obtain ⟨h₁, h₂, hyEq⟩ := (mem_segment_iff_lineY (hS.ordered s hs)).1 hsy
      rcases hnone s (mem_supports.2 (Or.inr (Or.inr hs))) ⟨h₁, h₂⟩ with h | h <;>
        simp only at hyEq <;> linarith
  have hbt : Y[b] p.1 < Y[t] p.1 := hby.trans hty
  have endpoint_free (s : Seg) (hs : s ∈ S) (ha : p.1 ∈ span[s])
      (hin : Y[s] p.1 ∈ Icc (Y[b] p.1) (Y[t] p.1)) : p.1 ∈ span°[s] := by
    refine ⟨ha.1.lt_of_ne fun h ↦ ?_, ha.2.lt_of_ne fun h ↦ ?_⟩
    · exact no_event s.1 (mem_events_iff.2 (Or.inl ⟨s, hs, Or.inl rfl⟩)) h
        (by rwa [endpoint_height hS hs (Or.inl rfl), h])
    · exact no_event s.2 (mem_events_iff.2 (Or.inl ⟨s, hs, Or.inr rfl⟩)) h.symm
        (by rwa [endpoint_height hS hs (Or.inr rfl), ← h])
  have hbx' : p.1 ∈ span°[b] := by
    rcases mem_supports.mp hbs with rfl | rfl | hb'
    · exact hx
    · rw [top_height] at hby
      linarith [hy.2]
    · exact endpoint_free b hb' hbx ⟨le_rfl, hbt.le⟩
  have htx' : p.1 ∈ span°[t] := by
    rcases mem_supports.mp hts with rfl | rfl | ht'
    · rw [bottom_height] at hty
      linarith [hy.1]
    · exact hx
    · exact endpoint_free t ht' htx ⟨hbt.le, le_rfl⟩
  refine ⟨b, hbs, t, hts, ⟨hx, hbx', htx', hbt, fun s hs hsb hst ↦ ?_⟩, hby, hty⟩
  by_cases h₁ : p.1 < s.1.1
  · exact Or.inl h₁
  by_cases h₂ : s.2.1 < p.1
  · exact Or.inr (Or.inl h₂)
  have ha : p.1 ∈ span[s] := ⟨le_of_not_gt h₁, le_of_not_gt h₂⟩
  rcases hnone s hs ha with h | h
  · rcases h.lt_or_eq with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    have hin : Y[s] p.1 ∈ Icc (Y[b] p.1) (Y[t] p.1) := ⟨h.ge, h.le.trans hbt.le⟩
    rcases mem_supports.mp hs with rfl | rfl | hs'
    · exact absurd (hbbot (h.symm.trans (bottom_height _))).symm hsb
    · rw [top_height] at h
      linarith [hy.2]
    rcases mem_supports.mp hbs with rfl | rfl | hb'
    · have hsx := endpoint_free s hs' ha hin
      exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨Or.inl ⟨rfl, flat_bottom hS hs' hsx (h.trans (bottom_height _))⟩, hsx⟩)))
    · rw [top_height] at hby
      linarith [hy.2]
    · have hev : (p.1, Y[b] p.1) ∈ events S := mem_events_iff.2 (Or.inr ⟨s, hs', b, hb', hsb,
        by rw [← h]; exact vertical_point_mem hS hs ha, vertical_point_mem hS hbs hbx⟩)
      exact (no_event _ hev rfl ⟨le_rfl, hbt.le⟩).elim
  · rcases h.lt_or_eq with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    have hin : Y[s] p.1 ∈ Icc (Y[b] p.1) (Y[t] p.1) := ⟨hbt.le.trans h.le, h.ge⟩
    rcases mem_supports.mp hs with rfl | rfl | hs'
    · rw [bottom_height] at h
      linarith [hy.1]
    · exact absurd (httop (h.trans (top_height _))).symm hst
    rcases mem_supports.mp hts with rfl | rfl | ht'
    · rw [bottom_height] at hty
      linarith [hy.1]
    · have hsx := endpoint_free s hs' ha hin
      exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨Or.inr ⟨rfl, flat_top hS hs' hsx (h.symm.trans (top_height _))⟩, hsx⟩)))
    · have hev : (p.1, Y[t] p.1) ∈ events S := mem_events_iff.2 (Or.inr ⟨s, hs', t, ht', hst,
        by rw [h]; exact vertical_point_mem hS hs ha, vertical_point_mem hS hts htx⟩)
      exact (no_event _ hev rfl ⟨hbt.le, le_rfl⟩).elim

private theorem strip_unique {S : Finset Seg} {p : Pt} {b t b' t' : Seg}
    (hb : b ∈ supports S) (ht : t ∈ supports S) (hb' : b' ∈ supports S) (ht' : t' ∈ supports S)
    (hp : p ∈ strip (clearGap S b t) b t) (hp' : p ∈ strip (clearGap S b' t') b' t') :
    b = b' ∧ t = t' := by
  obtain ⟨hg, hbl, htl⟩ := hp
  obtain ⟨hg', hbl', htl'⟩ := hp'
  have hbne : b ≠ t' := fun he ↦ (hbl.trans htl').ne (congrArg (fun s : Seg ↦ Y[s] p.1) he)
  have htne : t ≠ b' := fun he ↦ (hbl'.trans htl).ne' (congrArg (fun s : Seg ↦ Y[s] p.1) he)
  constructor
  · by_contra hn
    rcases clearGap_height hg hb' (Ne.symm hn) htne.symm (Ioo_subset_Icc_self hg'.2.1) with
      h | h | ⟨h₀, h⟩ | ⟨-, h⟩ <;>
    rcases clearGap_height hg' hb hn hbne (Ioo_subset_Icc_self hg.2.1) with
      k | k | ⟨k₀, k⟩ | ⟨-, k⟩ <;>
    first | linarith | exact hn (h₀.trans k₀.symm)
  · by_contra hn
    rcases clearGap_height hg ht' hbne.symm (Ne.symm hn) (Ioo_subset_Icc_self hg'.2.2.1) with
      h | h | ⟨-, h⟩ | ⟨h₀, h⟩ <;>
    rcases clearGap_height hg' ht htne hn (Ioo_subset_Icc_self hg.2.2.1) with
      k | k | ⟨-, k⟩ | ⟨k₀, k⟩ <;>
    first | linarith | exact hn (h₀.trans k₀.symm)

-- The gap supports are constant on a component, since the open strips are disjoint.
private theorem component_subset_strip {S : Finset Seg} (hS : WeakGeneralPosition S) {p : Pt}
    {b t : Seg} (hb : b ∈ supports S) (ht : t ∈ supports S)
    (hp : p ∈ strip (clearGap S b t) b t) :
    connectedComponentIn (freeRegion S) p ⊆ strip (clearGap S b t) b t := by
  let U := strip (clearGap S b t) b t
  let V := ⋃ (u ∈ supports S) (v ∈ supports S) (_ : ¬ (u = b ∧ v = t)),
    strip (clearGap S u v) u v
  have hU : IsOpen U := isOpen_strip (isOpen_clearGap S b t) b t
  have hV : IsOpen V :=
    isOpen_iUnion fun u ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun v ↦ isOpen_iUnion fun _ ↦
      isOpen_iUnion fun _ ↦ isOpen_strip (isOpen_clearGap S u v) u v
  have hd : Disjoint U V := by
    refine disjoint_left.2 fun q hq hv ↦ ?_
    simp only [V, mem_iUnion] at hv
    obtain ⟨u, hu, v, hv, hne, hq'⟩ := hv
    exact hne (strip_unique hu hv hb ht hq' hq)
  have hc : freeRegion S ⊆ U ∪ V := by
    intro q hq
    obtain ⟨u, hu, v, hv, hq'⟩ := free_in_strip hS hq
    by_cases he : u = b ∧ v = t
    · obtain ⟨rfl, rfl⟩ := he
      exact Or.inl hq'
    · exact Or.inr (by simpa only [V, mem_iUnion] using ⟨u, hu, v, hv, he, hq'⟩)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hd
    ((connectedComponentIn_subset _ _).trans hc) ⟨p, mem_connectedComponentIn
      (strip_subset_free hS hb ht hp), hp⟩

-- Over a connected set of clear abscissas the strip is connected: it is the continuous image
-- of the product with the open unit interval by vertical interpolation.
private theorem isPreconnected_strip {J : Set ℝ} {b t : Seg} (hJ : IsPreconnected J)
    (hgap : ∀ x ∈ J, Y[b] x < Y[t] x) : IsPreconnected (strip J b t) := by
  let f : Pt → Pt := fun q ↦ (q.1, Y[b] q.1 + q.2 * (Y[t] q.1 - Y[b] q.1))
  have hfb := (continuous_lineHeight b).comp (continuous_fst : Continuous (Prod.fst : Pt → ℝ))
  have hft := (continuous_lineHeight t).comp (continuous_fst : Continuous (Prod.fst : Pt → ℝ))
  have hf : Continuous f := continuous_fst.prodMk (hfb.add (continuous_snd.mul (hft.sub hfb)))
  have heq : f '' (J ×ˢ Ioo (0 : ℝ) 1) = strip J b t := by
    ext q
    constructor
    · rintro ⟨p, ⟨hp, ha, hb'⟩, rfl⟩
      have hd := sub_pos.mpr (hgap p.1 hp)
      exact ⟨hp, by dsimp [f]; nlinarith [mul_pos ha hd],
        by dsimp [f]; nlinarith [mul_pos (sub_pos.mpr hb') hd]⟩
    · rintro ⟨hq, h₁, h₂⟩
      have hd := sub_pos.mpr (hgap q.1 hq)
      refine ⟨(q.1, (q.2 - Y[b] q.1) / (Y[t] q.1 - Y[b] q.1)),
        ⟨hq, div_pos (sub_pos.mpr h₁) hd, (div_lt_one hd).2 (by linarith)⟩, Prod.ext rfl ?_⟩
      dsimp [f]
      rw [div_mul_cancel₀ _ hd.ne']
      ring
  rw [← heq]
  exact (hJ.prod isPreconnected_Ioo).image _ hf.continuousOn

private theorem component_eq_strip {S : Finset Seg} (hS : WeakGeneralPosition S) {p : Pt}
    {b t : Seg} (hb : b ∈ supports S) (ht : t ∈ supports S)
    (hp : p ∈ strip (clearGap S b t) b t) :
    connectedComponentIn (freeRegion S) p =
      strip (connectedComponentIn (clearGap S b t) p.1) b t := by
  let C := connectedComponentIn (freeRegion S) p
  let J := connectedComponentIn (clearGap S b t) p.1
  have hC := component_subset_strip hS hb ht hp
  have hJ : J ⊆ clearGap S b t := connectedComponentIn_subset _ _
  refine Subset.antisymm (fun q hq ↦ ⟨?_, (hC hq).2⟩) ?_
  · have himage : IsPreconnected (Prod.fst '' C) :=
      isPreconnected_connectedComponentIn.image _ continuous_fst.continuousOn
    exact himage.subset_connectedComponentIn
      ⟨p, mem_connectedComponentIn (strip_subset_free hS hb ht hp), rfl⟩
      (by rintro _ ⟨z, hz, rfl⟩; exact (hC hz).1) ⟨q, hq, rfl⟩
  · exact (isPreconnected_strip isPreconnected_connectedComponentIn
      (fun x hx ↦ (hJ hx).2.2.2.1)).subset_connectedComponentIn
      ⟨mem_connectedComponentIn hp.1, hp.2⟩
      (fun q hq ↦ strip_subset_free hS hb ht ⟨hJ hq.1, hq.2⟩)

/-- Every abscissa in the closure of `clearGap S b t` lies in the closed spans of `b` and `t`,
and there `b` is not above `t`. -/
private theorem mem_closure_clearGap {S : Finset Seg} {b t : Seg} {x : ℝ}
    (hx : x ∈ closure (clearGap S b t)) : x ∈ span[b] ∧ x ∈ span[t] ∧ Y[b] x ≤ Y[t] x :=
  closure_minimal (s := clearGap S b t) (t := span[b] ∩ (span[t] ∩ {z | Y[b] z ≤ Y[t] z}))
    (fun _ hz ↦ ⟨Ioo_subset_Icc_self hz.2.1, Ioo_subset_Icc_self hz.2.2.1, hz.2.2.2.1.le⟩)
    (isClosed_Icc.inter (isClosed_Icc.inter
      (isClosed_le (continuous_lineHeight b) (continuous_lineHeight t)))) hx

private theorem component_has_bounds {S : Finset Seg} (hS : WeakGeneralPosition S) {p : Pt}
    (hp : p ∈ freeRegion S) :
    HasTrapezoidalBounds S (connectedComponentIn (freeRegion S) p) := by
  obtain ⟨b, hb, t, ht, hp'⟩ := free_in_strip hS hp
  let J := connectedComponentIn (clearGap S b t) p.1
  have pJ : p.1 ∈ J := mem_connectedComponentIn hp'.1
  have hJ : J ⊆ clearGap S b t := connectedComponentIn_subset _ _
  have hc : IsConnected J := isConnected_connectedComponentIn_iff.2 hp'.1
  have ho : IsOpen J := (isOpen_clearGap S b t).connectedComponentIn
  have hl : BddBelow J := ⟨0, fun _ hz ↦ (hJ hz).1.1.le⟩
  have hr : BddAbove J := ⟨1, fun _ hz ↦ (hJ hz).1.2.le⟩
  let l := sInf J
  let r := sSup J
  have heq : J = Ioo l r := by
    refine Subset.antisymm ?_ (hc.Ioo_csInf_csSup_subset hl hr)
    have hsub : J ⊆ Icc l r := fun z hz ↦ ⟨csInf_le hl hz, le_csSup hr hz⟩
    rw [← interior_Icc, ← ho.interior_eq]
    exact interior_mono hsub
  have hpx : p.1 ∈ Ioo l r := heq ▸ pJ
  have hlr := hpx.1.trans hpx.2
  have hclosed : Icc l r ⊆ closure J := by rw [heq, closure_Ioo hlr.ne]
  have hcl (x : ℝ) (hx : x ∈ Icc l r) := mem_closure_clearGap ((closure_mono hJ) (hclosed hx))
  have hpos : Y[b] l < Y[t] l ∨ Y[b] r < Y[t] r := by
    by_contra! hn
    have heL := le_antisymm (hcl l ⟨le_rfl, hlr.le⟩).2.2 hn.1
    have heR := le_antisymm (hcl r ⟨hlr.le, le_rfl⟩).2.2 hn.2
    have hm : (b.2.2 - b.1.2) / (b.2.1 - b.1.1) = (t.2.2 - t.1.2) / (t.2.1 - t.1.1) := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hlr.ne')
      rw [← lineY_sub, ← lineY_sub, heL, heR]
    have he : Y[b] p.1 - Y[b] l = Y[t] p.1 - Y[t] l := by rw [lineY_sub, lineY_sub, hm]
    rw [heL, sub_left_inj] at he
    exact (hp'.2.1.trans hp'.2.2).ne he
  refine ⟨b, mem_supports_set hb, t, mem_supports_set ht, l, r, Y[b], Y[t], hlr,
    fun x hx ↦ ⟨vertical_point_mem hS hb (hcl x hx).1, vertical_point_mem hS ht (hcl x hx).2.1,
      (hcl x hx).2.2⟩, hpos, ?_⟩
  rw [component_eq_strip hS hb ht hp', show connectedComponentIn (clearGap S b t) p.1 = J from rfl,
    heq]
  rfl

/-- **Shape of a face in the crossing-segment trapezoidal map, in weak general position.**
Let `S` be a finite set of segments in which each segment starts strictly to the left of its end
and lies in the closed unit square, two distinct segments meet in at most one point, and such a
point is an endpoint of both or has abscissa strictly between the endpoint abscissas of each.
Let `F` be a face of `trapezoidalMap S`. Then `HasTrapezoidalBounds S F`: for some $l<r$, the
face consists of the points $(x,y)$ with $l<x<r$ and $a(x)<y<b(x)$. On $[l,r]$ the lower and
upper graphs lie on two respective supports (input segments or horizontal sides of the unit
square), with $a(x)\le b(x)$. At least one endpoint gap is positive; the other may vanish,
allowing a triangle.

Three segments may share a point, and distinct events may share an abscissa. The source and
`InGeneralPosition S` exclude both; the case where they are allowed is derived here. The
support-function formulation of the face shape is a convention of this statement.

Source: [ETH Zürich, *Computational Geometry* (§10.1, Definition 10.1 and the remarks after it,
p. 100)][ethz2013cg]. -/
public theorem face_hasTrapezoidalBounds_of_meetKind {S : Finset ((ℝ × ℝ) × (ℝ × ℝ))}
    (hordered : ∀ s ∈ S, s.1.1 < s.2.1) (hinside : ∀ s ∈ S, seg[s] ⊆ Icc 0 1 ×ˢ Icc 0 1)
    (huniqueMeet : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (seg[s] ∩ seg[t]).Subsingleton)
    (hmeetKind : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ p ∈ seg[s] ∩ seg[t],
      ((p = s.1 ∨ p = s.2) ∧ (p = t.1 ∨ p = t.2)) ∨
      (s.1.1 < p.1 ∧ p.1 < s.2.1 ∧ t.1.1 < p.1 ∧ p.1 < t.2.1))
    {F : Set (ℝ × ℝ)} (hF : F ∈ (trapezoidalMap S).faces) :
    HasTrapezoidalBounds S F := by
  obtain ⟨p, hp, rfl⟩ := hF
  exact component_has_bounds ⟨hordered, hinside, huniqueMeet, hmeetKind⟩ hp

/-- **Shape of a face in the crossing-segment trapezoidal map.** Let `S` be a finite set of
segments in general position (`InGeneralPosition S`) and `F` a face of `trapezoidalMap S`.
Then `HasTrapezoidalBounds S F`: for some $l<r$, the face consists of the points $(x,y)$
with $l<x<r$ and $a(x)<y<b(x)$. On $[l,r]$ the lower and upper graphs lie on two respective
supports (input segments or horizontal sides of the unit square), with $a(x)\le b(x)$.
At least one endpoint gap is positive; the other may vanish, allowing a triangle.

Source: ETH Zürich, *Computational Geometry* (autumn 2013), Chapter 10, Definition 10.1
and the following paragraph, p. 100. The unit square and the support-function formulation
are the conventions of this statement. -/
public theorem face_hasTrapezoidalBounds {S : Finset ((ℝ × ℝ) × (ℝ × ℝ))}
    (hS : InGeneralPosition S) {F : Set (ℝ × ℝ)} (hF : F ∈ (trapezoidalMap S).faces) :
    HasTrapezoidalBounds S F :=
  face_hasTrapezoidalBounds_of_meetKind hS.ordered hS.inside hS.uniqueMeet hS.meetKind hF

end Cslib.Algorithms.Lean.Geometry.CrossingTrapezoidalMap
