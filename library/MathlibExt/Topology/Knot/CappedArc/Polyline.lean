/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.CappedArc.Arcs
import Mathlib.Order.Monotone.Union
import Mathlib.LinearAlgebra.AffineSpace.Ordered

/-!
# Three successive straight segments

A projection increasing along the segments incident to a parameter gives a
local strict projection there, uniformly for nearby choices of vertices.
-/

@[expose] public noncomputable section

namespace MathlibExt.Topology.Knot.CappedArc

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open Set Filter _root_.Topology
open scoped ContDiff
open AffineMap

/-- From `a` through `b` and `c` to `d`, with one third of the unit interval
assigned to each straight segment. -/
def poly (a b c d : R3) (t : ℝ) :=
  if t ≤ 1 / 3 then lineMap a b (3 * t)
  else if t ≤ 2 / 3 then lineMap b c (3 * t - 1) else lineMap c d (3 * t - 2)

namespace poly

variable (a b c d : R3) {t : ℝ}

/-- For vertices `a, b, c, d` and `t ≤ 1/3`, the polygonal path at `t` equals
`lineMap a b (3 * t)`. -/
theorem left (ht : t ≤ 1 / 3) : poly a b c d t = lineMap a b (3 * t) :=
  ite_eq_left ht

/-- For vertices `a, b, c, d` and `1/3 ≤ t ≤ 2/3`, the polygonal path follows the segment from
`b` to `c` at parameter `3 * t - 1`. -/
theorem middle (ht : t ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    poly a b c d t = lineMap b c (3 * t - 1) := by
  rcases ht.1.eq_or_lt with rfl | h
  · norm_num [poly]
  · rw [poly, ite_eq_right h.not_ge, ite_eq_left ht.2]

/-- For vertices `a, b, c, d` and `2/3 ≤ t`, the polygonal path at `t` equals
`lineMap c d (3 * t - 2)`. -/
theorem right (ht : 2 / 3 ≤ t) : poly a b c d t = lineMap c d (3 * t - 2) := by
  rcases ht.eq_or_lt with rfl | h
  · norm_num [poly]
  · rw [poly, ite_eq_right (show ¬ t ≤ 1 / 3 by linarith), ite_eq_right h.not_ge]

/-- The polygonal path through `a, b, c, d` takes the value `a` at time zero. -/
@[simp] theorem zero : poly a b c d 0 = a := by norm_num [poly]

/-- The polygonal path through `a, b, c, d` takes the value `d` at time one. -/
@[simp] theorem one : poly a b c d 1 = d := by norm_num [poly]

variable {a b c d} {L : R3 →L[ℝ] ℝ}

/-- On a segment traversed with parameter `3 * t - s`, the strict ordering
of the projected endpoints gives a strictly increasing projection by
`lineMap_lt_lineMap_iff_of_lt`. -/
private theorem on_segment {g : ℝ → R3} {I : Set ℝ} (s : ℝ)
    (he : ∀ t ∈ I, g t = lineMap a b (3 * t - s)) (h : L a < L b) :
    StrictMonoOn (L ∘ g) I := by
  intro x hx y hy hxy
  rw [Function.comp_apply, Function.comp_apply, he x hx, he y hy]
  simpa only [lineMap_apply_module, map_add, map_smul] using
    (lineMap_lt_lineMap_iff_of_lt (show 3 * x - s < 3 * y - s by linarith)).mpr h

/-- If `L a < L b < L c < L d`, then `L` increases strictly along the polygonal path through
these vertices on `[0, 1]`. -/
theorem strictMono (h₁ : L a < L b) (h₂ : L b < L c) (h₃ : L c < L d) :
    StrictMonoOn (L ∘ poly a b c d) (Icc 0 1) := by
  have ha : StrictMonoOn (L ∘ poly a b c d) (Icc 0 (1 / 3)) :=
    on_segment 0 (fun t ht => by rw [sub_zero, left _ _ _ _ ht.2]) h₁
  have hb : StrictMonoOn (L ∘ poly a b c d) (Icc (1 / 3) (2 / 3)) :=
    on_segment 1 (fun _ => middle _ _ _ _) h₂
  have hc : StrictMonoOn (L ∘ poly a b c d) (Icc (2 / 3) 1) :=
    on_segment 2 (fun _ ht => right _ _ _ _ ht.1) h₃
  have h := ha.union hb (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
  rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h
  have k := h.union hc (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
  rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at k

variable {X : Type*} [TopologicalSpace X] {S : Set X} {p : X}
  {A B C D : X → R3}

private theorem rising_segment {I : Set ℝ} {F : X → ℝ → R3} (hp : p ∈ S) (ht : t ∈ I)
    (s : ℝ) (he : ∀ i ∈ S, ∀ x ∈ I, F i x = lineMap (A i) (B i) (3 * x - s))
    (ha : ContinuousWithinAt A S p) (hb : ContinuousWithinAt B S p)
    (hl : L (A p) < L (B p)) : Rising S F p I t L := by
  have h₁ : ContinuousWithinAt (fun z : X × ℝ => A z.1) (S ×ˢ I) (p, t) :=
    ha.comp continuousWithinAt_fst (fun _ h => h.1)
  have h₂ : ContinuousWithinAt (fun z : X × ℝ => B z.1) (S ×ˢ I) (p, t) :=
    hb.comp continuousWithinAt_fst (fun _ h => h.1)
  have h : ContinuousWithinAt (fun z => lineMap (A z.1) (B z.1) (3 * z.2 - s)) (S ×ˢ I)
      (p, t) := by
    simp only [lineMap_apply_module']
    exact (((continuousWithinAt_const.mul continuousWithinAt_snd).sub
      continuousWithinAt_const).smul (h₂.sub h₁)).add h₁
  refine ⟨h.congr (fun z hz => he _ hz.1 _ hz.2) (he _ hp _ ht), univ, univ_mem, ?_⟩
  rw [inter_univ]
  have ev := (L.continuous.continuousAt.tendsto.comp ha).eventually_lt
    (L.continuous.continuousAt.tendsto.comp hb) hl
  filter_upwards [ev, eventually_mem_nhdsWithin] with i hi his
  exact on_segment s (he i his) hi

/-- Suppose `p ∈ S`, `0 ≤ t ≤ 1`, and the four vertices vary continuously at `p` within `S`. At
`p`, assume `L` increases strictly from the start to the end of each edge whose closed third of
the time interval contains `t`. Then the polygonal family rises along `L` at `(p, t)` within
`S × [0, 1]`. -/
theorem rising (hp : p ∈ S) (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : ContinuousWithinAt A S p) (hb : ContinuousWithinAt B S p)
    (hc : ContinuousWithinAt C S p) (hd : ContinuousWithinAt D S p)
    (h₁ : t ≤ 1 / 3 → L (A p) < L (B p))
    (h₂ : t ∈ Icc (1 / 3 : ℝ) (2 / 3) → L (B p) < L (C p))
    (h₃ : 2 / 3 ≤ t → L (C p) < L (D p)) :
    Rising S (fun i => poly (A i) (B i) (C i) (D i)) p (Icc 0 1) t L := by
  let F := fun i => poly (A i) (B i) (C i) (D i)
  have hL (h : t ≤ 1 / 3) : Rising S F p (Icc 0 (1 / 3)) t L :=
    rising_segment hp ⟨ht.1, h⟩ 0
      (fun i _ x hx => by rw [sub_zero]; exact left _ _ _ _ hx.2) ha hb (h₁ h)
  have hM (h : t ∈ Icc (1 / 3 : ℝ) (2 / 3)) : Rising S F p (Icc (1 / 3) (2 / 3)) t L :=
    rising_segment hp h 1 (fun _ _ _ => middle _ _ _ _) hb hc (h₂ h)
  have hR (h : 2 / 3 ≤ t) : Rising S F p (Icc (2 / 3) 1) t L :=
    rising_segment hp ⟨h, ht.2⟩ 2 (fun _ _ _ hx => right _ _ _ _ hx.1) hc hd (h₃ h)
  rcases lt_trichotomy t (1 / 3) with e | rfl | e
  · apply (hL e.le).localize
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds e)]
      with x hx hx' using ⟨hx.1, le_of_lt hx'⟩
  · have h := (hL le_rfl).join (hM (by norm_num)) (isGreatest_Icc (by norm_num))
      (isLeast_Icc (by norm_num))
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h
    exact h.localize (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num)))
  rcases lt_trichotomy t (2 / 3) with e' | rfl | e'
  · exact (hM ⟨e.le, e'.le⟩).localize (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds e e'))
  · have h := (hM (by norm_num)).join (hR le_rfl) (isGreatest_Icc (by norm_num))
      (isLeast_Icc (by norm_num))
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h
    exact h.localize (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num)))
  · apply (hR e'.le).localize
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds e')]
      with x hx hx' using ⟨le_of_lt hx', hx.2⟩

end poly

end MathlibExt.Topology.Knot.CappedArc
