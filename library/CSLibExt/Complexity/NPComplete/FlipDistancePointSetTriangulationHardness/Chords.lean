/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Caps
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Perimeter
public import CSLibExt.Algorithms.Lean.Geometry.BottleneckMatching.Polygon

/-!
# Interleaving on one cap or one row

Use the same chord intersection criterion on each of the three kinds of arcs. Reverse
the enumeration for clockwise order. Endpoint coincidences do not count as crossings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry Cslib.Algorithms.Lean.BottleneckMatching NoncrossingPartition

variable {m n : ℕ} {t : Coeff n} {I : Instance} {P : Fin I.1 → ℝ × ℝ}

/-- The vertex list is injective, and ordered chords cross exactly when their four
indices strictly alternate. -/
def Arc {N : ℕ} (p : Fin N → ℝ × ℝ) (v : Fin m → Fin N) :=
  Function.Injective v ∧ ∀ i j k l, i < j → k < l →
    (Crosses p (v i) (v j) (v k) (v l) ↔ Alternates i.val j.val k.val l.val)

private theorem ccw {N : ℕ} {p : Fin N → ℝ × ℝ} (gp : GeneralPosition p)
    (v : Fin m → Fin N) (hv : Function.Injective v)
    (ho : ∀ i j k, i < j → j < k → 0 < Orient p (v i) (v j) (v k)) : Arc p v := by
  let q (x : ℕ) := if h : x < m then p (v ⟨x,h⟩) else 0
  have hq (i : Fin m) : q i.val = p (v i) := dite_eq_left i.isLt
  have cc : StrictCCW m q := by
    constructor
    · intro x hx y hy h
      rw [List.mem_range] at hx hy
      rw [hq ⟨x,hx⟩,hq ⟨y,hy⟩]
      exact fun he => h.ne (congrArg Fin.val (hv (gp.1 he)))
    · intro x hx y hy z hz h h'
      rw [List.mem_range] at hx hy hz
      rw [hq ⟨x,hx⟩,hq ⟨y,hy⟩,hq ⟨z,hz⟩,direction_eq_neg_orient]
      exact neg_neg_iff_pos.mpr (ho _ _ _ h h')
  refine ⟨hv,?_⟩
  intro i j k l hij hkl
  by_cases he : i = k ∨ i = l ∨ j = k ∨ j = l
  · have hn : ¬ Crosses p (v i) (v j) (v k) (v l) := by
      intro hc
      obtain ⟨_,_,h₁,h₂,h₃,h₄⟩ := hc.distinct
      rcases he with rfl | rfl | rfl | rfl <;> contradiction
    rw [iff_of_false hn]
    unfold Alternates
    omega
  push Not at he
  have h := chord_intersection_iff cc (show i.val < j.val from hij) j.isLt
    (show k.val < l.val from hkl) l.isLt (mt Fin.ext he.1) (mt Fin.ext he.2.1)
    (mt Fin.ext he.2.2.1) (mt Fin.ext he.2.2.2)
  rw [hq,hq,hq,hq,segment_inter_nonempty_iff_crosses gp (hv.ne he.1) (hv.ne he.2.1)
    (hv.ne he.2.2.1) (hv.ne he.2.2.2)] at h
  exact h

private theorem cw {N : ℕ} {p : Fin N → ℝ × ℝ} (gp : GeneralPosition p)
    (v : Fin m → Fin N) (hv : Function.Injective v)
    (ho : ∀ i j k, i < j → j < k → Orient p (v i) (v j) (v k) < 0) : Arc p v := by
  have hc : Arc p (fun i => v i.rev) := by
    refine ccw gp _ (hv.comp Fin.rev_injective) ?_
    intro i j k h h'
    rw [orient_swap_ab, orient_cyclic]
    exact neg_pos.mpr (ho _ _ _ (Fin.rev_lt_rev.mpr h') (Fin.rev_lt_rev.mpr h))
  refine ⟨hv,?_⟩
  intro i j k l hij hkl
  have h := hc.2 _ _ _ _ (Fin.rev_lt_rev.mpr hij) (Fin.rev_lt_rev.mpr hkl)
  simp only [Fin.rev_rev] at h
  have h' : Alternates j.rev.val i.rev.val l.rev.val k.rev.val ↔
      Alternates i.val j.val k.val l.val := by
    unfold Alternates
    simp only [← Fin.lt_def, Fin.rev_lt_rev]
    tauto
  rw [h'] at h
  exact ⟨fun hc => h.mp hc.swap_left.swap_right, fun he => (h.mpr he).swap_left.swap_right⟩

/-- In general position the cap in decreasing horizontal order has the chord test of
`BottleneckMatching.chord_intersection_iff`. -/
theorem Model.cap_arc (M : Model t I) (gp : GeneralPosition (pts I)) (u : Fin n) :
    Arc (pts I) (fun i => M.idx (tip u i)) := by
  refine cw gp _ (fun _ _ h => (tip_eq.mp (M.idx.injective h)).2) ?_
  intro i j k hij hjk
  rw [orient_swap_bc, M.orient, neg_lt_zero, Int.cast_pos]
  exact (cap_between t u (hij.trans hjk) j).mpr ⟨hij,hjk⟩

/-- Within a row, chords cross precisely at alternating indices in general position,
by `BottleneckMatching.chord_intersection_iff` applied in boundary order. -/
theorem Model.row_arc (M : Model t I) (gp : GeneralPosition (pts I)) (e : Slot n) (r : Bool) :
    Arc (pts I) (fun i => M.idx (rowPt e r i)) := by
  have turn (i j k : Step n) (h : i < j) (h' : j < k) :
      0 < area (view t e r (rowPt e r i)) (view t e r (rowPt e r j))
        (view t e r (rowPt e r k)) := by
    rw [(view_row t e r i).1,(view_row t e r j).1,(view_row t e r k).1]
    change 0 < area (localPt i true) (localPt j true) (localPt k true)
    rw [bend]
    exact mul_pos (mul_pos (mul_pos (pow_pos (unit_pos n) _) (sub_pos.mpr (Int.ofNat_lt.mpr h)))
      (sub_pos.mpr (Int.ofNat_lt.mpr (h.trans h')))) (sub_pos.mpr (Int.ofNat_lt.mpr h'))
  have inj : Function.Injective (fun i => M.idx (rowPt e r i)) := by
    intro i j h
    simpa [rowPt] using M.idx.injective h
  cases r
  · refine cw gp _ inj ?_
    intro i j k hij hjk
    rw [M.orient, Int.cast_lt_zero]
    simpa only [view_area, Bool.false_eq_true, ↓reduceIte, neg_pos] using turn i j k hij hjk
  · refine ccw gp _ inj ?_
    intro i j k hij hjk
    rw [M.orient, Int.cast_pos]
    simpa only [view_area, ↓reduceIte] using turn i j k hij hjk

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
