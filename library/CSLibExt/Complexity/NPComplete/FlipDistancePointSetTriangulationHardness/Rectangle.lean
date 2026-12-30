/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Fence
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.GeneralPosition

/-!
# The rectangular boundary in a sheared frame

The four corners have abscissa zero or `runX (Fin.last _)` and ordinate one of the two
extreme heights. Clearing the shear preserves each orientation, including its sign.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry Set

variable {n : ℕ} {t : Coeff n} {I : Instance}

/-- The left (`false`) or right (`true`) end of a row. -/
def endAt (n : ℕ) (s : Bool) : Step n := if s then Fin.last _ else 0

/-- A lens corner, indexed by row and then by end. -/
def corner (e : Slot n) (r s : Bool) := rowPt e r (endAt n s)

/-- The closed rectangular box of a lens in the upper frame. -/
noncomputable def box (n : ℕ) : Set (ℝ × ℝ) :=
  Icc 0 (runX (n := n) (Fin.last _) : ℝ) ×ˢ Icc (-(unit n : ℝ)^5) ((unit n : ℝ)^5)

/-- The two corner coordinates in one horizontal direction. -/
noncomputable def edgeX (n : ℕ) (s : Bool) : ℝ := if s then runX (n := n) (Fin.last _) else 0

/-- The two corner coordinates in the vertical direction. -/
noncomputable def edgeY (n : ℕ) (r : Bool) : ℝ := if r then (unit n : ℝ)^5 else -(unit n : ℝ)^5

namespace Model

variable (M : Model t I) (e : Slot n)

/-- Coordinates in the upper row frame, as real pairs on the original indices. -/
noncomputable def project (x : Fin I.1) : ℝ × ℝ :=
  ((dx t e (M.idx.symm x) : ℝ), (dy t e (M.idx.symm x) : ℝ))

/-- Exact orientation invariance under the upper row change of frame. -/
theorem project_orient (x y z : Fin I.1) :
    Orient (M.project e) x y z = Orient (pts I) x y z := by
  obtain ⟨a,rfl⟩ := M.idx.surjective x
  obtain ⟨b,rfl⟩ := M.idx.surjective y
  obtain ⟨c,rfl⟩ := M.idx.surjective z
  rw [M.orient]
  have h := view_area t e true a b c
  simp only [view, ↓reduceIte, area] at h
  simp only [Orient, project, Equiv.symm_apply_apply, Cslib.Algorithms.Lean.Geometry.cross,
    Prod.fst_sub, Prod.snd_sub, area]
  rw [mul_comm (dy t e b - dy t e a)] at h
  exact_mod_cast h

/-- General position transfers to the projected points when the original points are in
general position and there are at least three of them. -/
theorem project_gp (gp : GeneralPosition (pts I)) (hn : 3 ≤ I.1) :
    GeneralPosition (M.project e) := by
  have ne {x y z : Fin I.1} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
      Orient (M.project e) x y z ≠ 0 := by
    rw [M.project_orient]
    exact orient_ne_zero gp hxy hyz hxz
  constructor
  · intro x y h
    by_contra hn'
    obtain ⟨z,hzx,hzy⟩ := Fin.exists_ne_and_ne_of_two_lt x y hn
    apply ne hzx hn' hzy
    unfold Orient
    rw [h]
    exact orient_self_mid _ _ _
  · intro x y z hxy hyz hxz h
    exact ne hxy hyz hxz ((collinear_iff_cross_eq_zero _ _ _).mp h)

/-- In the projected coordinates each corner is a vertex of the box. -/
theorem project_corner (r s : Bool) :
    M.project e (M.idx (corner e r s)) = (edgeX n s, edgeY n r) := by
  have hp (i : Step n) : M.project e (M.idx (rowPt e r i)) =
      ((runX i : ℝ), if r then (rise i : ℝ) else -(rise i : ℝ)) := by
    have h := view_row t e true i
    simp only [project, Equiv.symm_apply_apply]
    cases r
    · have hz : (dx t e (rowPt e false i),dy t e (rowPt e false i)) = (runX i,-rise i) := h.2
      simpa using congrArg (fun z : ℤ × ℤ => ((z.1 : ℝ),(z.2 : ℝ))) hz
    · have hz : (dx t e (rowPt e true i),dy t e (rowPt e true i)) = (runX i,rise i) := h.1
      exact congrArg (fun z : ℤ × ℤ => ((z.1 : ℝ),(z.2 : ℝ))) hz
  rw [corner, hp]
  cases s <;> simp [edgeX, edgeY, endAt, runX, rise]

/-- The four directed sides of the lens: left to right within one row, or from the lower
to the upper corner at the same end. -/
def Rim (x y : Fin I.1) :=
  (∃ r, x = M.idx (corner e r false) ∧ y = M.idx (corner e r true)) ∨
  (∃ s, x = M.idx (corner e false s) ∧ y = M.idx (corner e true s))

private theorem horizontal {a b c d : ℝ} (h : c ∈ Icc a b) :
    (c,d) ∈ segment ℝ (a,d) (b,d) := by
  obtain ⟨u,v,hu,hv,hs,hc⟩ := Icc_subset_segment h
  exact ⟨u,v,hu,hv,hs, Prod.ext hc (by change u • d + v • d = d; rw [← add_smul,hs,one_smul])⟩

private theorem vertical {a b c d : ℝ} (h : c ∈ Icc a b) :
    (d,c) ∈ segment ℝ (d,a) (d,b) := by
  obtain ⟨u,v,hu,hv,hs,hc⟩ := Icc_subset_segment h
  exact ⟨u,v,hu,hv,hs, Prod.ext (by change u • d + v • d = d; rw [← add_smul,hs,one_smul]) hc⟩

/-- The four corner segments enclose the projected box, by `frontier_prod_eq` and
`frontier_Icc`. -/
theorem fence : Fence (M.project e) (box n) (M.Rim e) := by
  have hs := span_pos n
  have hu := unit_pos n
  have hx : (0 : ℝ) < runX (n := n) (Fin.last _) := by
    unfold runX; rw [Fin.val_last]; positivity
  have hy : -(unit n : ℝ)^5 < (unit n : ℝ)^5 := neg_lt_self (by positivity)
  have mem (r s : Bool) : M.project e (M.idx (corner e r s)) ∈ box n := by
    rw [M.project_corner, box, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
    cases r <;> cases s <;> simp [edgeX, edgeY, hx.le, hy.le]
  refine ⟨isClosed_Icc.prod isClosed_Icc, (convex_Icc _ _).prod (convex_Icc _ _), ?_, ?_⟩
  · rintro _ _ (⟨r,rfl,rfl⟩ | ⟨s,rfl,rfl⟩)
    · refine ⟨?_, mem _ _,mem _ _⟩
      intro h
      have he := congrArg (M.project e) h
      rw [M.project_corner, M.project_corner] at he
      exact hx.ne (congrArg Prod.fst he)
    · refine ⟨?_,mem _ _,mem _ _⟩
      intro h
      have he := congrArg (M.project e) h
      rw [M.project_corner, M.project_corner] at he
      exact hy.ne (congrArg Prod.snd he)
  · rintro ⟨a,b⟩ h
    rw [box,frontier_prod_eq,isClosed_Icc.closure_eq,isClosed_Icc.closure_eq,
      frontier_Icc hx.le,frontier_Icc hy.le] at h
    simp only [Set.mem_union, Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with ⟨h,rfl|rfl⟩ | ⟨rfl|rfl,h⟩
    · refine ⟨_,_,.inl ⟨false,rfl,rfl⟩,?_⟩
      rw [M.project_corner,M.project_corner]; exact horizontal h
    · refine ⟨_,_,.inl ⟨true,rfl,rfl⟩,?_⟩
      rw [M.project_corner,M.project_corner]; exact horizontal h
    · refine ⟨_,_,.inr ⟨false,rfl,rfl⟩,?_⟩
      rw [M.project_corner,M.project_corner]; exact vertical h
    · refine ⟨_,_,.inr ⟨true,rfl,rfl⟩,?_⟩
      rw [M.project_corner,M.project_corner]; exact vertical h

end Model

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
