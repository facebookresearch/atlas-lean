/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Cubic
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Extend

/-!
# Testing a regular edge by its crossing segments

The plane through an edge and the first endpoint of a crossing chord can be evaluated
at the second endpoint. A positive excess means that the edge is strictly lower at the
intersection. Hence testing all crossing chords suffices to recover the regular graph.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry Internal.Diameter

variable {N : ℕ} {P : Fin N → ℝ × ℝ} {h z u : Fin N → ℝ} {a b c d : Fin N}

/-- The height interpolated along `ab` at the intersection of the two supporting lines.
Only used for proper crossings. -/
noncomputable def level (P : Fin N → ℝ × ℝ) (h : Fin N → ℝ) (a b c d : Fin N) :=
  chord h a b (crossParam (P a) (P b) (P c) (P d))

/-- An ordered edge whose interpolation is strictly below that of every crossing chord. -/
def Low (P : Fin N → ℝ × ℝ) (h : Fin N → ℝ) (a b : Fin N) :=
  ∀ c d, Crosses P a b c d → level P h a b c d < level P h c d a b

/-- In general position, comparing interpolants at a proper crossing is equivalent to
one strict plane comparison, by `crossParam_spec` and `planeHeight_on_edge`. -/
theorem level_lt (gp : GeneralPosition P) (hc : Crosses P a b c d) :
    level P h a b c d < level P h c d a b ↔ 0 < excess P h a b c d := by
  obtain ⟨hab,_,hac,_,hbc,_⟩ := hc.distinct
  have ho := orient_ne_zero gp hab hbc hac
  obtain ⟨_,_,hs,_,he⟩ := crossParam_spec hc.1 hc.2
  unfold level chord excess
  rw [← planeHeight_on_edge (h := h) ho, he, planeHeight_affine (by ring),
    planeHeight_right ho, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hs, sub_pos]

/-- The low-edge criterion does not depend on which endpoint comes first in general
position, by `planeHeight_eq_of_finset_eq`. -/
theorem Low.symm (gp : GeneralPosition P) (lh : Low P h a b) : Low P h b a := by
  intro c d hc
  obtain ⟨hab,_,hac,_,hbc,_⟩ := hc.distinct
  have ho := orient_ne_zero gp hab hbc hac
  have ho' := orient_ne_zero gp hab.symm hac hbc
  rw [level_lt gp hc, excess, planeHeight_eq_of_finset_eq ho ho' (Finset.insert_comm _ _ _)]
  exact (level_lt gp hc.swap_left).mp (lh _ _ hc.swap_left)

/-- A low edge stays low after a generic refinement in general position. -/
theorem Low.refine (gp : GeneralPosition P) (lh : Low P z a b) (hr : Refines P z u h) :
    Low P h a b := by
  intro c d hc
  exact (level_lt gp hc).mpr (hr.positive ((level_lt gp hc).mp (lh _ _ hc)))

/-- If every prescribed edge is low, then the graph is protected under descent. -/
theorem protect {I : Instance} {R : Graph I} {v : Fin I.1 → ℝ}
    (h : ∀ a b, R.Adj a b → Low (pts I) v a b) : Protected I v R := by
  exact fun a b c d he hc => (h a b he c d hc).le

private theorem edge_low {I : Instance} {T : Graph I} {v : Fin I.1 → ℝ} {a b k : Fin I.1}
    (gp : GeneralPosition (pts I)) (ht : IsTriangulation I T) (hr : ReflexFree (pts I) v T)
    (he : EmptyTri (pts I) T a b k) : Low (pts I) v a b := by
  intro c d hc
  obtain ⟨_,hcd,hac,had,hbc,hbd⟩ := hc.distinct
  obtain ⟨_,_,hs,hs',heq⟩ := crossParam_spec hc.1 hc.2
  have low (x : Fin I.1) (ha : a ≠ x) (hb : b ≠ x) (hk : x ≠ k) :=
    reflexFree_global_below gp ht hr he ha.symm hb.symm hk
  unfold level chord
  rw [← planeHeight_on_edge (h := v) he.1.ne', heq, planeHeight_affine (by ring)]
  by_cases h : c = k
  · subst c
    rw [planeHeight_right he.1.ne']
    exact add_lt_add_right (mul_lt_mul_of_pos_left (low d had hbd hcd.symm) hs) _
  · apply add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (low c hac hbc h) (sub_pos.mpr hs'))
    by_cases hd : d = k
    · subst d; rw [planeHeight_right he.1.ne']
    · exact mul_le_mul_of_nonneg_left (low _ had hbd hd).le hs.le

/-- Exactly the low nonloops occur in a reflex-free triangulation in general position
on at least three vertices. Use `exists_emptyTri_of_adj`, `reflexFree_global_below`
and maximality in the form `isTriangulation_iff`. -/
theorem regular_iff {I : Instance} {T : Graph I} {v : Fin I.1 → ℝ}
    (gp : GeneralPosition (pts I)) (hn : 3 ≤ I.1) (ht : IsTriangulation I T)
    (hr : ReflexFree (pts I) v T) (a b : Fin I.1) :
    T.Adj a b ↔ a ≠ b ∧ Low (pts I) v a b := by
  have f {x y} (he : T.Adj x y) : Low (pts I) v x y := by
    rcases exists_emptyTri_of_adj gp hn ht he with ⟨k,hk⟩ | ⟨k,hk⟩
    · exact edge_low gp ht hr hk
    · exact Low.symm gp (edge_low gp ht hr hk)
  refine ⟨fun h => ⟨h.ne,f h⟩,?_⟩
  rintro ⟨hne,h⟩
  by_contra he
  obtain ⟨c,d,hcd,hc⟩ := ((isTriangulation_iff gp T).mp ht).2 a b hne he
  exact lt_asymm (h c d hc) (f hcd a b hc.symm)

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
