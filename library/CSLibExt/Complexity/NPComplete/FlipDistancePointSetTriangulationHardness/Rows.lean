/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Secants
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Cuts

/-!
# Classifying vertices relative to one lens

An exterior vertex is assigned a side by its macro abscissa and a row by its height in
the local frame. The two designated hubs have height zero and are not in either row.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry
open ConstrainedTriangulation (coord)

variable {n : ℕ} {t : Coeff n} {e : Slot n} {p : Vertex n} {r : Bool} {I : Instance}

/-- The numbering of a full point set and its exact integer coordinates. -/
structure Model (t : Coeff n) (I : Instance) where
  idx : Vertex n ≃ Fin I.1
  at_site : ∀ p, coord (pointSet I) (idx p) = site t p

/-- Integer determinant formula for the numbered vertices, by `orient_point_eq_int`. -/
theorem Model.orient (M : Model t I) (a b c : Vertex n) :
    Orient (pts I) (M.idx a) (M.idx b) (M.idx c) =
      ((area (site t a) (site t b) (site t c) : ℤ) : ℝ) := by
  rw [pts, orient_point_eq_int, M.at_site, M.at_site, M.at_site]
  rfl

/-- Negative orientation in the selected frame gives the required row sign. -/
theorem Model.side (M : Model t I) {a b c : Vertex n}
    (h : area (view t e r a) (view t e r b) (view t e r c) < 0) :
    Lens.Side r (Orient (pts I) (M.idx a) (M.idx b) (M.idx c)) := by
  rw [M.orient]
  rw [view_area] at h
  cases r <;> simpa [Lens.Side] using h

/-- A vertex is on the left of a lens if its macro abscissa is strictly smaller. -/
abbrev before (t : Coeff n) (e : Slot n) (p : Vertex n) :=
  (macroPt t (mark p)).1 < (macroPt t (.inr e)).1

/-- Row vertices have their actual index; all others have the virtual index on their side. -/
def rank (t : Coeff n) (e : Slot n) (p : Vertex n) : ℤ :=
  if mark p = .inr e then match p with
    | .inl _ => 0
    | .inr (_,_,i) => i.val
  else if before t e p then -1 else (span n : ℤ) + 1

/-- The extended row consists of its actual vertices and the exterior points strictly
above twice the end height in the selected frame. -/
def row (t : Coeff n) (e : Slot n) (r : Bool) (p : Vertex n) :=
  (∃ i, p = rowPt e r i) ∨ (mark p ≠ .inr e ∧ 2 * unit n ^ 5 < (view t e r p).2)

/-- Genuine row vertices have exactly their specified rank. -/
@[simp] theorem rank_row (t : Coeff n) (e : Slot n) (r : Bool) (i : Step n) :
    rank t e (rowPt e r i) = i.val := by
  simp [rank, rowPt, mark]

/-- The rank of any exterior point is determined solely by its side. -/
theorem rank_ext (t : Coeff n) (hp : mark p ≠ .inr e) : rank t e p =
    if before t e p then -1 else (span n : ℤ) + 1 := by
  rw [rank.eq_def, ite_eq_right hp]

/-- A row label with in-range rank must represent an actual chain point. -/
theorem row_actual (hp : row t e r p) (lo : 0 ≤ rank t e p) (hi : rank t e p ≤ span n) :
    ∃ i, p = rowPt e r i := by
  rcases hp with h | ⟨h,_⟩
  · exact h
  · rw [rank_ext t h] at lo hi
    split at lo <;> split at hi <;> omega

/-- Each nonincident vertex belongs to some extended row of a clean lens. -/
theorem labeled (ht : Clean t) (hp : ¬ Incident e p) : ∃ r, row t e r p := by
  by_cases hm : mark p = .inr e
  · rcases p with a | ⟨f,r,i⟩
    · contradiction
    · obtain rfl : f = e := Sum.inr.inj hm
      exact ⟨r,.inl ⟨i,rfl⟩⟩
  rcases dy_far ht hm hp with ⟨_,h⟩ | ⟨_,h⟩
  · exact ⟨true,.inr ⟨hm,h⟩⟩
  · exact ⟨false,.inr ⟨hm,by simp only [view, Bool.false_eq_true, ↓reduceIte]; omega⟩⟩

/-- The two extended rows are disjoint. -/
theorem disjoint_rows (ha : row t e true p) (hb : row t e false p) : False := by
  rcases ha with ⟨i,rfl⟩ | ⟨ha,ha'⟩ <;> rcases hb with ⟨j,hj⟩ | ⟨hb,hb'⟩
  · simp [rowPt] at hj
  · exact hb rfl
  · exact ha (hj ▸ rfl)
  · have hu := unit_pos n
    simp only [view, Bool.false_eq_true, ↓reduceIte] at ha' hb'
    linarith [show 0 < unit n ^ 5 by positivity]

/-- The abstract two-row lens of a numbered point set, with ranks interpreted in its
sheared frame. -/
def Model.lens (M : Model t I) (e : Slot n) : Lens I (span n) where
  row r x := row t e r (M.idx.symm x)
  rank x := rank t e (M.idx.symm x)
  atRow r i := M.idx (rowPt e r i)
  label r i := .inl ⟨i, M.idx.symm_apply_apply _⟩
  index r i := by rw [M.idx.symm_apply_apply, rank_row]
  unique := by
    intro r x y hx hy h₀ h₁ he
    obtain ⟨i,hi⟩ := row_actual hx h₀ h₁
    obtain ⟨j,hj⟩ := row_actual hy (he ▸ h₀) (he ▸ h₁)
    rw [hi, hj, rank_row, rank_row] at he
    obtain rfl : i = j := Fin.ext (Int.ofNat_injective he)
    exact M.idx.symm.injective (hi.trans hj.symm)
  apart _ := disjoint_rows
  range := by
    intro r x hx
    rcases hx with ⟨i,h⟩ | ⟨he,_⟩
    · rw [h, rank_row]; omega
    · rw [rank_ext t he]; split <;> omega

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
