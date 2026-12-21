/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.EmptyRectangle.Completeness

/-!
# Which sides certify inclusion maximality?

For a feasible inclusion-maximal rectangle of positive width and height, each side must either
coincide with the corresponding outer wall or contain an obstacle in its *relative interior*.
An obstacle only at a corner cannot prevent moving one side outward. This criterion
characterizes inclusion-maximal empty rectangles; their areas need not be maximum.
-/

public section
namespace Cslib.Algorithms.Lean.EmptyRectangle
open Finset AxisRectangle

/-- **No other feasible rectangle strictly encloses the given one.** This describes
inclusion maximality **when the given rectangle is feasible**. The predicate does not itself
check feasibility: if no feasible rectangle encloses the input, it holds vacuously.

Source: inclusion relation on empty rectangles defined here. -/
@[expose] def Maximal (B : Frame ℚ) (P : Finset (ℚ × ℚ)) (R : Frame ℝ) :=
  ∀ S, Feasible B P S → Encloses S R → S = R

/-- **Witness at each horizontal side.** Each is either its bounding wall or contains
an original obstacle with abscissa strictly between the two vertical sides and ordinate
exactly on the side in question. The vertical version is obtained by swapping axes.

Source: relative-interior support criterion developed here. -/
@[expose] def Horizontal (B : Frame ℚ) (P : Finset (ℚ × ℚ)) (R : Frame ℝ) :=
  let blocked (y : ℝ) := ∃ p ∈ P, R.1.1 < (p.1 : ℝ) ∧ (p.1 : ℝ) < R.1.2 ∧ (p.2 : ℝ) = y
  (R.2.1 = (B.2.1 : ℝ) ∨ blocked R.2.1) ∧ (R.2.2 = (B.2.2 : ℝ) ∨ blocked R.2.2)

private theorem horizontal_of_max {B P R} (ok : Feasible B P R) (w : R.1.1 < R.1.2)
    (h : R.2.1 < R.2.2) (mx : Maximal B P R) : Horizontal B P R := by
  obtain ⟨l,ml,r,mr,lt,T,m,inc⟩ := strip_complete ok w h
  have valid : Ordered B := ⟨Rat.cast_le.mp (ok.2.1.1.trans (ok.1.1.trans ok.2.1.2.1)),
    Rat.cast_le.mp (ok.2.1.2.2.1.trans (ok.1.2.trans ok.2.1.2.2.2))⟩
  have same := mx _ (strip_sound valid ml mr lt m) inc
  obtain ⟨⟨b,t⟩,gap,rfl⟩ := List.mem_map.mp m; subst R
  obtain ⟨mb,mt,_,_⟩ := mem_consecutiveGaps.mp gap
  have block {y} (existsP : ∃ p ∈ P, l < p.1 ∧ p.1 < r ∧ p.2 = y) :
      ∃ p ∈ P, (l : ℝ) < p.1 ∧ (p.1 : ℝ) < r ∧ (p.2 : ℝ) = y := by
    obtain ⟨p,m,lo,hi,e⟩ := existsP; exact ⟨p,m,by exact_mod_cast lo,by exact_mod_cast hi,by rw [e]⟩
  constructor
  · rcases mem_levels.mp mb with e|e|⟨_,ex⟩
    · exact .inl (congrArg (fun q : ℚ => (q : ℝ)) e)
    · have top := ok.2.1.2.2.2; change (t:ℝ) ≤ B.2.2 at top; change (b:ℝ) < t at h
      rw [e] at h; exact (h.not_ge top).elim
    · exact .inr (block ex)
  · rcases mem_levels.mp mt with e|e|⟨_,ex⟩
    · have bot := ok.2.1.2.2.1; change (B.2.1:ℝ) ≤ b at bot; change (b:ℝ) < t at h
      rw [e] at h; exact (h.not_ge bot).elim
    · exact .inl (congrArg (fun q : ℚ => (q : ℝ)) e)
    · exact .inr (block ex)

private theorem feasible_swap {B P R} :
    Feasible B.swap (P.image Prod.swap) R.swap ↔ Feasible B P R := by
  simp [Feasible,Ordered,Encloses,lift,Inside]; grind

private theorem pin {B P R S} (ok : Feasible B P S) (inc : Encloses S R)
    (pos : R.2.1 < R.2.2) (support : Horizontal B P R) : S.2 = R.2 := by
  obtain ⟨a,b,c,d⟩ := inc; obtain ⟨lo,hi⟩ := support
  apply Prod.ext
  · apply le_antisymm c; by_contra! bad
    rcases lo with wall|⟨p,m,x,y,h⟩
    · exact bad.not_ge (wall ▸ ok.2.1.2.2.1)
    · exact ok.2.2 p m ⟨a.trans_lt x,y.trans_le b,h ▸ bad,h ▸ pos.trans_le d⟩
  · apply le_antisymm _ d; by_contra! bad
    rcases hi with wall|⟨p,m,x,y,h⟩
    · exact bad.not_ge (wall ▸ ok.2.1.2.2.2)
    · exact ok.2.2 p m ⟨a.trans_lt x,y.trans_le b,h ▸ c.trans_lt pos,h ▸ bad⟩

/-- **Four supported sides are necessary and sufficient for inclusion maximality.**
Start with a feasible rectangle of positive width and height. Each support is a bounding wall
or an original obstacle; swapping coordinates interchanges the axes. This distinguishes a
locally non-enlargeable box from the global maximum selected by area.

Source: characterization proved here via strip rounding and the two-axis symmetry. -/
theorem maximal_iff_supported {B P R} (ok : Feasible B P R) (w : R.1.1 < R.1.2)
    (h : R.2.1 < R.2.2) : Maximal B P R ↔
    Horizontal B P R ∧ Horizontal B.swap (P.image Prod.swap) R.swap := by
  constructor
  · intro m; refine ⟨horizontal_of_max ok w h m,horizontal_of_max (feasible_swap.mpr ok) h w ?_⟩
    intro S s inc; have original : Feasible B P S.swap := feasible_swap.mp (by simpa using s)
    have eq := m _ original ⟨inc.2.2.1,inc.2.2.2,inc.1,inc.2.1⟩
    exact congrArg Prod.swap eq
  · rintro ⟨hor,ver⟩ S s inc; apply Prod.ext
    · exact pin (R := R.swap) (feasible_swap.mpr s) ⟨inc.2.2.1,inc.2.2.2,inc.1,inc.2.1⟩ w ver
    · exact pin s inc h hor

end Cslib.Algorithms.Lean.EmptyRectangle
