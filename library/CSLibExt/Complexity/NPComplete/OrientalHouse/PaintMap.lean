/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Fasten
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Points

/-!
# Local paint for a corner

On a hub or seed the cell has a unique prescribed clue. At other corners
print the outgoing direction, except on a pre-seed interval, where the
previous side of the same block determines the incoming direction.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open Block Switch

/-- The two roles of a slot, read in the rotated frame. -/
def hubAt (c : Fin 5) : CoreQuery := fun w _ r p d => ∃ j : Fin (2 * w),
  p = (Core.column j, 0) ∧ ((d = face j ∧ c.val = sourceClue (frame r) j) ∨
    (d = face j + 1 ∧ c.val = sinkClue (frame r) j))

def stripeSide (l : Location) (b : Point) (d : Fin 4) :=
  l.coreAt b d markAt ∨
    ((l.coreAt b d coreSide ∨ l.extAt b d extSide) ∨ BlankTrees.touch l.live b d)

/-- One paint table, using only the flags and the block and corner in the patch. -/
noncomputable def draw (pre : Before) (l : Location) (b : Point) (d : Fin 4) : Paint := by
  classical
  exact if h : ∃ c, l.coreAt b d (hubAt c) then .hub h.choose else
    if s : ∃ z : Fin 4 × Fin 8, l.coreAt b d (seedAt z.1 z.2) then .seed s.choose.1 s.choose.2 else
    if l.coreAt b d (beforeAt pre) then .pre (if stripeSide l b (d - 1) then d + 1 else d)
    else .post (if stripeSide l b d then d else d + 1)

namespace Plan

variable (P : Plan)

theorem incoming {S : Sewing} (mark : S.White × Fin 4 → Prop)
    (fixed : ∀ x, mark x → S.exchange x = x) (x : S.White × Fin 4) :
    letI := Classical.propDecidable
    let y := S.seams.contour.symm x
    let z := (x.1, x.2 - 1)
    (if mark y then y.2 + 2 else S.arrow y) =
      if mark z ∨ S.Used z.1 z.2 then x.2 + 1 else x.2 := by
  classical
  let z := (x.1, x.2 - 1)
  have prev : S.seams.contour.symm x = S.exchange z := by
    apply S.seams.contour.symm_apply_eq.mpr
    change x = ((S.exchange (S.exchange z)).1, finRotate 4 (S.exchange (S.exchange z)).2)
    rw [S.invol, finRotate_apply, show z.2 = x.2 - 1 from rfl, sub_add_cancel]
  dsimp only
  rw [prev]
  have e : z.2 + 2 = x.2 + 1 := by dsimp only [z]; omega
  by_cases h : mark z
  · rw [fixed z h, ite_eq_left h, ite_eq_left (Or.inl h)]
    exact e
  by_cases u : S.Used z.1 z.2
  · have ne : ¬mark (S.exchange z) := by
      intro a
      have eq := (fixed _ a).symm.trans (S.invol z)
      exact h (eq ▸ a)
    rw [ite_eq_right ne, ite_eq_left (Or.inr u), show S.exchange z = _ from S.cross u]
    rw [Sewing.arrow, ite_eq_left (S.facing _ _ u)]
    exact e
  rw [show S.exchange z = z from S.fixed u, ite_eq_right h, ite_eq_right (not_or.mpr ⟨h, u⟩),
    Sewing.arrow, ite_eq_right u]
  exact sub_add_cancel _ _

theorem single_seed {x : P.Corner} {a b k l}
    (h : P.coreAt x.1.val x.2 (seedAt a k)) (g : P.coreAt x.1.val x.2 (seedAt b l)) :
    a = b ∧ k = l := by
  obtain ⟨i, p, d, hp, ep, ed, hi, j, ej, dj, rfl⟩ := h
  obtain ⟨t, q, e, hq, eq, ee, ht, r, er, dr, rfl⟩ := g
  have same := P.disjoint hp hq (ep.symm.trans eq)
  subst t
  have point := ej.symm.trans ((P.at_inj i (ep.symm.trans eq)).trans er)
  have side := dj.symm.trans ((add_left_cancel (ed.symm.trans ee)).trans dr)
  have pos := congrArg (Core.sewing (P.span i) (P.slit i)).atCorner
    (show Core.seedCorner hi (P.slit i) j k = Core.seedCorner ht (P.slit i) r l from
      Prod.ext (Subtype.ext point) side)
  rw [Core.seed_position, Core.seed_position] at pos
  simp [place, corner, spot, Prod.ext_iff] at pos
  refine ⟨rfl, Fin.ext ?_⟩
  omega

theorem column_bounds {w} (j : Fin (2 * w)) : 0 ≤ Core.column j ∧ Core.column j < w := by
  unfold Core.column
  split <;> omega

theorem no_hub (x : P.Corner) (z) : ¬P.coreAt x.1.val x.2 (hubAt z) := by
  rintro ⟨h, _, _, _, pos, _, j, rfl, -⟩
  obtain ⟨lo, hi⟩ := column_bounds j
  exact x.1.property.2 ⟨h, ⟨(Core.column j).toNat, by omega⟩,
    by rw [Int.toNat_of_nonneg lo]; exact pos⟩

theorem slot_paint {h} (j : Fin (2 * P.span h)) (d : Fin 4) (c : ℕ)
    (role : d = face j ∧ c = sourceClue (frame (P.angle h)) j ∨
      d = face j + 1 ∧ c = sinkClue (frame (P.angle h)) j) :
    (∃ z : Fin 5, P.coreAt (P.atBlock h (Core.column j, 0)) (P.angle h + d) (hubAt z)) ∧
    ∀ z : Fin 5, P.coreAt (P.atBlock h (Core.column j, 0)) (P.angle h + d) (hubAt z) →
      z.val = c := by
  have lim : c < 5 := by
    have bound : ∀ e, Block.code e < 5 := by decide
    rcases role with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp only [sourceClue, sinkClue, frame] <;> split <;> first | apply bound | decide
  obtain ⟨lo, hi⟩ := column_bounds j
  have on : Core.Inside (P.span h) (Core.column j, 0) := by unfold Core.Inside; omega
  refine ⟨⟨⟨c, lim⟩, h, _, d, on, rfl, rfl, j, rfl, role⟩, ?_⟩
  rintro z ⟨g, _, e, hg, eq, side, k, rfl, role'⟩
  have same := P.disjoint on hg eq
  subst g
  have col : Core.column j = Core.column k := congrArg Prod.fst (P.at_inj h eq)
  have hd := add_left_cancel side
  subst e
  have jk := (slots (Core.column j) lo hi d).unique (y₁ := j) (y₂ := k)
    ⟨rfl, role.imp (fun a => a.1.symm) (fun a => a.1.symm)⟩
    ⟨col.symm, role'.imp (fun a => a.1.symm) (fun a => a.1.symm)⟩
  subst k
  rcases role with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases role' with ⟨he, hc⟩ | ⟨he, hc⟩ <;>
    first | exact hc | omega

end Plan

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
