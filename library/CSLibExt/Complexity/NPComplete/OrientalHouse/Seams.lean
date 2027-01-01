/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Blocks
import Mathlib.Tactic.FinCases

/-!
# Realizing the seams on a set of white blocks

Use the actual lattice coordinates as block identifiers. A bond between
neighboring white blocks exchanges their facing sides. A side without a
bond stays fixed. In either case taking the next corner gives a unit step,
with direction read off from the side and one bit of local information.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Block

/-- The white blocks and their bonds. Recording either orientation of a bond suffices. -/
structure Sewing where
  white : Point → Prop
  bond : Point → Point → Prop

namespace Sewing

variable (S : Sewing)

abbrev White := {p // S.white p}

/-- True when the block on the opposite side is present and connected. -/
def Used (b : S.White) (d : Fin 4) :=
  let p := b.val
  let q := p + delta d
  S.white q ∧ (S.bond p q ∨ S.bond q p)

/-- Endpoint after crossing a used side. -/
def other (b : S.White) (d : Fin 4) (h : S.Used b d) : S.White :=
  ⟨b.val + delta d, h.1⟩

private theorem reverse (p : Point) (d : Fin 4) : p + delta d + delta (d + 2) = p := by
  fin_cases d <;> simp [delta, Prod.ext_iff]

theorem facing (b : S.White) (d : Fin 4) (h : S.Used b d) : S.Used (S.other b d h) (d + 2) := by
  simp only [Used, other, reverse]
  exact ⟨b.property, h.2.symm⟩

/-- Exchange the two facing sides of each bond. -/
noncomputable def exchange (x : S.White × Fin 4) : S.White × Fin 4 := by
  classical
  exact if h : S.Used x.1 x.2 then (S.other x.1 x.2 h, x.2 + 2) else x

theorem cross {b : S.White} {d : Fin 4} (h : S.Used b d) :
    S.exchange (b, d) = (S.other b d h, d + 2) := by
  simp only [exchange, h, dite_true]

theorem fixed {b : S.White} {d : Fin 4} (h : ¬S.Used b d) :
    S.exchange (b, d) = (b, d) := by
  simp only [exchange, h, dite_false]

theorem invol : Function.Involutive S.exchange := by
  rintro ⟨b, d⟩
  by_cases h : S.Used b d
  · rw [S.cross h, S.cross (S.facing _ _ h)]
    exact Prod.ext (Subtype.ext (reverse _ _)) ((by decide : ∀ i : Fin 4, i + 2 + 2 = i) d)
  rw [S.fixed h, S.fixed h]

/-- Matching used by the white contour construction. -/
noncomputable def seams : Seams S.White := ⟨S.exchange, S.invol⟩

/-- A corner of a white block in cell coordinates. -/
def atCorner (x : S.White × Fin 4) := corner x.1.val x.2

theorem injective : Function.Injective S.atCorner := by
  intro x y e
  obtain ⟨eq, hd⟩ := corner_inj e
  exact Prod.ext (Subtype.ext eq) hd

/-- Direction at an unmarked corner, before inserting the switch detours. -/
noncomputable def arrow (x : S.White × Fin 4) : Fin 4 := by
  classical
  exact if S.Used x.1 x.2 then x.2 else x.2 + 1

theorem next_corner (x : S.White × Fin 4) :
    S.atCorner (S.seams.contour x) = S.atCorner x + delta (S.arrow x) := by
  obtain ⟨b, d⟩ := x
  change corner (S.exchange (b, d)).1.val (finRotate 4 (S.exchange (b, d)).2) = _
  rw [finRotate_apply]
  by_cases h : S.Used b d
  · rw [S.cross h]
    simp only [other, atCorner, arrow, h, ite_true]
    exact across _ _
  rw [S.fixed h]
  simp only [atCorner, arrow, h, ite_false]
  exact along _ _

end Sewing

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Block
