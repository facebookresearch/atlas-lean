/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Raw

/-!
# Which side to print

A side of an occupied tile is open if it was used in its fragment or
is one of the contacts being joined. The marks, pre-seed intervals and
seed cells are read only in the switch rectangles.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open Tile Block ExteriorTransfer

def coreSide : CoreQuery := fun w t _ p d => ∃ h : Core.White w p,
  (Core.sewing w t).Used ⟨p, h⟩ d ∨ ∃ hi : w ≤ 6, ∃ j, (⟨p, h⟩, d) = Core.port hi t j

def extSide : ExtQuery := fun m s p d => ∃ h : (piece m s).white p,
  (piece m s).Used ⟨p, h⟩ d ∨ p ∈ (pairs m s).map Prod.fst ∧ d = portSide p

def markAt : CoreQuery := fun w t _ p d => ∃ hi : w ≤ 6, ∃ j,
  p = (Core.mark hi t j).1.val ∧ d = (Core.mark hi t j).2

abbrev Before := ∀ w t, (Core.sewing w t).White × Fin 4 → Prop

def beforeAt (pre : Before) : CoreQuery := fun w t _ p d =>
  ∃ h : Core.White w p, pre w t (⟨p, h⟩, d)

def seedAt (a : Fin 4) (k : Fin 8) : CoreQuery := fun w t r p d => ∃ hi : w ≤ 6, ∃ j,
  p = (Core.seedCorner hi t j k).1.val ∧ d = (Core.seedCorner hi t j k).2 ∧ a = r + 3

namespace Plan

variable (P : Plan) (x : P.Corner)

private theorem local_open (i) (y : (P.fragment i).White × Fin 4) :
    P.OpenSide ((P.parts emptyBond).corner i y) ↔ (P.fragment i).Used y.1 y.2 ∨
      ∃ t, y = P.localStop i t ∧ P.mate (P.key ⟨i, t⟩) ≠ P.key ⟨i, t⟩ := by
  let D := P.parts emptyBond
  unfold OpenSide
  apply or_congr
  · change D.across (D.corner i y) ≠ D.corner i y ↔ _
    have he := D.lift_eq i y
    rw [he]
    refine (D.corner_inj i).ne_iff.trans ?_
    by_cases h : (P.fragment i).Used y.1 y.2
    · refine iff_of_true (fun e => ?_) h
      have eq : y.2 + 2 = y.2 := congrArg Prod.snd (((P.fragment i).cross h).symm.trans e)
      exact (by decide : ∀ d : Fin 4, d + 2 ≠ d) _ eq
    exact iff_of_false (fun e => e ((P.fragment i).fixed h)) h
  constructor
  · rintro ⟨k, eq, ne⟩
    obtain ⟨t, e, rfl⟩ := (P.packet emptyBond i).exactAt y k eq
    exact ⟨t, e, ne⟩
  rintro ⟨t, rfl, ne⟩
  exact ⟨_, (P.stub_key emptyBond i t).symm, ne⟩

private theorem exterior_open (u) (y : (P.exterior u).White × Fin 4) :
    P.OpenSide ((P.parts emptyBond).corner (.inr u) y) ↔
      extSide (P.form u).shape (P.mode u) y.1.val y.2 := by
  refine (P.local_open (.inr u) y).trans ?_
  constructor
  · rintro (h | ⟨t, rfl, -⟩)
    · exact ⟨y.1.property, .inl h⟩
    refine ⟨(P.localStop (.inr u) t).1.property, .inr ?_⟩
    rw [(P.location u t).1, (P.location u t).2.1]
    exact ⟨(P.pick u t).property, rfl⟩
  rintro ⟨_, used | ⟨mem, side⟩⟩
  · exact .inl used
  obtain ⟨t, e⟩ := (P.tab u).2.1 _ mem
  refine .inr ⟨t, Prod.ext (Subtype.ext (e.symm.trans (P.location u t).1.symm)) ?_, ?_⟩
  · rw [(P.location u t).2.1, e, side]
  rcases u with ⟨(_ | _), v⟩ | ⟨a, k⟩
  · rcases t with ⟨i, q | r⟩ <;> intro bad <;> cases bad
  · rcases t with ⟨i, r⟩; intro bad; cases bad
  · rcases t with ⟨(_ | _), r⟩ <;> intro bad <;> cases bad

private theorem core_open (h) (y : (Core.sewing (P.span h) (P.slit h)).White × Fin 4) :
    P.OpenSide ((P.parts emptyBond).corner (.inl h) y) ↔
      coreSide (P.span h) (P.slit h) (P.angle h) y.1.val y.2 := by
  refine (P.local_open (.inl h) y).trans ?_
  constructor
  · rintro (used | ⟨⟨j, _ | _⟩, eq, ne⟩)
    · exact ⟨y.1.property, .inl used⟩
    · exact (ne rfl).elim
    exact ⟨y.1.property, .inr ⟨(P.span_bounds h).2, j, eq⟩⟩
  rintro ⟨_, used | ⟨hi, j, eq⟩⟩
  · exact .inl used
  exact .inr ⟨(j, true), eq, fun bad => by cases bad⟩

theorem open_iff : P.OpenSide x ↔
    P.coreAt x.1.val x.2 coreSide ∨ P.extAt x.1.val x.2 extSide := by
  rw [P.core_white, P.ext_white]
  constructor
  · intro side
    have on := (P.active emptyBond x.1).mpr (P.live_side x side)
    obtain ⟨i, b, e⟩ := on
    let D := P.parts emptyBond
    let y := (b, x.2 - D.angle i)
    have eq : x = D.corner i y := Prod.ext e.symm (add_sub_cancel _ _).symm
    rw [eq] at side
    rcases i with h | u
    · exact .inl ⟨h, y, eq, (P.core_open h y).mp side⟩
    exact .inr ⟨u, y, eq, (P.exterior_open u y).mp side⟩
  rintro (⟨h, y, rfl, a⟩ | ⟨u, y, rfl, b⟩)
  · exact (P.core_open h y).mpr a
  exact (P.exterior_open u y).mpr b

theorem mark_iff (bond) : P.coreAt x.1.val x.2 markAt ↔ x ∈ Set.range (P.mark bond) := by
  rw [P.core_white]
  constructor
  · rintro ⟨h, y, rfl, hi, j, eq, side⟩
    refine ⟨P.numbering ⟨h, j⟩, ?_⟩
    rw [mark_slot]
    exact congrArg ((P.parts emptyBond).corner (.inl h))
      (show Core.mark hi (P.slit h) j = y from Prod.ext (Subtype.ext eq.symm) side.symm)
  rintro ⟨a, rfl⟩
  obtain ⟨⟨h, j⟩, rfl⟩ := P.numbering.surjective a
  rw [mark_slot]
  exact ⟨h, Core.mark (P.span_bounds h).2 _ j, rfl, (P.span_bounds h).2, j, rfl, rfl⟩

theorem early_iff (bond pre) :
    P.coreAt x.1.val x.2 (beforeAt pre) ↔ RotatedInk.early P bond pre x := by
  rw [P.core_white]
  exact ⟨fun ⟨h, y, e, _, on⟩ => ⟨h, y, on, e.symm⟩,
    fun ⟨h, y, on, e⟩ => ⟨h, y, e.symm, y.1.property, on⟩⟩

theorem seed_slot (bond h) (j : Fin (2 * P.span h)) (k : Fin 8) :
    RotatedInk.seed P bond (P.numbering ⟨h, j⟩) k =
      RotatedInk.lift P bond h (Core.seedCorner (P.span_bounds h).2 (P.slit h) j k) ∧
    RotatedInk.dir P (P.numbering ⟨h, j⟩) = P.angle h + 3 := by
  let pack (s : Σ h, Fin (2 * P.span h)) := RotatedInk.lift P bond s.1
    (Core.seedCorner (P.span_bounds s.1).2 (P.slit s.1) s.2 k)
  let angle (s : Σ h, Fin (2 * P.span h)) := P.angle s.1 + 3
  change pack (P.numbering.symm (P.numbering ⟨h, j⟩)) = pack ⟨h, j⟩ ∧
    angle (P.numbering.symm (P.numbering ⟨h, j⟩)) = angle ⟨h, j⟩
  rw [Equiv.symm_apply_apply]
  exact ⟨rfl, rfl⟩

theorem seed_iff (bond a k) : P.coreAt x.1.val x.2 (seedAt a k) ↔
    ∃ j, x = RotatedInk.seed P bond j k ∧ a = RotatedInk.dir P j := by
  rw [P.core_white]
  constructor
  · rintro ⟨h, y, rfl, hi, j, eq, side, rfl⟩
    refine ⟨P.numbering ⟨h, j⟩, ?_⟩
    rw [(P.seed_slot bond h j k).1, (P.seed_slot bond h j k).2]
    exact ⟨congrArg ((P.parts emptyBond).corner (.inl h))
      (show y = Core.seedCorner hi (P.slit h) j k from Prod.ext (Subtype.ext eq) side), rfl⟩
  rintro ⟨t, rfl, rfl⟩
  obtain ⟨⟨h, j⟩, rfl⟩ := P.numbering.surjective t
  rw [(P.seed_slot bond h j k).1, (P.seed_slot bond h j k).2]
  exact ⟨h, Core.seedCorner (P.span_bounds h).2 _ j k, rfl, (P.span_bounds h).2, j, rfl, rfl, rfl⟩

end Plan

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
