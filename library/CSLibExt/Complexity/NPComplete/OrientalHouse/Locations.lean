/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.HubOrder
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Stamp

/-!
# Placing the numbered switches in a signal tile

The main switch belongs to the whole signal. Each half of a gap belongs
to the preceding arm in the clockwise order, including the wraparound
gap. This assigns every switch to exactly one of the reserved rectangles.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

namespace Tile

/-- Choose the main switch with `none`, or a half-gap by its arm and side. -/
def wheelAt (m : Shape) (a : Option (Fin (centers m).length × Bool)) : Wheel :=
  let cs := centers m
  match a with
  | none => ⟨(middle m, 210), 2 * cs.length⟩
  | some (j, b) =>
    let c := cs[j.val]'j.isLt
    let x := if b then cs[j.val + 1]?.getD (c + 86) - 27 else c + 25
    ⟨(x, 98), 1⟩

deriving instance DecidableEq for Wheel

theorem wheel_mem (m : Shape) (a) : wheelAt m a ∈ wheels m := by
  cases m <;> revert a <;> decide +kernel

theorem wheel_unique (m : Shape) : Function.Injective (wheelAt m) := by
  unfold Function.Injective
  cases m <;> decide +kernel

theorem wheel_all {m : Shape} {W : Wheel} (h : W ∈ wheels m) : ∃ a, wheelAt m a = W := by
  revert W
  cases m <;> decide +kernel

end Tile

namespace Drawing
open Net Tile

variable {E : Type} [Finite E] (D : Drawing E)

/-- The switch banks of an expanded drawing. -/
abbrev Hub := Bank (D.Station false) D.circuit.expand.Arm

noncomputable def degree (v : D.Station false) := (centers (D.template (D.rep v)).shape).length

/-- Site and local address of a switch. -/
noncomputable def chair (h : D.Hub) : Σ v : D.Station false,
    Option ((D.template (D.rep v)).Index × Bool) :=
  match h with
  | .inl v => ⟨v, none⟩
  | .inr (a, b) => let z := (D.addresses false).symm a; ⟨z.1, some (z.2, b)⟩

/-- Unrotated core at that address. -/
noncomputable def wheel (h : D.Hub) :=
  wheelAt (D.template (D.rep (D.chair h).1)).shape (D.chair h).2

theorem width (h : D.Hub) : (D.wheel h).width = Net.span D.degree h := by
  rcases h with _ | ⟨a, b⟩ <;> rfl

theorem chair_bijective : Function.Bijective D.chair := by
  let back : (Σ v : D.Station false, Option ((D.template (D.rep v)).Index × Bool)) → D.Hub
    | ⟨v, none⟩ => .inl v
    | ⟨v, some (j, b)⟩ => .inr (D.addresses false ⟨v, j⟩, b)
  have l : Function.LeftInverse back D.chair := by
    rintro (v | ⟨a, b⟩)
    · rfl
    · simp [chair, back]
  have r : Function.RightInverse back D.chair := by
    rintro ⟨v, _ | ⟨j, b⟩⟩
    · rfl
    · let pack (z : Σ u : D.Station false, (D.template (D.rep u)).Index) :
          Σ u : D.Station false, Option ((D.template (D.rep u)).Index × Bool) :=
        ⟨z.1, some (z.2, b)⟩
      exact congrArg pack ((D.addresses false).symm_apply_apply ⟨v, j⟩)
  exact ⟨l.injective, r.surjective⟩

theorem wheel_mem (h : D.Hub) : D.wheel h ∈ wheels (D.template (D.rep (D.chair h).1)).shape :=
  Tile.wheel_mem _ _

theorem wheel_inj {h k : D.Hub} (p : (D.chair h).1 = (D.chair k).1)
    (q : D.wheel h = D.wheel k) : h = k := by
  apply D.chair_bijective.1
  unfold wheel at q
  generalize D.chair h = x, D.chair k = y at p q ⊢
  rcases x with ⟨v, a⟩
  rcases y with ⟨t, b⟩
  change v = t at p
  subst t
  exact congrArg (Sigma.mk v) (Tile.wheel_unique _ q)

theorem wheel_exists (v : D.Station false) (W : Wheel)
    (a : W ∈ wheels (D.template (D.rep v)).shape) :
    ∃ h, (D.chair h).1 = v ∧ D.wheel h = W := by
  obtain ⟨j, rfl⟩ := Tile.wheel_all a
  obtain ⟨h, he⟩ := D.chair_bijective.2 ⟨v, j⟩
  exact ⟨h, congrArg Sigma.fst he, by rw [wheel, he]⟩

end Drawing

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
