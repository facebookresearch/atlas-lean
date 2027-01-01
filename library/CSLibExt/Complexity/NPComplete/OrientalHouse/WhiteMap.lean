/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Canvas
import Mathlib.Tactic.FinCases

/-!
# White blocks and switch contacts of the full drawing

Remove exactly the hub rows from the rectangle. A block in a core is
white precisely when it was white in the unrotated core. Thus each
numbered slot has an actual adjacent contact, independently of how the
remaining white blocks are joined.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan

open Tile Net Block

variable (P : Plan)

/-- The complement of the hub rows, in global block coordinates. -/
def white (b : Point) := P.InGrid b ∧ ¬ ∃ h, ∃ k : Fin (P.span h), b = P.atBlock h (k.val, 0)

/-- White sewing with the indicated bonds. -/
noncomputable def mat (bond : Point → Point → Prop) : Sewing := ⟨P.white, bond⟩

instance finite_blocks (bond) : Finite (P.mat bond).White := by
  let key (b : (P.mat bond).White) : Fin (521 * 1536 * P.cols) × Fin (521 * 13056 * P.rows) :=
    have h : P.InGrid b.val := b.property.1
    ⟨⟨b.val.1.toNat, by unfold InGrid at h; omega⟩, ⟨b.val.2.toNat, by unfold InGrid at h; omega⟩⟩
  apply Finite.of_injective key
  intro x y he
  have a : P.InGrid x.val := x.property.1
  have b : P.InGrid y.val := y.property.1
  unfold InGrid at a b
  simp only [key, Prod.mk.injEq, Fin.mk.injEq] at he
  apply Subtype.ext
  apply Prod.ext <;> omega

theorem span_bounds (h) : 1 ≤ P.span h ∧ P.span h ≤ 6 := by
  have w := Wheel.fits (P.drawing.wheel_mem h)
  rw [span, ← P.drawing.width]
  exact ⟨w.1, w.2.1⟩

theorem at_inj (h) : Function.Injective (P.atBlock h) := by
  intro x y he
  have e := add_left_cancel (show P.baseBlock h + spin (P.angle h) x = _ from he)
  change spin (P.angle h) x = spin (P.angle h) y at e
  generalize P.angle h = d at e
  fin_cases d <;> simp [spin, Prod.ext_iff] at e ⊢ <;> omega

theorem white_at {h} {p} (hp : Core.Inside (P.span h) p) : P.white (P.atBlock h p) ↔
    Core.White (P.span h) p := by
  constructor
  · rintro ⟨-, off⟩
    refine ⟨hp, ?_⟩
    rintro ⟨e, low, high⟩
    exact off ⟨h, ⟨p.1.toNat, by omega⟩,
      congrArg (P.atBlock h) (Prod.ext (Int.toNat_of_nonneg low).symm e)⟩
  rintro ⟨-, off⟩
  refine ⟨(P.placed h hp).1, ?_⟩
  rintro ⟨t, k, eq⟩
  have other : Core.Inside (P.span t) (k.val, 0) := by unfold Core.Inside; omega
  have same := P.disjoint hp other eq
  subst t
  have e := P.at_inj h eq
  exact off (by rw [e]; simp)

/-- The correspondence between numbered hub slots and global track names. -/
noncomputable def numbering :
    (Σ h : P.drawing.Hub, Fin (2 * P.span h)) ≃ P.drawing.circuit.expand.Arm × Track :=
  P.drawing.circuit.expand.net.numbering P.drawing.degree (P.drawing.addresses false)

theorem numbering_next (h) (j : Fin (2 * P.span h)) :
    P.numbering ⟨h, finRotate _ j⟩ = P.drawing.circuit.expand.net.advance (P.numbering ⟨h, j⟩) := by
  apply Net.numbering_next
  intro v k
  have step := P.drawing.arms_next (P.drawing.rep v) k
  rw [(P.drawing.rep_spec v).2] at step
  exact step

variable (bond : Point → Point → Prop)

/-- Facing side of the first white block of a track. -/
noncomputable def atContact (h) (j : Fin (2 * P.span h)) : (P.mat bond).White × Fin 4 :=
  let a := (P.span_bounds h).2
  have on : Core.OnTrack (P.span h) (Core.track j 1) :=
    ⟨j, 1, le_rfl, by have := Core.bounds a j; omega, rfl⟩
  have t := Core.clear a on false
  (⟨P.atBlock h (Core.track j 1), (P.white_at t.1).mpr ⟨t.1, fun e => t.2 (.inl e)⟩⟩,
    P.angle h + (face j + 2))

/-- Locate the contact of an arbitrary track by inverting the numbering. -/
noncomputable def mark (j : P.drawing.circuit.expand.Arm × Track) : (P.mat bond).White × Fin 4 :=
  let s := P.numbering.symm j
  P.atContact bond s.1 s.2

theorem mark_slot (h) (j : Fin (2 * P.span h)) :
    P.mark bond (P.numbering ⟨h, j⟩) = P.atContact bond h j := by
  rw [mark, Equiv.symm_apply_apply]

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan
