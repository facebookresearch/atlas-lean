/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ALCFrameConsequence

/-! # Tests for frame consequence for ALC concepts -/

open Cslib Cslib.Logic.Modal Cslib.Logic.Modal.ALC

namespace CSLibExtTest.Logics.Modal.ALCFrameConsequence

-- Concepts over the concept names `Bool` and the single role name `()`.
private abbrev TestConcept := Concept Bool Unit

-- The frame on `Bool` with no edges, and the frame on `Bool` where every world sees `true`.
private def emptyFrame : Frame Bool (PFunctor.linear.{0, 0} Unit) := ⟨fun _ _ _ ↦ False⟩

private def towardTrue : Frame Bool (PFunctor.linear.{0, 0} Unit) :=
  ⟨fun _ _ ws ↦ ws PUnit.unit = true⟩

-- The frame on `Bool` where only `false` has a successor, namely `true`.
private def fromFalse : Frame Bool (PFunctor.linear.{0, 0} Unit) :=
  ⟨fun _ w ws ↦ w = false ∧ ws PUnit.unit = true⟩

-- `∃ r. ⊤` and its negation.
private def someSuccessor : TestConcept := .triangle () fun _ ↦ .true

private def noSuccessor : TestConcept := .not someSuccessor

-- The top concept is valid on every frame.
example {W : Type} (F : Frame W (PFunctor.linear.{0, 0} Unit)) :
    FrameValid F (.true : TestConcept) :=
  (frameValid_iff F _).mpr fun _ _ _ ↦ Satisfies.true

-- Frame validity depends on the frame: `¬∃ r. ⊤` is valid on the frame with no edges, but not on
-- the frame where every world has a successor.
example : FrameValid emptyFrame noSuccessor := by
  rw [frameValid_iff]
  intro m hm w h
  obtain ⟨ws, hr, -⟩ := Satisfies.triangle_iff_exists.mp h
  have hr' : m.toFrame.r () w ws := hr
  rw [hm] at hr'
  exact hr'

example : ¬ FrameValid towardTrue noSuccessor := by
  rw [frameValid_iff]
  intro h
  exact h ⟨towardTrue, fun _ _ ↦ True⟩ rfl false
    (Satisfies.triangle_iff_exists.mpr ⟨fun _ ↦ true, rfl, fun _ ↦ Satisfies.true⟩)

-- Pointed validity is weaker than frame validity: `∃ r. ⊤` holds at `false` in every model of the
-- frame where only `false` has a successor, but it is not valid on that frame.
example : PointedFrameValid fromFalse false someSuccessor := by
  rw [pointedFrameValid_iff]
  intro m hm
  refine Satisfies.triangle_iff_exists.mpr ⟨fun _ ↦ true, ?_, fun _ ↦ Satisfies.true⟩
  have hr : fromFalse.r () false (fun _ ↦ true) := ⟨rfl, rfl⟩
  rw [← hm] at hr
  exact hr

example : ¬ FrameValid fromFalse someSuccessor := by
  rw [frameValid_iff]
  intro h
  obtain ⟨ws, hr, -⟩ :=
    Satisfies.triangle_iff_exists.mp (h ⟨fromFalse, fun _ _ ↦ True⟩ rfl true)
  exact Bool.noConfusion hr.1

-- No frame validates a concept name, since its domain is nonempty, so every concept is a frame
-- consequence of a concept name, the bottom concept included.
example : FrameConsequence.{0, 0, 0} (.atom true : TestConcept) .false := by
  rw [frameConsequence_iff]
  intro F hA
  obtain ⟨w⟩ := F.nonempty_domain
  exact False.elim ((frameValid_iff _ _).mp hA ⟨F.frame, fun _ _ ↦ False⟩ rfl w)

-- Frame consequence is not inclusion in each interpretation: in a model where `true` holds at
-- `false`, the bottom concept does not.
example : ∃ (m : Model Bool (PFunctor.linear.{0, 0} Unit) Bool) (w : Bool),
    Satisfies m w (.atom true : TestConcept) ∧ ¬ Satisfies m w (.false : TestConcept) :=
  ⟨⟨emptyFrame, fun _ a ↦ a = true⟩, false, rfl, id⟩

end CSLibExtTest.Logics.Modal.ALCFrameConsequence
