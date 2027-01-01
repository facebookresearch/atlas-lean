/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.PlaneDilations
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Equiv.Prod

/-! # Dilatations on a four-point plane -/

open WantedExt.Geometry.ProjectiveCompletionAffinePlaneWanted PlaneDilations

/-- Composing a dilatation with the inverse of another acts in the specified order. -/
example {A L : Type*} [Membership A L] [AffinePlane A L] (f g : Equiv.Perm A)
    (hf : sends L f) (hg : sends L g) :
    sends L (f * g⁻¹) ∧ ∀ x, (f * g⁻¹) x = f (g.symm x) := by
  obtain ⟨_, _, H, hH, act⟩ := isGroup A L
  have hf' := (hH f).mpr hf
  have hg' := H.inv_mem ((hH g).mpr hg)
  exact ⟨(hH _).mp (H.mul_mem hf' hg'), act ⟨f, hf'⟩ ⟨g⁻¹, hg'⟩⟩

private abbrev Point := Bool × Bool
private abbrev Line := Option Bool × Bool

-- The six lines fix the first coordinate, the second coordinate, or their parity.
private def coordinate (d : Option Bool) (p : Point) : Bool :=
  match d with
  | none => p.1
  | some false => p.2
  | some true => xor p.1 p.2

private instance incidence : Membership Point Line := ⟨fun l p => coordinate l.1 p = l.2⟩

private instance decidableIncidence (p : Point) (l : Line) : Decidable (p ∈ l) :=
  inferInstanceAs (Decidable (coordinate l.1 p = l.2))

private instance decidableParallel (l m : Line) : Decidable (AffineParallel Point Line l m) := by
  unfold AffineParallel
  infer_instance

private instance fourPointPlane : AffinePlane Point Line where
  line_unique := by unfold ExistsUnique; decide
  playfair := by unfold ExistsUnique; decide
  exists_noncollinear := by decide

/-- Flipping the first coordinate preserves all directions, but exchanging coordinates
changes some directions. -/
example : ∃ H : Subgroup (Equiv.Perm Point),
    (∀ f, f ∈ H ↔ sends Line f) ∧
    Equiv.prodCongr Equiv.boolNot (Equiv.refl Bool) ∈ H ∧ Equiv.prodComm Bool Bool ∉ H := by
  obtain ⟨_, _, H, hH, _⟩ := isGroup Point Line
  refine ⟨H, hH, (hH _).mpr ?_, (hH _).not.mpr ?_⟩
  all_goals
    unfold sends
    decide
