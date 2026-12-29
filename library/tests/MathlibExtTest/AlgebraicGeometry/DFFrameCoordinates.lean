/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFFrameCoordinates

open AlgebraicGeometry CategoryTheory

universe u

-- The trivial cocycle on a single surjective étale chart has compatible coordinates.
example {X Y : Scheme.{u}} (p : Y ⟶ X) [Etale p] (hp : Function.Surjective p) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ s : ∀ {Z : Scheme.{u}} (a : Z ⟶ Y),
      (∀ z : Z, (a ≫ p) z ∈ U) → Γ(Z, ⊤),
        (∀ {Z : Scheme.{u}} (a : Z ⟶ Y) h, IsUnit (s a h)) ∧
        ∀ {Z : Scheme.{u}} (a b : Z ⟶ Y), a ≫ p = b ≫ p → ∀ ha hb, s a ha = s b hb := by
  let g : Scheme.FrameCocycle (fun _ : Unit => p) :=
    { cover := fun x => ⟨(), inferInstance, hp x⟩
      coeff := fun _ _ _ => 1
      naturality := fun _ _ _ _ => map_one _
      diagonal := fun _ => rfl
      trans := fun _ _ _ _ _ => one_mul _ }
  obtain ⟨U, hx, ⟨s⟩⟩ := g.exists_coordinates x
  refine ⟨U, hx, fun a h => s.val (i := ()) a h, fun a h => s.unit _ _, ?_⟩
  intro Z a b e ha hb
  simpa [g] using s.compat (i := ()) (j := ()) a b e ha hb
