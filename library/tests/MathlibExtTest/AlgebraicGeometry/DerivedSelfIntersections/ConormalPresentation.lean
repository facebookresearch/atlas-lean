/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.ConormalPresentation

/-!
# Consequences on the first neighborhood

Check the existence of a presentation on an actual first
neighborhood and invertibility of two on a scheme over a
characteristic-zero field.
-/

open CategoryTheory AlgebraicGeometry Scheme.Modules
open MathlibExt.AlgebraicGeometry.DerivedSelfIntersections

example {X Y : Scheme} (i : X ⟶ Y) [IsClosedImmersion i] (N : ConormalExtension i) :
    ∃ l : N.bundle ⟶ SheafOfModules.unit N.neighborhood.thickening.ringCatSheaf,
      TensorPresentation N.neighborhood.reduction l := by
  obtain ⟨N, L, hL, _, u⟩ := N
  cases N with
  | mk S j r hr e hs =>
    subst i
    refine exists_tensorPresentation r j ?_ hr L hL u
    intro x
    have he := hs x
    erw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
      Category.id_comp] at he
    exact he

example {k : Type*} [Field k] [CharZero k] {Y : Scheme}
    (p : Y ⟶ Spec (.of k)) (s : Y) : IsUnit (2 : Y.presheaf.stalk s) := by
  simpa [Nat.factorial] using TensorPresentation.factorial_unit p s 2
