/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.LocalComparison

/-!
# Degree two of the comparison on the subscheme

For a smooth closed subscheme of a smooth scheme over a field of
characteristic zero, take a finite type tensor presentation on the first
neighborhood. Extract the degree-two isomorphism after reduction to the
subscheme stalk from the local Koszul comparison there.
-/

open CategoryTheory AlgebraicGeometry Scheme.Modules
open MathlibExt.AlgebraicGeometry.DerivedSelfIntersections

universe u

example {k : Type u} [Field k] [CharZero k] {X S Y : Scheme.{u}}
    {r : X ⟶ S} (j : S ⟶ Y) [IsClosedImmersion r] [IsClosedImmersion j]
    (p : Y ⟶ Spec (.of k)) [Smooth p] [Smooth ((r ≫ j) ≫ p)]
    {L : S.Modules} {l : L ⟶ SheafOfModules.unit S.ringCatSheaf}
    (h : TensorPresentation r l) (hf : SheafOfModules.IsFiniteType (R := S.ringCatSheaf) L)
    (x : X)
    (hs : RingHom.ker (j.stalkMap (r x)).hom = RingHom.ker ((r ≫ j).stalkMap x).hom ^ 2) :
    ∃ (K : ChainComplex (ModuleCat.{u} (Y.presheaf.stalk (j (r x)))) ℕ)
      (b : K ⟶ ((stalk (j (r x))).mapHomologicalComplex _).obj (h.directComplex j)),
      QuasiIso b ∧ IsIso ((ModuleCat.extendScalars ((r ≫ j).stalkMap x).hom).map
        (b.f 2 ≫ (stalk (j (r x))).map (h.directProjection j 2))) := by
  obtain ⟨K, b, _, hb, hi⟩ := h.chainComparison j p hf x hs
  exact ⟨K, b, hb, hi 2⟩
