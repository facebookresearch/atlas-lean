/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.Adapted

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.IndSheafResolutions

variable {B C : Type*} [Category.{0} B] [Category.{0} C] [Abelian B] [Abelian C]
  (J : B ⥤ C) [J.Additive] [J.Full] [J.Faithful] [PreservesFiniteLimits J]
  [PreservesFiniteColimits J]

example (I L : CochainComplex B ℤ) [I.IsKInjective] (hL : L.Acyclic)
    (f : (J.mapHomologicalComplex (.up ℤ)).obj L ⟶ (J.mapHomologicalComplex (.up ℤ)).obj I) :
    Nonempty (Homotopy f 0) :=
  homotopy_of_image J (Q := (J.mapHomologicalComplex (.up ℤ)).obj L)
    (fun i => ShortComplex.Exact.map (hL i) J)
    (fun i => ⟨L.X i, ⟨Iso.refl _⟩⟩) f

example (P : ObjectProperty C) : TestQuotients (𝟭 C) P := by
  intro A hA _ Y f
  exact ⟨A, 𝟙 A, hA, fun i => inferInstanceAs (Epi (𝟙 (A.X i))),
    fun i => ⟨A.X i, ⟨Iso.refl _⟩⟩, fun i => ⟨f i, Category.id_comp _⟩⟩
