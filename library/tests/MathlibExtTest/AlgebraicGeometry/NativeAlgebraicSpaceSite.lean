/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.NativeAlgebraicSpaceSite

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites

universe u

variable (X : SourceSpace.{u})

attribute [local instance] native_algebraic_space_site_source

-- Sections after sheafification still have local representatives in the original universe.
example (P : (EtaleChart X)ᵒᵖ ⥤ AddCommGrpCat.{u}) (U : EtaleChart X)
    (s : (sheafify (smallEtaleTopology X) P).obj (op U)) :
    Presheaf.imageSieve (toSheafify (smallEtaleTopology X) P) s ∈ smallEtaleTopology X U :=
  Presheaf.imageSieve_mem _ _ _

-- The actual chart rings have unique gluing for compatible families of ring morphisms.
example (U : EtaleChart X) (S : Sieve U) (hS : S ∈ smallEtaleTopology X U) (A : RingCat.{u})
    (x : Presieve.FamilyOfElements (structurePresheaf X ⋙ coyoneda.obj (op A)) S.arrows)
    (hx : x.Compatible) :
    ∃! t : A ⟶ (structurePresheaf X).obj (op U), x.IsAmalgamation t :=
  (structureRing X).property A S hS x hx
