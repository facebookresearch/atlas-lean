/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmallEtaleSubcanonical

/-!
# Tests for the subcanonical étale topologies
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.SmallEtaleSubcanonical

open CategoryTheory _root_.AlgebraicGeometry

universe u

/-- The big étale topology is subcanonical. -/
example : Scheme.etaleTopology.{u}.Subcanonical := inferInstance

/-- The small étale site of a scheme is subcanonical. -/
example (X : Scheme.{u}) : X.smallEtaleTopology.Subcanonical := inferInstance

/-- Every étale `X`-scheme `P` gives a sheaf `U ↦ Hom_X(U, P)` on the small étale site. -/
example (X : Scheme.{u}) (P : X.Etale) :
    Presheaf.IsSheaf X.smallEtaleTopology (yoneda.obj P) :=
  (X.smallEtaleTopology.yoneda.obj P).property

/-- So does every `X`-scheme, étale or not. -/
example (X : Scheme.{u}) (T : Over X) :
    Presheaf.IsSheaf X.smallEtaleTopology ((Scheme.Etale.forget X).op ⋙ yoneda.obj T) :=
  Scheme.Etale.isSheaf_overHom X T

/-- And every scheme `T` gives a sheaf `U ↦ Hom(U, T)` on the small étale site. -/
example (X T : Scheme.{u}) :
    Presheaf.IsSheaf X.smallEtaleTopology
      ((Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ yoneda.obj T) :=
  Scheme.Etale.isSheaf_hom X T

/-- The forgetful functor from the small étale site is continuous. -/
example (X : Scheme.{u}) :
    (Scheme.Etale.forget X).IsContinuous X.smallEtaleTopology (Scheme.etaleTopology.over X) :=
  inferInstance

/-- The page's statement in one theorem: its second part is the small étale site being
subcanonical. -/
example (X : Scheme.{u}) : X.smallEtaleTopology.Subcanonical :=
  (Scheme.smallEtaleSite_subcanonical X).2.1

/-- Its last part gives the sheaf `U ↦ Hom(U, T)` for every scheme `T`. -/
example (X T : Scheme.{u}) :
    Presheaf.IsSheaf X.smallEtaleTopology
      ((Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ yoneda.obj T) :=
  (Scheme.smallEtaleSite_subcanonical X).2.2.2 T

end MathlibExtTest.AlgebraicGeometry.SmallEtaleSubcanonical
