/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.Universal

open CategoryTheory
open MathlibExt.AlgebraicGeometry.IndSheafResolutions

attribute [local instance] HasDerivedCategory.standard

example {C : Type*} [Category* C] [Abelian C] :
    ((𝟭 C).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso C (.up ℤ)) := by
  refine has_right_derived (𝟭 C) (fun _ => True)
    (fun X => ⟨X, trivial, 𝟙 _, inferInstance, inferInstance⟩) ?_
  intro X Y _ _ f hf
  exact hf
