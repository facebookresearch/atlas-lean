/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualOrdinaryIndSource
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.Topology.Instances.Nat

/-! # Tests of restricted ordinary Yoneda on a noncompact space and the empty space -/

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
open WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests

-- On the infinite discrete space, every ordinary map with compactly supported source
-- comes from an actual morphism to a stage of the small presentation.
example (F : OrdinarySheaf ℚ (TopCat.of ℕ)) (G : CompactSheaf ℚ (TopCat.of ℕ))
    (f : G.obj ⟶ F) :
    let P := ((actual_ordinary_ind_source ℚ (TopCat.of ℕ)).isInd F).presentation
    ∃ (i : P.I) (g : G ⟶ P.F.obj i), (P.ι.app i).app (op G) g = f := by
  intro P
  exact Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj (op G)) P.coconeIsColimit) f

example (k : Type) [Field k] (F : OrdinarySheaf k (TopCat.of Empty)) :
    IsIndObject ((ordinaryRealization k (TopCat.of Empty)).obj F) :=
  (actual_ordinary_ind_source k (TopCat.of Empty)).isInd F
