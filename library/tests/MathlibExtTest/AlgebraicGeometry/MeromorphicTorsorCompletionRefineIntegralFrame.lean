/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MeromorphicTorsorCompletionRefineIntegralFrame

/-! # The inverse frame on a refined pole chart -/

open CategoryTheory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry
open AnalyticGroupTorsorSites AnalyticBundlePrestackModels AnalyticBundleModifications
open AnalyticMeromorphicCoordinates MeromorphicCompletionRefinements
open WantedExt.AlgebraicGeometry.MeromorphicTorsorCompletion

example (p : ℕ) [Fact p.Prime] (E : Type) [Field E] (G : Over (Spec (.of E))) [GrpObj G]
    (H : ∀ V : ESpace p E, GroupDescent p E G V)
    {X D : ESpace p E} (d : D ⟶ X) (U : Puncture p E d)
    (Q Q' : PoleChart p E d U) (r : PoleRefinement p E d U Q Q')
    (N : Bundles p E G H X) (f : IntegralFrame p E G H d U Q N)
    (T : Site p E Q'.space) (g : (pointGroups p E G).obj (op T.left)) :
    (refineIntegralFrame p E G H d U Q Q' r N f).frame.inv.val.hom.app (op T) g =
      ((forgetBundles p E G H X).obj N).obj.map
        (eqToHom (sourceTestEquality p E d U Q Q' r T).symm).op
        (f.inv.val.hom.app (op ((Over.map r.map).obj T)) g) := rfl
