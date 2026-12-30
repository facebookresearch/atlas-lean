/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MeromorphicAlgebraizedIntegralFrame

/-!
# Round trip for an algebraized integral frame

Given the algebraization `A` and integral frame `f`, for every analytic test `T` and group
coordinate `g`, applying the inverse algebraic frame, then `A.comparison`, then `f` returns `g`.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite
open MathlibExt.CategoryTheory.SheafTorsorGroupoids MathlibExt.AlgebraicGeometry
open AnalyticGroupTorsorSites AnalyticBundlePrestackModels AnalyticBundleModifications
open AnalyticMeromorphicCoordinates AffinoidTorsorAlgebraizationModels
open CompletedTorsorSourceFrames AnalyticProObjectSites
open WantedExt.AlgebraicGeometry.MeromorphicTorsorCompletion

example (p : ℕ) [Fact p.Prime] (E : Type) [Field E] (G : Over (Spec (.of E))) [GrpObj G]
    [ReductiveGroupSchemeModels.IsReductive (Spec (.of E)) G]
    (H : ∀ V : ESpace p E, GroupDescent p E G V) (P : PullbackPreservation p E G H)
    {X D : ESpace p E} (d : D ⟶ X) (U : Puncture p E d) (Q : PoleChart p E d U)
    (hQ : IsStronglyNoetherian p (wholePoleChart p E d U Q).pair)
    (A : Algebraization p E G H Q.space) (N : Bundles p E G H X)
    (f : IntegralFrame p E G H d U Q N) (T : Site p E Q.space)
    (g : (pointGroups p E G).obj (op T.left)) :
    let F := algebraizedIntegralFrame p E G H P d U Q hQ A N f
    let x := F.frame.inv.val.hom.app (op ((coefficientTests p E Q.space).obj T)) (ULift.up g)
    f.hom.val.hom.app (op T)
      (((A.comparison ((bundlePullback p E G H P Q.map).obj N)).hom.app (op T) x).down) = g := by
  let F := algebraizedIntegralFrame p E G H P d U Q hQ A N f
  let e := ((forgetAction _ _ ⋙ sheafToPresheaf _ _).mapIso F.frame).app
    (op ((coefficientTests p E Q.space).obj T))
  exact congrArg ULift.down
    ((F.normalized T _).symm.trans (e.toEquiv.apply_symm_apply (ULift.up g)))
