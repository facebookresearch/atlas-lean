/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.InitialSectionLifting.EvaluationLift

open CategoryTheory Limits SSet
open MathlibExt.AlgebraicTopology.InitialSectionLifting
open scoped Simplicial

universe u

example {J C : Type} [Category.{0} J] [Category.{0} C] {o : J} (ho : IsInitial o)
    {E : SSet.{u}} [Quasicategory E] (p : E ⟶ SSet.uliftFunctor.{u}.obj (nerve C))
    [InnerFibration p] (q : SSet.uliftFunctor.{u}.obj (nerve J) ⟶
      SSet.uliftFunctor.{u}.obj (nerve C))
    (ev : MathlibExt.AlgebraicTopology.NativeInitialSectionModels.SectionFibreEvaluation p q
      (ULift.up (ComposableArrows.mk₀ o)))
    (h : ∀ s : (SSet.uliftFunctor.{u}.obj (nerve J)) _⦋1⦌, s.down.left = o →
      Transports p (q.app _ s)) :
    HasLiftingProperty ∂Δ[1].ι ev.map :=
  evaluation_lifts ho ev h 1
