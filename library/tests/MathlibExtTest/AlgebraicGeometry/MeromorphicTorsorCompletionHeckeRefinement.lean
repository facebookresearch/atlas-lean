/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MeromorphicTorsorCompletionHeckeRefinement

/-!
# Tests for the refinement of local Hecke data
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open AnalyticGroupTorsorSites AnalyticBundlePrestackModels AnalyticBundleModifications
open AnalyticMeromorphicCoordinates MeromorphicHeckeModels AffinoidTorsorAlgebraizationModels
open CompletedTorsorSourceFrames MeromorphicCompletionRefinements AnalyticProObjectSites
open MeromorphicCoefficientCompletion MeromorphicTorsorCompletion

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.MeromorphicTorsorCompletionHeckeRefinement

variable (p : ℕ) [Fact p.Prime] (E : Type) [Field E] (G : Over (Spec (.of E))) [GrpObj G]
  [ReductiveGroupSchemeModels.IsReductive (Spec (.of E)) G]
  (H : ∀ V : ESpace p E, GroupDescent p E G V) (P : PullbackPreservation p E G H)
  {X D : ESpace p E} (d : D ⟶ X) (U : Puncture p E d) (Q Q' : PoleChart p E d U)
  (hQ : IsStronglyNoetherian p (wholePoleChart p E d U Q).pair)
  (hQ' : IsStronglyNoetherian p (wholePoleChart p E d U Q').pair)
  (r : PoleRefinement p E d U Q Q') (R : CoefficientRefinement p E d U Q Q' r)
  (V : FpqcPreservesTorsors E G (positiveSchemeMap p E d U Q Q' r R))
  (S : RestrictionSquare p E d U Q Q' r R G V)
  (A : Algebraization p E G H Q.space) (B : FpqcPreservesTorsors E G (completionBaseMap p E d U Q))
  (A' : Algebraization p E G H Q'.space)
  (B' : FpqcPreservesTorsors E G (completionBaseMap p E d U Q'))
  (F : SourceFrames p E G H P d U Q A) (F' : SourceFrames p E G H P d U Q' A')
  (T : CompletionRefinement p E d U Q Q' r R G H P V A B A' B' F F')
  (h : IsUnit (sectionMap p E Q.puncture.map Q.parameter))
  (h' : IsUnit (sectionMap p E Q'.puncture.map Q'.parameter))
  (hi : Function.Injective (puncturedMap p E d U Q h))
  (hi' : Function.Injective (puncturedMap p E d U Q' h'))
  (C : CompletionComparison p E G H P d U Q A B F h)
  (C' : CompletionComparison p E G H P d U Q' A' B' F' h')

/-- For each modification, an isomorphism of local Hecke data with the prescribed legs. -/
example (M : Hecke p E G H P d U) :
    ∃ e : (localReindex p E d U Q Q' r R G V S).obj
        ((globalToLocal p E G H P d U Q A B F h C).obj M) ≅
          (globalToLocal p E G H P d U Q' A' B' F' h' C').obj M,
      (localLeftLeg p E G d U Q').map e.hom = T.comparison.hom.app M.of.obj.left ∧
        (localRightLeg p E G d U Q').map e.hom = T.comparison.hom.app M.of.obj.right :=
  let K := WantedExt.AlgebraicGeometry.MeromorphicTorsorCompletion.meromorphicHeckeRefinement
    p E G H P d U Q Q' hQ hQ' r R V S A B A' B' F F' T h h' hi hi' C C'
  ⟨K.comparison.app M, K.left M, K.right M⟩

/-- These isomorphisms are natural in the modification. -/
example {M N : Hecke p E G H P d U} (f : M ⟶ N) :
    let K := WantedExt.AlgebraicGeometry.MeromorphicTorsorCompletion.meromorphicHeckeRefinement
      p E G H P d U Q Q' hQ hQ' r R V S A B A' B' F F' T h h' hi hi' C C'
    (localReindex p E d U Q Q' r R G V S).map ((globalToLocal p E G H P d U Q A B F h C).map f) ≫
        K.comparison.hom.app N =
      K.comparison.hom.app M ≫ (globalToLocal p E G H P d U Q' A' B' F' h' C').map f :=
  (WantedExt.AlgebraicGeometry.MeromorphicTorsorCompletion.meromorphicHeckeRefinement
    p E G H P d U Q Q' hQ hQ' r R V S A B A' B' F F' T h h' hi hi' C C').comparison.hom.naturality f

end MathlibExtTest.AlgebraicGeometry.MeromorphicTorsorCompletionHeckeRefinement
