/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.MeromorphicRepresentedFormalLattice
import Batteries.Tactic.Lint

/-! # Integral vectors in the represented formal lattice -/

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry
open AnalyticProObjectSites AnalyticGroupTorsorSites AnalyticBundlePrestackModels
open AnalyticBundleModifications AnalyticMeromorphicCoordinates MeromorphicHeckeModels
open AffinoidTorsorAlgebraizationModels CompletedTorsorSourceFrames MeromorphicTorsorCompletion
open MeromorphicPeriodPositionMaps AlgebraicGroupPointRepresentations
open MathlibExt.LinearAlgebra.LocalizedLattices
open WantedExt.AlgebraicGeometry.MeromorphicPeriodPositions

variable (p : ℕ) [Fact p.Prime] (E : Type) [Field E] (G : Over (Spec (.of E))) [GrpObj G]
  [ReductiveGroupSchemeModels.IsReductive (Spec (.of E)) G]
  (H : ∀ W : ESpace p E, GroupDescent p E G W) (P : PullbackPreservation p E G H)
  {X D : ESpace p E} (d : D ⟶ X) (U : Puncture p E d) (Q : PoleChart p E d U)
  (hQ : IsStronglyNoetherian p (wholePoleChart p E d U Q).pair)
  (Aq : Algebraization p E G H Q.space)
  (Bq : FpqcPreservesTorsors E G (completionBaseMap p E d U Q))
  (F : SourceFrames p E G H P d U Q Aq)
  (h : IsUnit (sectionMap p E Q.puncture.map Q.parameter))
  (C : CompletionComparison p E G H P d U Q Aq Bq F h)
  (M : Hecke p E G H P d U)
  (left : IntegralFrame p E G H d U Q (originalModification p E G H P d U M).left)
  (right : IntegralFrame p E G H d U Q (originalModification p E G H P d U M).right)

-- Membership is precisely the existence of integral preimage coordinates in the original frames.
example (n : ℕ) (ρ : Representation E G n) (v : Fin n → GenericRing p E d U Q) :
    v ∈ (representedFormalLattice p E G H P d U Q hQ Aq Bq F h C M left right n ρ).lattice.module ↔
      ∃ w : Fin n → FormalRing p E d U Q,
        (framedMatrix p E G H P d U Q Aq Bq F h C M left right n ρ).mulVec
          (fun i ↦ algebraMap _ _ (w i)) = v := by
  rw [(representedFormalLattice p E G H P d U Q hQ Aq Bq F h C M left right n ρ).normalized]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, ⟨w, rfl⟩, rfl⟩

#print axioms WantedExt.AlgebraicGeometry.MeromorphicPeriodPositions.representedFormalLattice
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.MeromorphicRepresentedFormalLattice
