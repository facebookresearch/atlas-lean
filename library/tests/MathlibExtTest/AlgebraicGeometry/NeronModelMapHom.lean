/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NeronModelMapHom
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Tests for the extension of a homomorphism to Néron models

With the group laws `NeronModel.grpObj`, or with the group laws of `NeronModel.GroupStructure`s,
the extension of a homomorphism of group objects to Néron models is a homomorphism.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.NeronModelMapHom

open CategoryTheory
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AbelianSchemes
open MathlibExt.AlgebraicGeometry.NeronModels
open MathlibExt.AlgebraicGeometry.SemistableModels

universe u

variable {R : Type u} [CommRing R] {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]

/-- With the group laws `NeronModel.grpObj` on both models, the extension of a homomorphism is a
homomorphism. -/
example {A B : Over (Spec (.of K))} [GrpObj A] [GrpObj B] (M : NeronModel R K A)
    (N : NeronModel R K B) (u : A ⟶ B) [IsMonHom u] :
    letI := M.grpObj; letI := N.grpObj
    IsMonHom (M.map N u) :=
  M.isMonHom_map N u M.grpObj M.isMonHom_genericIso_grpObj N.grpObj N.isMonHom_genericIso_grpObj

/-- For commutative group objects with `NeronModel.GroupStructure`s on their Néron models. -/
example {A B : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B]
    (M : NeronModel R K A) (N : NeronModel R K B) [M.GroupStructure] [N.GroupStructure]
    (u : A ⟶ B) [IsMonHom u] : IsMonHom (M.map N u) :=
  M.isMonHom_map N u _ NeronModel.GroupStructure.compatible _
    NeronModel.GroupStructure.compatible

/-- A homomorphism of abelian varieties over the fraction field of a discrete valuation ring
extends to a homomorphism of their Néron models with the group laws `NeronModel.grpObj`. -/
example [IsDomain R] [IsDiscreteValuationRing R] (A B : AbelianScheme (Spec (.of K)))
    [GrpObj A.model] [GrpObj B.model] (M : NeronModel R K A.model) (N : NeronModel R K B.model)
    (u : A.model ⟶ B.model) [IsMonHom u] :
    letI := M.grpObj; letI := N.grpObj
    IsMonHom (M.map N u) :=
  M.isMonHom_map N u M.grpObj M.isMonHom_genericIso_grpObj N.grpObj N.isMonHom_genericIso_grpObj

end MathlibExtTest.AlgebraicGeometry.NeronModelMapHom
