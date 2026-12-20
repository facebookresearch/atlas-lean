/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarCoefficientTransport
public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarProjectors

/-!
# Coefficient naturality of coprime split rows

Every coefficient transformation commutes with the original central summand
projectors. For additive coefficient functors the same transformation commutes
with the transported section and retraction of the actual mapped rows. The
proofs use the existing native row map and naturality of the original maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D]
variable (S : ShortComplex C) (hS : S.ShortExact) (n m a b : ℤ)
variable (hn : n • 𝟙 S.X₁ = 0) (hm : m • 𝟙 S.X₃ = 0)
variable {F G : C ⥤ D} (η : F ⟶ G)

/-- Every coefficient transformation commutes with the actual first summand projector. -/
@[reassoc] theorem coprimeScalarFirstProjector_coefficient (hbez : a * n + b * m = 1) :
    F.map (coprimeScalarFirstProjector S hS n m a b hn hm hbez) ≫ η.app S.X₂ =
      η.app S.X₂ ≫ G.map (coprimeScalarFirstProjector S hS n m a b hn hm hbez) :=
  η.naturality _

/-- Every coefficient transformation commutes with the actual third summand projector. -/
@[reassoc] theorem coprimeScalarThirdProjector_coefficient (hbez : a * n + b * m = 1) :
    F.map (coprimeScalarThirdProjector S hS n m a b hn hm hbez) ≫ η.app S.X₂ =
      η.app S.X₂ ≫ G.map (coprimeScalarThirdProjector S hS n m a b hn hm hbez) :=
  η.naturality _

section Additive

variable [Preadditive D] [F.Additive] [G.Additive]

/-- The native coefficient row map commutes with the actual transported sections. -/
@[reassoc] theorem coprimeScalarMappedSplitting_s_coefficient
    (hbez : a * n + b * m = 1) :
    (S.mapNatTrans η).τ₃ ≫
        (coprimeScalarMappedSplitting S hS n m a b hn hm G hbez).s =
      (coprimeScalarMappedSplitting S hS n m a b hn hm F hbez).s ≫
        (S.mapNatTrans η).τ₂ :=
  (η.naturality (coprimeScalarSplitting S hS n m a b hn hm hbez).s).symm

/-- The native coefficient row map commutes with the actual transported retractions. -/
@[reassoc] theorem coprimeScalarMappedSplitting_r_coefficient
    (hbez : a * n + b * m = 1) :
    (S.mapNatTrans η).τ₂ ≫
        (coprimeScalarMappedSplitting S hS n m a b hn hm G hbez).r =
      (coprimeScalarMappedSplitting S hS n m a b hn hm F hbez).r ≫
        (S.mapNatTrans η).τ₁ :=
  (η.naturality (coprimeScalarSplitting S hS n m a b hn hm hbez).r).symm

end Additive

end CategoryTheory.ShortComplex
