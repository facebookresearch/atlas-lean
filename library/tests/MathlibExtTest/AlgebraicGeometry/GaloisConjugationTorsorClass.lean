/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GaloisConjugationTorsorClass

/-! Tests for `MathlibExt.AlgebraicGeometry.GaloisConjugationTorsorClass`. -/

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry.AbelianSchemes
open CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
open MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality
open MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators

namespace GaloisConjugationTorsorClassTest

#check @multiplicationClass
#check @galoisSchemeOperator_multiplicationClass

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] (A : AbelianScheme (Spec (.of k)))
  (n : ℤ) [HasExt.{2} (Coefficients (geometricFibre A.model K))]

local notation "AK" => AbelianScheme.model (AbelianScheme.baseChange A (fieldMap k K))
local notation "pt" => 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ AK
local notation "A_[" n "]" => AddSubgroup.torsionBy (Additive (pt)) n

open CategoryTheory.MonObj in
/-- Sent forward along the identification `constantSheafIsoLocallyConstantModule` of the constant
sheaf `A_n(K)` with the locally constant functions, `multiplicationClass` is the class of the
torsor of the Galois covering given by multiplication by `n`. -/
example (H : MultiplicationGaloisCovering K A n) :
    (multiplicationClass K A n H).comp (Abelian.Ext.mk₀
      (Scheme.Etale.constantSheafIsoLocallyConstantModule (geometricFibre A.model K) Scalar
        A_[n]).hom) (add_zero 1) =
      ((multiplicationGaloisCovering K A n H).torsor Scalar).torsorClass := by
  have h : ∀ {Y Z : Coefficients (geometricFibre A.model K)}
      (x : Abelian.Ext.{2} (constantUnit (geometricFibre A.model K)) Y 1) (e : Z ≅ Y),
      (x.comp (Abelian.Ext.mk₀ e.inv) (add_zero 1)).comp (Abelian.Ext.mk₀ e.hom) (add_zero 1) =
        x := by
    intro Y Z x e
    rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, Iso.inv_hom_id,
      Abelian.Ext.comp_mk₀_id]
  exact h _ _

/-- For the identity of `K`, the action `s` is trivial, and the class is unchanged by its
pullback along `α = id`. -/
example (H : MultiplicationGaloisCovering K A n) :
    constantCohomologyPullback (galoisSchemeIso A.model K 1).hom (torsionModule K A n) 1
        (multiplicationClass K A n H) =
      (multiplicationClass K A n H).comp (Abelian.Ext.mk₀
        ((constantSheaf (geometricFibre A.model K).smallEtaleTopology (ModuleCat.{1} Scalar)).map
          (torsionModuleIso K A n 1).inv)) (zero_add 1) :=
  galoisSchemeOperator_multiplicationClass K A n 1 H

end GaloisConjugationTorsorClassTest
