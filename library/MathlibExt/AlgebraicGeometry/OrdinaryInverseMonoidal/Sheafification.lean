/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.OrdinaryInverseMonoidal.Braiding
public import MathlibExt.AlgebraicGeometry.OrdinaryInverseMonoidal.Sections
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Sites.Point.IsMonoidalW
public import Mathlib.Topology.Sheaves.Points

/-!
# Sheafification for the supplied ordinary tensor

Let `X` be a topological space with sheafification of complex module presheaves,
`CompactSheafSource ℂ X` and `IndSpaceSource X`. Sheafification is braided monoidal from the
pointwise tensor on presheaves to the supplied sheafified tensor on ordinary sheaves.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryInverseMonoidal

open _root_.CategoryTheory _root_.CategoryTheory.Functor _root_.CategoryTheory.MonoidalCategory
open TopologicalSpace CompactSupportIndSheaves NativeIndDifferentialContexts

variable (X : TopCat.{0}) [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)]
  [CompactSheafSource ℂ X] [C : IndSpaceSource X]

/-- Sheafification is braided monoidal for the tensor and unit specified on ordinary sheaves. -/
@[instance_reducible]
def sheafificationBraided : (presheafToSheaf (Opens.grothendieckTopology X)
    (ModuleCat.{0} ℂ)).Braided := by
  let J := Opens.grothendieckTopology X
  let S := presheafToSheaf J (ModuleCat.{0} ℂ)
  let R := sheafToPresheaf J (ModuleCat.{0} ℂ)
  let a := sheafificationAdjunction J (ModuleCat.{0} ℂ)
  letI lax : R.LaxBraided := forgetLaxBraided X
  apply braidedLeftAdjoint a
  · let u : S.obj (𝟙_ ((Opens X)ᵒᵖ ⥤ ModuleCat.{0} ℂ)) ⟶ 𝟙_ (OrdinarySheaf ℂ X) :=
      C.ordinaryMonoidal.unitComparison.inv
    have e : a.leftAdjointOplaxMonoidal.η = u := by
      apply (a.homEquiv _ _).injective
      rw [Adjunction.leftAdjointOplaxMonoidal_η, Equiv.apply_symm_apply, a.homEquiv_unit]
      rfl
    rw [e]
    exact C.ordinaryMonoidal.unitComparison.isIso_inv
  · intro P Q
    let t := toSheafify J P ⊗ₘ toSheafify J Q
    let c : S.obj (sheafify J P ⊗ sheafify J Q) ≅ S.obj P ⊗ S.obj Q :=
      C.ordinaryMonoidal.tensorComparison.symm.app (S.obj P, S.obj Q)
    have e : a.leftAdjointOplaxMonoidal.δ P Q = S.map t ≫ c.hom := by
      apply (a.homEquiv _ _).injective
      rw [Adjunction.leftAdjointOplaxMonoidal_δ, Equiv.apply_symm_apply,
        a.homEquiv_naturality_left, a.homEquiv_unit]
      rfl
    have ht : IsIso (S.map t) := (J.W_iff t).1
      (J.W.tensorHom_mem _ _ (J.W_toSheafify P) (J.W_toSheafify Q))
    rw [e]
    infer_instance

end MathlibExt.AlgebraicGeometry.OrdinaryInverseMonoidal
