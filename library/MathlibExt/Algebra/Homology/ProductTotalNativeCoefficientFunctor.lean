/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.ProductTotalNativeCoefficientDiagrams
public import MathlibExt.Algebra.Homology.ProductTotalNativeSplitRowSecondPage
public import MathlibExt.Algebra.Homology.SpectralSequence.RestrictStart
public import Mathlib.Algebra.Homology.Additive
import Mathlib.Tactic

/-! # The same original bicomplex under a noninvertible coefficient diagram -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex₂

universe u v uD vD uJ vJ

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {J : Type uJ} [Category.{vJ} J]
  (P : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  (G : Jᵒᵖ ⥤ (C ⥤ D)) [∀ j, (G.obj j).Additive]

/-- The original bicomplex is mapped by the actual opposite coefficient transformations.
Every component is the original transformation at that same original cell. -/
def productTotalOppositeCoefficientBicomplexFunctor :
    J ⥤ HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ) where
  obj j := (((G.obj (Opposite.op j)).op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex
    (.down ℤ)).obj P
  map f := (((G.map f.op).op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex
    (.down ℤ)).app P
  map_id j := by
    ext i r
    simp
  map_comp f g := by
    ext i r
    simp [Functor.map_comp]

local notation "M" => productTotalOppositeCoefficientBicomplexFunctor P G

/-- Original negative-resolution vanishing is retained by every actual coefficient functor. -/
theorem productTotalOppositeCoefficientBicomplexFunctor_negative
    (hneg : ∀ i r : ℤ, r < 0 → IsZero ((P.X i).X r)) :
    ∀ j i r, r < 0 → IsZero (((M.obj j).X i).X r) := by
  intro j i r hr
  have h : 𝟙 ((P.X i).X r) = 0 := (IsZero.iff_id_eq_zero _).1 (hneg i r hr)
  rw [IsZero.iff_id_eq_zero]
  simpa [productTotalOppositeCoefficientBicomplexFunctor] using
    congrArg (fun f => (G.obj (Opposite.op j)).op.map f) h

variable [∀ j, (M.obj j).HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((P.X i).X r))

/-- The noninvertible coefficient diagram acts on the actual native sequence of the same
original product-total model. -/
def productTotalNativeCoefficientFunctor :
    Jᵒᵖ ⥤ SpectralSequence D
      (fun r => ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 1 :=
  productTotalNativeIntegerCoefficientSpectralSequenceFunctor M
    (productTotalOppositeCoefficientBicomplexFunctor_negative P G hneg)

/-- Restricting to page two retains the same actual coefficient maps. -/
def productTotalNativeE2CoefficientFunctor :
    Jᵒᵖ ⥤ E₂CohomologicalSpectralSequence D :=
  productTotalNativeCoefficientFunctor P G hneg ⋙
    SpectralSequence.restrictStartFunctor (show (1 : ℤ) ≤ 2 by omega)

/-- The actual second-page coefficient component is the original native page component. -/
theorem productTotalNativeE2CoefficientFunctor_page_two
    {j k : Jᵒᵖ} (f : j ⟶ k) (pq : ℤ × ℤ) :
    (((productTotalNativeE2CoefficientFunctor P G hneg).map f).hom 2 (by omega)).f pq =
      (((productTotalNativeCoefficientFunctor P G hneg).map f).hom 2 (by omega)).f pq := rfl

/-- Coefficient arrows preserve the actual successor homology reader at every retained page. -/
theorem productTotalNativeE2CoefficientFunctor_successor
    {j k : Jᵒᵖ} (f : j ⟶ k) (r r' : ℤ) (pq : ℤ × ℤ)
    (hrr' : r + 1 = r') (hr : 2 ≤ r) :
    homologyMap (((productTotalNativeE2CoefficientFunctor P G hneg).map f).hom r hr) pq ≫
        (((productTotalNativeE2CoefficientFunctor P G hneg).obj k).iso r r' pq hrr' hr).hom =
      (((productTotalNativeE2CoefficientFunctor P G hneg).obj j).iso r r' pq hrr' hr).hom ≫
        (((productTotalNativeE2CoefficientFunctor P G hneg).map f).hom r' (by omega)).f pq :=
  ((productTotalNativeE2CoefficientFunctor P G hneg).map f).comm r r' pq hrr' hr

end HomologicalComplex₂
