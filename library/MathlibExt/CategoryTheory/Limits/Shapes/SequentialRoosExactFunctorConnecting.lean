/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosSixTermNaturality
public import MathlibExt.Algebra.Homology.ShortComplex.SnakeExactFunctor
public import MathlibExt.Algebra.Homology.ShortComplex.PointwiseShortExact
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosCokernelComparison
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosLimitComparison

/-!
# Exact-functor naturality of the ORIGINAL sequential Roos connecting map

Native finite exactness maps the original Snake input. The canonical product
comparisons then give a morphism from this image input to the ACTUAL product
diagram of the mapped towers. Universal kernel/cokernel maps identify its
endpoints with native limit.post and the original right-exact cokernel map.
Native connecting naturality gives the original square, without assuming
preservation of countable products or an expected connecting-map equation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasLimitsOfShape ℕᵒᵖ C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasCountableProducts D]
    [HasExactLimitsOfShape (Discrete ℕ) D] [HasLimitsOfShape ℕᵒᵖ D]
    (H : C ⥤ D) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

local notation "post" => (Functor.whiskeringRight ℕᵒᵖ C D).obj H

local instance post_preservesZeroMorphisms : post.PreservesZeroMorphisms where
  map_zero A B := by
    apply NatTrans.ext
    funext n
    change H.map (0 : A.obj n ⟶ B.obj n) = 0
    exact H.map_zero

/-- This is the SAME original tower sequence with H applied to each coefficient. -/
abbrev sequentialPostSequence (S : ShortComplex (ℕᵒᵖ ⥤ C)) : ShortComplex (ℕᵒᵖ ⥤ D) :=
  S.map post

/-- Native finite exactness earns original short exactness of the mapped coefficient sequence. -/
theorem sequentialPostSequence_shortExact (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    (sequentialPostSequence H S).ShortExact := by
  apply ShortComplex.shortExact_of_evaluations
  intro n
  exact (hS.map_of_exact ((evaluation ℕᵒᵖ C).obj n)).map_of_exact H

/-- The actual product comparison of all THREE original towers is a short-complex map. -/
def sequentialProductRowComparison (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    (sequentialProductRow S).map H ⟶ sequentialProductRow (sequentialPostSequence H S) where
  τ₁ := SequentialRoos.productComparison H S.X₁
  τ₂ := SequentialRoos.productComparison H S.X₂
  τ₃ := SequentialRoos.productComparison H S.X₃
  comm₁₂ := (SequentialRoos.productComparison_naturality H S.f).symm
  comm₂₃ := (SequentialRoos.productComparison_naturality H S.g).symm

/-- The ORIGINAL difference square holds before any product-preservation hypothesis. -/
theorem sequentialProductRowComparison_difference (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    sequentialProductRowComparison H S ≫
        sequentialProductDifferenceMap (sequentialPostSequence H S) =
      H.mapShortComplex.map (sequentialProductDifferenceMap S) ≫
        sequentialProductRowComparison H S := by
  apply ShortComplex.Hom.ext
  · change SequentialRoos.productComparison H S.X₁ ≫ sequentialDifference (S.X₁ ⋙ H) =
      H.map (sequentialDifference S.X₁) ≫ SequentialRoos.productComparison H S.X₁
    exact (SequentialRoos.productComparison_difference H S.X₁).symm
  · change SequentialRoos.productComparison H S.X₂ ≫ sequentialDifference (S.X₂ ⋙ H) =
      H.map (sequentialDifference S.X₂) ≫ SequentialRoos.productComparison H S.X₂
    exact (SequentialRoos.productComparison_difference H S.X₂).symm
  · change SequentialRoos.productComparison H S.X₃ ≫ sequentialDifference (S.X₃ ⋙ H) =
      H.map (sequentialDifference S.X₃) ≫ SequentialRoos.productComparison H S.X₃
    exact (SequentialRoos.productComparison_difference H S.X₃).symm

variable (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact)

local notation "I" => ShortComplex.SnakeInput.mapExact H (sequentialRoosSnakeInput S hS)
local notation "T" => sequentialRoosSnakeInput (sequentialPostSequence H S)
  (sequentialPostSequence_shortExact H S hS)
local notation "p" => sequentialProductRowComparison H S

/-- The original mapped inclusion gives the ACTUAL universal target-kernel map. -/
def sequentialRoosExactKernelMap : I.L₀ ⟶ T.L₀ :=
  kernel.lift T.v₁₂ (I.v₀₁ ≫ p) (by
    rw [Category.assoc, sequentialProductRowComparison_difference,
      ← Category.assoc, I.w₀₂, zero_comp])

/-- The actual product/quotient square makes the cofork used for the ORIGINAL cokernel map. -/
def sequentialRoosExactCofork : CokernelCofork I.v₁₂ :=
  CokernelCofork.ofπ (p ≫ T.v₂₃) (by
    rw [← Category.assoc, ← sequentialProductRowComparison_difference,
      Category.assoc, T.w₁₃, comp_zero])

/-- Native exact cokernel preservation gives the ACTUAL universal mapped-cokernel morphism. -/
def sequentialRoosExactCokernelMap : I.L₃ ⟶ T.L₃ :=
  I.h₃.desc (sequentialRoosExactCofork H S hS)

@[reassoc]
theorem sequentialRoosExactCokernelMap_π :
    I.v₂₃ ≫ sequentialRoosExactCokernelMap H S hS = p ≫ T.v₂₃ :=
  I.h₃.fac (sequentialRoosExactCofork H S hS) WalkingParallelPair.one

/-- All actual universal maps form the NATIVE morphism from the image to the product Snake input. -/
def sequentialRoosExactSnakeMap : I ⟶ T where
  f₀ := sequentialRoosExactKernelMap H S hS
  f₁ := p
  f₂ := p
  f₃ := sequentialRoosExactCokernelMap H S hS
  comm₀₁ := by simp only [sequentialRoosExactKernelMap, kernel.lift_ι]
  comm₁₂ := sequentialProductRowComparison_difference H S
  comm₂₃ := (sequentialRoosExactCokernelMap_π H S hS).symm

/-- Original kernel inclusions identify the universal map with the ACTUAL native limit.post. -/
@[reassoc]
theorem sequentialRoosExactKernelRight :
    (sequentialRoosExactSnakeMap H S hS).f₀.τ₃ ≫
        (sequentialRoosKernelRightIso (sequentialPostSequence H S)).hom =
      H.map (sequentialRoosKernelRightIso S).hom ≫ limit.post S.X₃ H := by
  have hk := congrArg ShortComplex.Hom.τ₃ (sequentialRoosExactSnakeMap H S hS).comm₀₁
  change (sequentialRoosExactSnakeMap H S hS).f₀.τ₃ ≫
      (kernel.ι (sequentialProductDifferenceMap (sequentialPostSequence H S))).τ₃ =
    H.map (kernel.ι (sequentialProductDifferenceMap S)).τ₃ ≫
      SequentialRoos.productComparison H S.X₃ at hk
  apply (cancel_mono (sequentialLimitToProduct (S.X₃ ⋙ H))).1
  rw [Category.assoc, sequentialRoosKernelRightIso_hom_toProduct,
    Category.assoc, SequentialRoos.limitPost_toProduct, ← Category.assoc,
    ← H.map_comp, sequentialRoosKernelRightIso_hom_toProduct]
  exact hk

/-- Original quotient projections identify the universal map with the ACTUAL cokernel comparison. -/
@[reassoc]
theorem sequentialRoosExactCokernelLeft :
    (sequentialRoosExactSnakeMap H S hS).f₃.τ₁ ≫
        (sequentialRoosCokernelLeftIso (sequentialPostSequence H S)).hom =
      H.map (sequentialRoosCokernelLeftIso S).hom ≫
        SequentialRoos.cokernelComparison H S.X₁ := by
  have hc := congrArg ShortComplex.Hom.τ₁ (sequentialRoosExactSnakeMap H S hS).comm₂₃.symm
  change I.v₂₃.τ₁ ≫ (sequentialRoosExactSnakeMap H S hS).f₃.τ₁ =
    SequentialRoos.productComparison H S.X₁ ≫
      (cokernel.π (sequentialProductDifferenceMap (sequentialPostSequence H S))).τ₁ at hc
  apply (cancel_epi I.v₂₃.τ₁).1
  rw [← Category.assoc, hc, Category.assoc, sequentialRoosCokernelLeftIso_π,
    ← Category.assoc, ← H.map_comp, sequentialRoosCokernelLeftIso_π,
    SequentialRoos.cokernelComparison_π]

/-- Native exact-functor and Snake naturality prove the original
limit/cokernel connecting square. -/
@[reassoc]
theorem sequentialRoosConnecting_exactFunctor :
    H.map (sequentialRoosConnecting S hS) ≫ SequentialRoos.cokernelComparison H S.X₁ =
      limit.post S.X₃ H ≫ sequentialRoosConnecting (sequentialPostSequence H S)
        (sequentialPostSequence_shortExact H S hS) := by
  let f := sequentialRoosExactSnakeMap H S hS
  apply (cancel_epi (H.map (sequentialRoosKernelRightIso S).hom)).1
  calc
    H.map (sequentialRoosKernelRightIso S).hom ≫
        (H.map (sequentialRoosConnecting S hS) ≫
          SequentialRoos.cokernelComparison H S.X₁) =
      H.map ((sequentialRoosKernelRightIso S).hom ≫ sequentialRoosConnecting S hS) ≫
        SequentialRoos.cokernelComparison H S.X₁ := by rw [H.map_comp, Category.assoc]
    _ = H.map ((sequentialRoosSnakeInput S hS).δ ≫
        (sequentialRoosCokernelLeftIso S).hom) ≫
        SequentialRoos.cokernelComparison H S.X₁ := by rw [sequentialRoosConnecting_kernel]
    _ = H.map (sequentialRoosSnakeInput S hS).δ ≫ f.f₃.τ₁ ≫
        (sequentialRoosCokernelLeftIso (sequentialPostSequence H S)).hom := by
      rw [H.map_comp, Category.assoc, ← sequentialRoosExactCokernelLeft]
    _ = f.f₀.τ₃ ≫ T.δ ≫ (sequentialRoosCokernelLeftIso (sequentialPostSequence H S)).hom := by
      rw [ShortComplex.SnakeInput.mapExact_δ, ← Category.assoc,
        ShortComplex.SnakeInput.naturality_δ f, Category.assoc]
    _ = f.f₀.τ₃ ≫ (sequentialRoosKernelRightIso (sequentialPostSequence H S)).hom ≫
        sequentialRoosConnecting (sequentialPostSequence H S)
          (sequentialPostSequence_shortExact H S hS) := by rw [sequentialRoosConnecting_kernel]
    _ = H.map (sequentialRoosKernelRightIso S).hom ≫ limit.post S.X₃ H ≫
        sequentialRoosConnecting (sequentialPostSequence H S)
          (sequentialPostSequence_shortExact H S hS) := by
      rw [← Category.assoc, sequentialRoosExactKernelRight, Category.assoc]

end CategoryTheory.Limits
