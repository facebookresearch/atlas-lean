/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.RowFunctor

/-!
# Additive coefficient transformations on cofiber homology rows

For additive functors \(F,G:C\to D\), a natural transformation acts on
mapped chain-map arrows. Applying the cofiber homology row functor gives
an actual morphism of the cokernel/cofiber/kernel short exact rows.
These rows use \(H(FX)\) and \(H(GX)\), rather than functor images of the
original homology objects. Exactness or flatness of the coefficient
functors is unnecessary.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

universe u₁ u₂ v₁ v₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable (F G : C ⥤ D) [F.Additive] [G.Additive]

/-- Applying coefficients first gives the actual cofiber homology row functor.

For \(\varphi:X\to Y\) and \(n\in\mathbb Z\), its row has terms
\(\operatorname{coker}H_n(F\varphi),H_n\operatorname{Cof}(F\varphi),
\ker H_{n-1}(F\varphi)\), with the canonical descent and lift maps. -/
def cofiberCoefficientRowFunctor (n : ℤ) : Arrow (ChainComplex C ℤ) ⥤ ShortComplex D :=
  (F.mapHomologicalComplex (ComplexShape.down ℤ)).mapArrow ⋙
    cofiberHomologyKernelCokernelFunctor D n

/-- A coefficient transformation acts naturally on the whole cofiber homology row.

The arrow transformation is the native prolongation of \(\theta:F\to G\).
Its endpoints are the homology cokernel and kernel maps, and its middle
term is homology of the induced cofiber map. -/
def cofiberCoefficientRowNatTrans (θ : F ⟶ G) (n : ℤ) :
    cofiberCoefficientRowFunctor F n ⟶ cofiberCoefficientRowFunctor G n :=
  CategoryTheory.Functor.whiskerRight
    ((CategoryTheory.Functor.mapArrowFunctor (ChainComplex C ℤ) (ChainComplex D ℤ)).map
      (NatTrans.mapHomologicalComplex θ (ComplexShape.down ℤ)))
    (cofiberHomologyKernelCokernelFunctor D n)

/-- The computed coefficient row is short exact without coefficient exactness. -/
lemma cofiberCoefficientRowFunctor_obj_shortExact (n : ℤ) (φ : Arrow (ChainComplex C ℤ)) :
    ((cofiberCoefficientRowFunctor F n).obj φ).ShortExact :=
  cofiberHomologyKernelCokernelRow_shortExact
    ((F.mapHomologicalComplex (ComplexShape.down ℤ)).map φ.hom) n

/-- A component of the coefficient transformation is the actual arrow-induced row map. -/
lemma cofiberCoefficientRowNatTrans_app (θ : F ⟶ G) (n : ℤ)
    {X Y : ChainComplex C ℤ} (φ : X ⟶ Y) :
    (cofiberCoefficientRowNatTrans F G θ n).app (Arrow.mk φ) =
      cofiberHomologyKernelCokernelMap
        ((F.mapHomologicalComplex (ComplexShape.down ℤ)).map φ)
        ((G.mapHomologicalComplex (ComplexShape.down ℤ)).map φ)
        (((CategoryTheory.Functor.mapArrowFunctor
          (ChainComplex C ℤ) (ChainComplex D ℤ)).map
            (NatTrans.mapHomologicalComplex θ (ComplexShape.down ℤ))).app (Arrow.mk φ)) n := rfl

/-- Identity coefficients act by identity on every row. -/
lemma cofiberCoefficientRowNatTrans_id (n : ℤ) :
    cofiberCoefficientRowNatTrans F F (𝟙 F) n = 𝟙 (cofiberCoefficientRowFunctor F n) := by
  apply NatTrans.ext
  funext φ
  change (cofiberHomologyKernelCokernelFunctor D n).map
      (((CategoryTheory.Functor.mapArrowFunctor
        (ChainComplex C ℤ) (ChainComplex D ℤ)).map
          (NatTrans.mapHomologicalComplex (𝟙 F) (ComplexShape.down ℤ))).app φ) = 𝟙 _
  have h : ((CategoryTheory.Functor.mapArrowFunctor
      (ChainComplex C ℤ) (ChainComplex D ℤ)).map
        (NatTrans.mapHomologicalComplex (𝟙 F) (ComplexShape.down ℤ))).app φ = 𝟙 _ := by
    apply Arrow.hom_ext
    · apply HomologicalComplex.hom_ext
      intro i
      rfl
    · apply HomologicalComplex.hom_ext
      intro i
      rfl
  rw [h, Functor.map_id]

variable (H : C ⥤ D) [H.Additive]

/-- Successive coefficient transformations compose in their original order. -/
lemma cofiberCoefficientRowNatTrans_comp (θ : F ⟶ G) (η : G ⟶ H) (n : ℤ) :
    cofiberCoefficientRowNatTrans F H (θ ≫ η) n =
      cofiberCoefficientRowNatTrans F G θ n ≫ cofiberCoefficientRowNatTrans G H η n := by
  apply NatTrans.ext
  funext φ
  change (cofiberHomologyKernelCokernelFunctor D n).map
      (((CategoryTheory.Functor.mapArrowFunctor
        (ChainComplex C ℤ) (ChainComplex D ℤ)).map
          (NatTrans.mapHomologicalComplex (θ ≫ η) (ComplexShape.down ℤ))).app φ) =
    (cofiberHomologyKernelCokernelFunctor D n).map
      (((CategoryTheory.Functor.mapArrowFunctor
        (ChainComplex C ℤ) (ChainComplex D ℤ)).map
          (NatTrans.mapHomologicalComplex θ (ComplexShape.down ℤ))).app φ) ≫
    (cofiberHomologyKernelCokernelFunctor D n).map
      (((CategoryTheory.Functor.mapArrowFunctor
        (ChainComplex C ℤ) (ChainComplex D ℤ)).map
          (NatTrans.mapHomologicalComplex η (ComplexShape.down ℤ))).app φ)
  rw [← Functor.map_comp]
  congr 1
  apply Arrow.hom_ext
  · apply HomologicalComplex.hom_ext
    intro i
    rfl
  · apply HomologicalComplex.hom_ext
    intro i
    rfl

/-- Primitive source and target homology conditions suffice for coefficient cofiber transport.

The source coefficient map is epi in degree \(n\) and invertible in degree \(n-1\).
The target coefficient map is invertible in degree \(n\) and mono in degree \(n-1\).
The actual map on cofiber homology in degree \(n\) is then invertible. -/
lemma cofiberCoefficientRowNatTrans_isIso_middle (θ : F ⟶ G) (n : ℤ)
    {X Y : ChainComplex C ℤ} (φ : X ⟶ Y)
    [Epi (homologyMap ((NatTrans.mapHomologicalComplex θ
      (ComplexShape.down ℤ)).app X) n)]
    [IsIso (homologyMap ((NatTrans.mapHomologicalComplex θ
      (ComplexShape.down ℤ)).app Y) n)]
    [IsIso (homologyMap ((NatTrans.mapHomologicalComplex θ
      (ComplexShape.down ℤ)).app X) (n - 1))]
    [Mono (homologyMap ((NatTrans.mapHomologicalComplex θ
      (ComplexShape.down ℤ)).app Y) (n - 1))] :
    IsIso ((cofiberCoefficientRowNatTrans F G θ n).app (Arrow.mk φ)).τ₂ := by
  change IsIso (homologyMap
    (cofiberSequenceMap ((F.mapHomologicalComplex (ComplexShape.down ℤ)).map φ)
      ((G.mapHomologicalComplex (ComplexShape.down ℤ)).map φ)
      (((CategoryTheory.Functor.mapArrowFunctor
        (ChainComplex C ℤ) (ChainComplex D ℤ)).map
          (NatTrans.mapHomologicalComplex θ (ComplexShape.down ℤ))).app (Arrow.mk φ))).τ₂ n)
  exact cofiberHomologyKernelCokernelMap_isIso_middle _ _ _ n

end HomologicalComplex
