/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.FinitePrefixCoefficientAction

/-!
# Coefficient actions on the actual finite-prefix totals

The existing prefix and layer bicomplexes are obtained by native extension and flip. These
functors carry the coefficient actions and both adjacent-stage squares to the bicomplexes.
The native total map then carries the same actions and squares to their actual total
complexes. The target coproduct world is the one used by the existing prefix totals.

\(T_N(\alpha)s_G=s_FT_{N+1}(\alpha),\qquad
  T_{N+1}(\alpha)\pi_G=\pi_FT_{L,N}(\alpha)\).

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace ChainComplex

universe u₁ u₂ v₁ v₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]

private abbrev prefixModelFunctor :
    ChainComplex (ChainComplex D ℤ) ℕ ⥤
      HomologicalComplex₂ D (ComplexShape.down ℤ) (ComplexShape.down ℤ) :=
  ComplexShape.embeddingDownNatToInt.extendFunctor (ChainComplex D ℤ) ⋙
    HomologicalComplex₂.flipFunctor D (ComplexShape.down ℤ) (ComplexShape.down ℤ)

/-- The coefficient action on the actual prefix bicomplex uses native extension and flip.
Source: derived here. -/
def prefixBicomplexCoefficientMap (α : F ⟶ G)
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) (N : ℕ) :
    prefixBicomplex (mapBicomplex F Q) N ⟶ prefixBicomplex (mapBicomplex G Q) N :=
  (prefixModelFunctor (D := D)).map (rowPrefixCoefficientMap α Q N)

/-- The coefficient action on the actual layer bicomplex uses those same native functors.
Source: derived here. -/
def prefixLayerBicomplexCoefficientMap (α : F ⟶ G)
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) (N : ℕ) :
    prefixLayerBicomplex (mapBicomplex F Q) N ⟶ prefixLayerBicomplex (mapBicomplex G Q) N :=
  (prefixModelFunctor (D := D)).map (rowLayerCoefficientMap α Q (N + 1))

/-- The native prefix-bicomplex step commutes with the coefficient action.
Source: derived here. -/
theorem prefixBicomplexCoefficientMap_step (α : F ⟶ G)
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) (N : ℕ) :
    prefixBicomplexCoefficientMap α Q N ≫ prefixBicomplexStep (mapBicomplex G Q) N =
      prefixBicomplexStep (mapBicomplex F Q) N ≫ prefixBicomplexCoefficientMap α Q (N + 1) := by
  have h := congrArg (fun f => (prefixModelFunctor (D := D)).map f)
    (rowPrefixCoefficientMap_step α Q N)
  simpa only [prefixBicomplexCoefficientMap, prefixBicomplexStep, prefixModelFunctor,
    Functor.comp_map, Functor.map_comp] using h

/-- The native prefix-bicomplex projection commutes with the coefficient action.
Source: derived here. -/
theorem prefixBicomplexCoefficientMap_projection (α : F ⟶ G)
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) (N : ℕ) :
    prefixBicomplexCoefficientMap α Q (N + 1) ≫ prefixBicomplexProjection (mapBicomplex G Q) N =
      prefixBicomplexProjection (mapBicomplex F Q) N ≫ prefixLayerBicomplexCoefficientMap α Q N := by
  have h := congrArg (fun f => (prefixModelFunctor (D := D)).map f)
    (rowPrefixCoefficientMap_projection α Q N)
  simpa only [prefixBicomplexCoefficientMap, prefixLayerBicomplexCoefficientMap,
    prefixBicomplexProjection, prefixModelFunctor, Functor.comp_map, Functor.map_comp] using h

variable [HasCoproducts.{0} D]

local instance (K : HomologicalComplex₂ D (ComplexShape.down ℤ) (ComplexShape.down ℤ)) :
    K.HasTotal (ComplexShape.down ℤ) :=
  HomologicalComplex₂.hasTotal_of_hasCoproducts (ComplexShape.down ℤ) K

/-- The actual finite-prefix total carries the native total of the coefficient map.
Source: derived here. -/
def prefixTotalCoefficientMap (α : F ⟶ G)
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) (N : ℕ) :
    (prefixBicomplex (mapBicomplex F Q) N).total (ComplexShape.down ℤ) ⟶
      (prefixBicomplex (mapBicomplex G Q) N).total (ComplexShape.down ℤ) :=
  HomologicalComplex₂.total.map (prefixBicomplexCoefficientMap α Q N) (ComplexShape.down ℤ)

/-- The actual layer total carries the native total of its coefficient map.
Source: derived here. -/
def prefixLayerTotalCoefficientMap (α : F ⟶ G)
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) (N : ℕ) :
    (prefixLayerBicomplex (mapBicomplex F Q) N).total (ComplexShape.down ℤ) ⟶
      (prefixLayerBicomplex (mapBicomplex G Q) N).total (ComplexShape.down ℤ) :=
  HomologicalComplex₂.total.map (prefixLayerBicomplexCoefficientMap α Q N) (ComplexShape.down ℤ)

/-- The total prefix action preserves the identity coefficient transformation.
Source: derived here. -/
theorem prefixTotalCoefficientMap_id (Q : ChainComplex (ChainComplex C ℤ) ℕ) (N : ℕ) :
    prefixTotalCoefficientMap (𝟙 F) Q N = 𝟙 _ := by
  simp only [prefixTotalCoefficientMap, prefixBicomplexCoefficientMap,
    rowPrefixCoefficientMap_id, Functor.map_id, HomologicalComplex₂.total.map_id]

/-- The total prefix action preserves composition of coefficient transformations.
Source: derived here. -/
theorem prefixTotalCoefficientMap_comp (α : F ⟶ G) (β : G ⟶ H)
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) (N : ℕ) :
    prefixTotalCoefficientMap (α ≫ β) Q N =
      prefixTotalCoefficientMap α Q N ≫ prefixTotalCoefficientMap β Q N := by
  simp only [prefixTotalCoefficientMap, prefixBicomplexCoefficientMap,
    rowPrefixCoefficientMap_comp, Functor.map_comp, HomologicalComplex₂.total.map_comp]

/-- The total layer action preserves the identity coefficient transformation.
Source: derived here. -/
theorem prefixLayerTotalCoefficientMap_id (Q : ChainComplex (ChainComplex C ℤ) ℕ) (N : ℕ) :
    prefixLayerTotalCoefficientMap (𝟙 F) Q N = 𝟙 _ := by
  simp only [prefixLayerTotalCoefficientMap, prefixLayerBicomplexCoefficientMap,
    rowLayerCoefficientMap_id, Functor.map_id, HomologicalComplex₂.total.map_id]

/-- The total layer action preserves composition of coefficient transformations.
Source: derived here. -/
theorem prefixLayerTotalCoefficientMap_comp (α : F ⟶ G) (β : G ⟶ H)
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) (N : ℕ) :
    prefixLayerTotalCoefficientMap (α ≫ β) Q N =
      prefixLayerTotalCoefficientMap α Q N ≫ prefixLayerTotalCoefficientMap β Q N := by
  simp only [prefixLayerTotalCoefficientMap, prefixLayerBicomplexCoefficientMap,
    rowLayerCoefficientMap_comp, Functor.map_comp, HomologicalComplex₂.total.map_comp]

/-- The existing adjacent-prefix total maps commute with the total coefficient action.
Source: derived here. -/
theorem prefixTotalCoefficientMap_step (α : F ⟶ G)
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) (N : ℕ) :
    prefixTotalCoefficientMap α Q N ≫
        HomologicalComplex₂.total.map (prefixBicomplexStep (mapBicomplex G Q) N)
          (ComplexShape.down ℤ) =
      HomologicalComplex₂.total.map (prefixBicomplexStep (mapBicomplex F Q) N)
          (ComplexShape.down ℤ) ≫ prefixTotalCoefficientMap α Q (N + 1) := by
  have h := congrArg (fun f => HomologicalComplex₂.total.map f (ComplexShape.down ℤ))
    (prefixBicomplexCoefficientMap_step α Q N)
  simpa only [prefixTotalCoefficientMap, HomologicalComplex₂.total.map_comp] using h

/-- The existing prefix total projection commutes with the total coefficient action.
Source: derived here. -/
theorem prefixTotalCoefficientMap_projection (α : F ⟶ G)
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) (N : ℕ) :
    prefixTotalCoefficientMap α Q (N + 1) ≫
        HomologicalComplex₂.total.map (prefixBicomplexProjection (mapBicomplex G Q) N)
          (ComplexShape.down ℤ) =
      HomologicalComplex₂.total.map (prefixBicomplexProjection (mapBicomplex F Q) N)
          (ComplexShape.down ℤ) ≫ prefixLayerTotalCoefficientMap α Q N := by
  have h := congrArg (fun f => HomologicalComplex₂.total.map f (ComplexShape.down ℤ))
    (prefixBicomplexCoefficientMap_projection α Q N)
  simpa only [prefixTotalCoefficientMap, prefixLayerTotalCoefficientMap,
    HomologicalComplex₂.total.map_comp] using h

end ChainComplex
