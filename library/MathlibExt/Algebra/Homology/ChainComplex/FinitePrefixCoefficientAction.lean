/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.FinitePrefixLayerFunctor
public import MathlibExt.Algebra.Homology.ChainComplex.FinitePrefixBicomplex
public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerFunctorialCoefficientClass

/-!
# Coefficient actions on finite prefixes and their layers

A coefficient transformation gives its native cochain map on each row and its native chain
map on the row family. Applying the canonical prefix and layer functors gives actions that
preserve identities, composition, isomorphism inverses and the original prefix projection.
The native comparison for composite coefficient functors gives the corresponding prefix
and layer comparisons, with the same projection square.

\(P_{N+1}(\alpha)\pi_G=\pi_F L_{N+1}(\alpha)\).

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace ChainComplex

universe u₁ u₂ u₃ v₁ v₂ v₃

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]

private abbrev nativeCoefficientBicomplexMap (α : F ⟶ G)
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) : mapBicomplex F Q ⟶ mapBicomplex G Q :=
  (NatTrans.mapHomologicalComplex
    (NatTrans.mapHomologicalComplex α (ComplexShape.down ℤ))
    (ComplexShape.down ℕ)).app Q

private theorem nativeCoefficientBicomplexMap_id
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) :
    nativeCoefficientBicomplexMap (𝟙 F) Q = 𝟙 (mapBicomplex F Q) := by
  ext i j
  rfl

private theorem nativeCoefficientBicomplexMap_comp (α : F ⟶ G) (β : G ⟶ H)
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) :
    nativeCoefficientBicomplexMap (α ≫ β) Q =
      nativeCoefficientBicomplexMap α Q ≫ nativeCoefficientBicomplexMap β Q := by
  ext i j
  rfl

/-- A coefficient transformation acts on the existing finite prefix through its native
bicomplex map.

\(P_N(\alpha)=P_N(\operatorname{map}(\alpha))\).

Source: derived here. -/
def rowPrefixCoefficientMap (α : F ⟶ G)
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) (N : ℕ) :
    rowPrefix (mapBicomplex F Q) N ⟶ rowPrefix (mapBicomplex G Q) N :=
  (rowPrefixFunctor (ChainComplex D ℤ) N).map (nativeCoefficientBicomplexMap α Q)

/-- A coefficient transformation acts on the existing row layer through the same native
bicomplex map.

\(L_k(\alpha)=L_k(\operatorname{map}(\alpha))\).

Source: derived here. -/
def rowLayerCoefficientMap (α : F ⟶ G)
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) (k : ℕ) :
    rowLayer (mapBicomplex F Q) k ⟶ rowLayer (mapBicomplex G Q) k :=
  (rowLayerFunctor (ChainComplex D ℤ) k).map (nativeCoefficientBicomplexMap α Q)

/-- The identity coefficient transformation acts identically on every finite prefix.

\(P_N(1)=1\).

Source: derived here. -/
theorem rowPrefixCoefficientMap_id (Q : ChainComplex (ChainComplex C ℤ) ℕ) (N : ℕ) :
    rowPrefixCoefficientMap (𝟙 F) Q N = 𝟙 (rowPrefix (mapBicomplex F Q) N) := by
  simp only [rowPrefixCoefficientMap, nativeCoefficientBicomplexMap_id, Functor.map_id]

/-- Composition of coefficient transformations is preserved by the finite-prefix action.

\(P_N(\beta\alpha)=P_N(\alpha)P_N(\beta)\).

Source: derived here. -/
theorem rowPrefixCoefficientMap_comp (α : F ⟶ G) (β : G ⟶ H)
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) (N : ℕ) :
    rowPrefixCoefficientMap (α ≫ β) Q N =
      rowPrefixCoefficientMap α Q N ≫ rowPrefixCoefficientMap β Q N := by
  simp only [rowPrefixCoefficientMap, nativeCoefficientBicomplexMap_comp, Functor.map_comp]

/-- The identity coefficient transformation acts identically on every row layer.

\(L_k(1)=1\).

Source: derived here. -/
theorem rowLayerCoefficientMap_id (Q : ChainComplex (ChainComplex C ℤ) ℕ) (k : ℕ) :
    rowLayerCoefficientMap (𝟙 F) Q k = 𝟙 (rowLayer (mapBicomplex F Q) k) := by
  simp only [rowLayerCoefficientMap, nativeCoefficientBicomplexMap_id, Functor.map_id]

/-- Composition of coefficient transformations is preserved by the row-layer action.

\(L_k(\beta\alpha)=L_k(\alpha)L_k(\beta)\).

Source: derived here. -/
theorem rowLayerCoefficientMap_comp (α : F ⟶ G) (β : G ⟶ H)
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) (k : ℕ) :
    rowLayerCoefficientMap (α ≫ β) Q k =
      rowLayerCoefficientMap α Q k ≫ rowLayerCoefficientMap β Q k := by
  simp only [rowLayerCoefficientMap, nativeCoefficientBicomplexMap_comp, Functor.map_comp]

/-- A coefficient natural isomorphism gives the actual isomorphism of finite prefixes.

\(P_N(e)^{-1}=P_N(e^{-1})\).

Source: derived here. -/
def rowPrefixCoefficientIso (e : F ≅ G)
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) (N : ℕ) :
    rowPrefix (mapBicomplex F Q) N ≅ rowPrefix (mapBicomplex G Q) N where
  hom := rowPrefixCoefficientMap e.hom Q N
  inv := rowPrefixCoefficientMap e.inv Q N
  hom_inv_id := by
    rw [← rowPrefixCoefficientMap_comp, e.hom_inv_id, rowPrefixCoefficientMap_id]
  inv_hom_id := by
    rw [← rowPrefixCoefficientMap_comp, e.inv_hom_id, rowPrefixCoefficientMap_id]

/-- A coefficient natural isomorphism gives the actual isomorphism of row layers.

\(L_k(e)^{-1}=L_k(e^{-1})\).

Source: derived here. -/
def rowLayerCoefficientIso (e : F ≅ G)
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) (k : ℕ) :
    rowLayer (mapBicomplex F Q) k ≅ rowLayer (mapBicomplex G Q) k where
  hom := rowLayerCoefficientMap e.hom Q k
  inv := rowLayerCoefficientMap e.inv Q k
  hom_inv_id := by
    rw [← rowLayerCoefficientMap_comp, e.hom_inv_id, rowLayerCoefficientMap_id]
  inv_hom_id := by
    rw [← rowLayerCoefficientMap_comp, e.inv_hom_id, rowLayerCoefficientMap_id]

/-- The original adjacent-prefix step commutes with every coefficient transformation.

\(P_N(\alpha)s_G=s_FP_{N+1}(\alpha)\).

Source: derived here. -/
theorem rowPrefixCoefficientMap_step (α : F ⟶ G)
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) (N : ℕ) :
    rowPrefixCoefficientMap α Q N ≫ rowPrefixStep (mapBicomplex G Q) N =
      rowPrefixStep (mapBicomplex F Q) N ≫ rowPrefixCoefficientMap α Q (N + 1) :=
  rowPrefixStep_naturality (ChainComplex D ℤ) N (nativeCoefficientBicomplexMap α Q)

/-- The original prefix projection commutes with every coefficient transformation.

\(P_{N+1}(\alpha)\pi_G=\pi_F L_{N+1}(\alpha)\).

Source: derived here. -/
theorem rowPrefixCoefficientMap_projection (α : F ⟶ G)
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) (N : ℕ) :
    rowPrefixCoefficientMap α Q (N + 1) ≫ rowPrefixProjection (mapBicomplex G Q) N =
      rowPrefixProjection (mapBicomplex F Q) N ≫ rowLayerCoefficientMap α Q (N + 1) :=
  rowPrefixProjection_naturality (ChainComplex D ℤ) N (nativeCoefficientBicomplexMap α Q)

/-- Under the existing layer comparison, the coefficient action is the native single map
of its actual row cochain component.

\(L_k(\alpha)s_G=s_F\operatorname{single}_k(\alpha_{Q_k})\).

Source: derived here. -/
theorem rowLayerCoefficientMap_single (α : F ⟶ G)
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) (k : ℕ) :
    rowLayerCoefficientMap α Q k ≫ (rowLayerSingleIso (mapBicomplex G Q) k).hom =
      (rowLayerSingleIso (mapBicomplex F Q) k).hom ≫
        (HomologicalComplex.single (ChainComplex D ℤ) (ComplexShape.down ℕ) k).map
          ((NatTrans.mapHomologicalComplex α (ComplexShape.down ℤ)).app (Q.X k)) :=
  (rowLayerFunctorSingleIso (ChainComplex D ℤ) k).hom.naturality
    (nativeCoefficientBicomplexMap α Q)

section Composition

variable {E : Type u₃} [Category.{v₃} E] [Abelian E]
variable (F₁ : C ⥤ D) [F₁.Additive] (F₂ : D ⥤ E) [F₂.Additive]

private abbrev nativeCoefficientBicomplexCompositionIso
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) :
    mapBicomplex F₂ (mapBicomplex F₁ Q) ≅ mapBicomplex (F₁ ⋙ F₂) Q :=
  (Functor.mapHomologicalComplexCompIso
    (Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ F₂)) (ComplexShape.down ℤ))
    (ComplexShape.down ℕ)).app Q

/-- The native composition comparison gives the actual comparison of finite prefixes of
successive and composite coefficient models.

\(P_N(F_2F_1Q)\cong P_N((F_1F_2)Q)\).

Source: derived here. -/
def rowPrefixCoefficientCompositionIso
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) (N : ℕ) :
    rowPrefix (mapBicomplex F₂ (mapBicomplex F₁ Q)) N ≅
      rowPrefix (mapBicomplex (F₁ ⋙ F₂) Q) N :=
  (rowPrefixFunctor (ChainComplex E ℤ) N).mapIso
    (nativeCoefficientBicomplexCompositionIso F₁ F₂ Q)

/-- The same native composition comparison gives the comparison of row layers.

\(L_k(F_2F_1Q)\cong L_k((F_1F_2)Q)\).

Source: derived here. -/
def rowLayerCoefficientCompositionIso
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) (k : ℕ) :
    rowLayer (mapBicomplex F₂ (mapBicomplex F₁ Q)) k ≅
      rowLayer (mapBicomplex (F₁ ⋙ F₂) Q) k :=
  (rowLayerFunctor (ChainComplex E ℤ) k).mapIso
    (nativeCoefficientBicomplexCompositionIso F₁ F₂ Q)

/-- The native coefficient-composition comparisons preserve the original prefix projection.

\(P_{N+1}(c)\pi_{F_1F_2}=\pi_{F_2F_1}L_{N+1}(c)\).

Source: derived here. -/
theorem rowPrefixCoefficientCompositionIso_projection
    (Q : ChainComplex (ChainComplex C ℤ) ℕ) (N : ℕ) :
    (rowPrefixCoefficientCompositionIso F₁ F₂ Q (N + 1)).hom ≫
        rowPrefixProjection (mapBicomplex (F₁ ⋙ F₂) Q) N =
      rowPrefixProjection (mapBicomplex F₂ (mapBicomplex F₁ Q)) N ≫
        (rowLayerCoefficientCompositionIso F₁ F₂ Q (N + 1)).hom :=
  rowPrefixProjection_naturality (ChainComplex E ℤ) N
    (nativeCoefficientBicomplexCompositionIso F₁ F₂ Q).hom

end Composition

end ChainComplex
