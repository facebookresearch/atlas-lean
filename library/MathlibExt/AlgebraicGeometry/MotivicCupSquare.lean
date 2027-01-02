/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicCohomologyProducts
import MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal.AlexanderWhitney
import MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal.CoefficientCommutativity
import MathlibExt.AlgebraicGeometry.MotivicNativeCircleOrientation
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-!
# The cup square of a reduced motivic cohomology class

Take motivic interface data over a field for which the tensor product of Nisnevich sheaves is
additive in both variables and the comparison map from the derived to the ordinary tensor product of
the reduced free complexes of two pointed spaces is always an isomorphism, as in the definition of
the cup product. Let `u` be a class of bidegree `(p, q)` in the reduced motivic cohomology of a
pointed space with coefficients in an abelian group `A`. For the cup product given by a symmetric
bilinear map `A ⊗ A ⟶ A'`, the square of `u` is `(-1) ^ p` times itself. If `p` is odd and an odd
integer annihilates `A'`, then this square vanishes.

## References

The graded commutativity of the motivic cup product is due to V. Voevodsky; it is formalized here
for two equal classes:
[V. Voevodsky, *Reduced power operations in motivic cohomology*
(§2, v1)][Voevodsky2001ReducedPowerOperations] (not read; unverified).
This formalization makes no claim of independence or priority.
-/

set_option autoImplicit false

/-! ## Naturality of the exchange of the two variables

For a bifunctor which preserves zero morphisms in both variables, the exchange of the two variables
on total complexes is natural in the two complexes, whenever the total complexes which occur exist.
-/

section

namespace MathlibExt.AlgebraicGeometry.MotivicCupSquare

open _root_.CategoryTheory _root_.CategoryTheory.Limits HomologicalComplex Internal

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [Preadditive D]
  {I J : Type*} {c : ComplexShape I} (c' : ComplexShape J) [DecidableEq J]
  [TotalComplexShape c c c'] [TotalComplexShapeSymmetry c c c']
  {T : C ⥤ C ⥤ D} [T.PreservesZeroMorphisms] [∀ X, (T.obj X).PreservesZeroMorphisms]
  (β : T ⟶ T.flip)
  {K L K' L' : HomologicalComplex C c} [HasMapBifunctor K L T c'] [HasMapBifunctor L K T c']
  [HasMapBifunctor K' L' T c'] [HasMapBifunctor L' K' T c']

/- Let `T` be a bifunctor which preserves zero morphisms in both variables, and let `β : T ⟶ T.flip`
be a natural transformation, that is a family of maps `T(X, Y) ⟶ T(Y, X)` natural in both variables.
When the total complexes exist, the signed swap `Tot T(K, L) ⟶ Tot T(L, K)` induced by `β` is
natural in the complexes `K` and `L`. -/
private lemma totalSwap_naturality (f : K ⟶ K') (g : L ⟶ L') :
    mapBifunctorMap f g T c' ≫ totalSwap c' β K' L' =
      totalSwap c' β K L ≫ mapBifunctorMap g f T c' := by
  ext n i j h
  have h' : ComplexShape.π c c c' (j, i) = n := by rw [ComplexShape.π_symm c c c' i j, h]
  have hf : (T.map (f.f i)).app (L.X j) ≫ (β.app (K'.X i)).app (L.X j) =
      (β.app (K.X i)).app (L.X j) ≫ (T.obj (L.X j)).map (f.f i) :=
    NatTrans.congr_app (β.naturality (f.f i)) (L.X j)
  have hg : (T.obj (K'.X i)).map (g.f j) ≫ (β.app (K'.X i)).app (L'.X j) =
      (β.app (K'.X i)).app (L.X j) ≫ (T.map (g.f j)).app (K'.X i) :=
    (β.app (K'.X i)).naturality (g.f j)
  have hn : (T.obj (L.X j)).map (f.f i) ≫ (T.map (g.f j)).app (K'.X i) =
      (T.map (g.f j)).app (K.X i) ≫ (T.obj (L'.X j)).map (f.f i) :=
    (T.map (g.f j)).naturality (f.f i)
  rw [comp_f, comp_f, ι_mapBifunctorMap_assoc, ι_totalSwap c' β K' L' i j n h h',
    reassoc_of% ι_totalSwap c' β K L i j n h h', Linear.units_smul_comp, Linear.comp_units_smul,
    Linear.comp_units_smul, Category.assoc, ι_mapBifunctorMap]
  congr 1
  rw [reassoc_of% hg, reassoc_of% hf, reassoc_of% hn]

end MathlibExt.AlgebraicGeometry.MotivicCupSquare

end

/-! ## The diagonal of the reduced chains of a pointed space is symmetric up to homotopy

Suppose that the tensor product of Nisnevich sheaves is additive in both variables. Take a natural
exchange of its two factors which is its own inverse and which sends the tensor of two sections `x`
and `y` to that of `y` and `x`. Let `C(X)` be the reduced free complex of Nisnevich sheaves of a
pointed space `X` over a field. The chain map `C(X) ⟶ C(X) ⊗ C(X)` given by the diagonal of `X` and
by the Alexander–Whitney map is chain homotopic to its composition with the signed exchange of the
two factors.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicReducedDiagonal

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.CategoryTheory.MonoidalCategory
open FiniteTransferCycleModels NisnevichTransferModels EffectiveMotivicComplexModels
open PointedMotivicModels ReducedMotivicCohomologyModels MotivicRealizationComparisons
open PointedMotivicQuotients MotivicTensorOperations MotivicCohomologyProducts
open MotivicCycleProducts MotivicCupSquare MotivicCupSquare.Internal
open MathlibExt.SpectraSource (ReducedFreeModule)
open scoped Simplicial

variable {k : Type} [Field k]

section Diagonal

/- The diagonal of a presheaf of simplicial sets on simplices. -/
private theorem diagonal_eq_productSimplex (X : PointedSpaces (k := k)) (n : SimplexCategoryᵒᵖ)
    (U : (SmoothScheme k)ᵒᵖ) (x : (X.right.obj U).obj n) :
    ((prod.lift (𝟙 X.right) (𝟙 X.right)).app U).app n x = productSimplex X X n U x x := by
  let ev := (evaluation (SmoothScheme k)ᵒᵖ SSet.{1}).obj U
  let d : X.right.obj U ⟶ (prod X.right X.right).obj U := (prod.lift (𝟙 X.right) (𝟙 X.right)).app U
  let y := SSet.yonedaEquiv.symm x
  have hd {f : (prod X.right X.right) ⟶ X.right}
      (hf : prod.lift (𝟙 X.right) (𝟙 X.right) ≫ f = 𝟙 _) : d ≫ ev.map f = 𝟙 _ :=
    (ev.map_comp _ _).symm.trans ((congrArg ev.map hf).trans (ev.map_id _))
  have h₁ : y ≫ d = prod.lift y y ≫ (asIso (prodComparison ev X.right X.right)).inv := by
    rw [Iso.eq_comp_inv, asIso_hom]
    apply prod.hom_ext
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (y ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (d ≫ ·) (prodComparison_fst ev X.right X.right)).trans
          (hd (prod.lift_fst _ _))))).trans ?_
      exact (Category.comp_id y).trans (prod.lift_fst y y).symm
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (y ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (d ≫ ·) (prodComparison_snd ev X.right X.right)).trans
          (hd (prod.lift_snd _ _))))).trans ?_
      exact (Category.comp_id y).trans (prod.lift_snd y y).symm
  have h₂ : SSet.yonedaEquiv (y ≫ d) = d.app n x := by
    rw [SSet.yonedaEquiv_symm_comp]
    exact SSet.yonedaEquiv.apply_symm_apply _
  rw [productSimplex]
  exact h₂.symm.trans (congrArg SSet.yonedaEquiv h₁)

private theorem smashDiagonal_app (X : PointedSpaces (k := k)) (n : SimplexCategoryᵒᵖ)
    (U : (SmoothScheme k)ᵒᵖ) (x : (X.right.obj U).obj n) :
    (((smashDiagonal X).right.app U).app n) x =
      (((smashQuotient X X).app U).app n) (productSimplex X X n U x x) := by
  rw [← diagonal_eq_productSimplex]
  rfl

end Diagonal

variable [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] (F : ReducedFreeNisSystem k)

/- Maps of pointed spaces send generators of the reduced free sheaves to generators. -/
private theorem map_reducedGenerator {X Y : PointedSpaces (k := k)} (a : X ⟶ Y)
    (n : SimplexCategoryᵒᵖ)
    (U : (SmoothScheme k)ᵒᵖ) (t : ((𝟙_ (Spaces (k := k))).obj U).obj n)
    (x : (X.right.obj U).obj n) :
    (((reducedSimplicialFunctor F).map a).app n).hom.app U (reducedGenerator F X n U t x) =
      reducedGenerator F Y n U t (((a.right.app U).app n) x) := by
  have h₁ : ((F.functor.map a).app n).app U ((F.valueIso X n U t).inv (ReducedFreeModule.mk ℤ x)) =
      (F.valueIso Y n U t).inv (ReducedFreeModule.mk ℤ (((a.right.app U).app n) x)) :=
    ((F.valueIso Y n U t).hom_inv_id_apply _).symm.trans
      (congrArg (fun y => (F.valueIso Y n U t).inv y) (F.map_eq X Y a n U t x))
  have h₂ := congrArg (fun g => g.app U ((F.valueIso X n U t).inv (ReducedFreeModule.mk ℤ x)))
    ((sheafificationAdjunction (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)).unit.naturality
      ((F.functor.map a).app n))
  refine h₂.symm.trans ?_
  exact congrArg (fun y => ((sheafificationAdjunction (nisnevichTopology (k := k))
    (ModuleCat.{1} ℤ)).unit.app ((F.functor.obj Y).obj n)).app U y) h₁

variable (N : NisTensorSystem k) (M : ReducedSmashComultiplication N F)

/- The map of simplicial sheaves from the reduced free sheaf of `X` to its tensor square given
by the diagonal of `X`. -/
private def diagonalMap (X : PointedSpaces (k := k)) : (reducedSimplicialFunctor F).obj X ⟶
    simplicialTensor N ((reducedSimplicialFunctor F).obj X) ((reducedSimplicialFunctor F).obj X) :=
  (reducedSimplicialFunctor F).map (smashDiagonal X) ≫ M.map X X

private theorem diagonalMap_reducedGenerator (X : PointedSpaces (k := k)) (n : SimplexCategoryᵒᵖ)
    (U : (SmoothScheme k)ᵒᵖ) (t : ((𝟙_ (Spaces (k := k))).obj U).obj n)
    (x : (X.right.obj U).obj n) :
    ((diagonalMap F N M X).app n).hom.app U (reducedGenerator F X n U t x) =
      tensorElement N _ _ U (reducedGenerator F X n U t x) (reducedGenerator F X n U t x) := by
  change ((M.map X X).app n).hom.app U ((((reducedSimplicialFunctor F).map
    (smashDiagonal X)).app n).hom.app U (reducedGenerator F X n U t x)) = _
  rw [map_reducedGenerator, smashDiagonal_app]
  exact M.generator X X n U t x x

variable {N} {τ : N.functor ⟶ N.functor.flip}

-- In what follows `τ` is an exchange of the factors of the tensor product of Nisnevich sheaves
-- which sends the tensor of two sections `x` and `y` to that of `y` and `x`, and which is its own
-- inverse.
variable (hτ : ∀ (K L : NisModules (k := k)) (U : (SmoothScheme k)ᵒᵖ) (x : K.obj.obj U)
    (y : L.obj.obj U),
    ((τ.app K).app L).hom.app U (tensorElement N K L U x y) = tensorElement N L K U y x)
  (hτ' : ∀ K L : NisModules (k := k), (τ.app K).app L ≫ (τ.app L).app K = 𝟙 _)

include hτ in
/- The diagonal is symmetric before passing to chains. -/
private theorem diagonalMap_simplicialSwap (X : PointedSpaces (k := k)) :
    diagonalMap F N M X ≫ simplicialSwap τ ((reducedSimplicialFunctor F).obj X)
      ((reducedSimplicialFunctor F).obj X) = diagonalMap F N M X := by
  apply NatTrans.ext
  funext n
  apply WantedExt.AlgebraicGeometry.MotivicCanonicalPowerWanted.sheafGenerator_ext F X n
  intro U x
  change ((τ.app _).app _).hom.app U (((diagonalMap F N M X).app n).hom.app U _) =
    ((diagonalMap F N M X).app n).hom.app U _
  rw [diagonalMap_reducedGenerator, hτ]

-- In what follows the tensor product of Nisnevich sheaves is supposed additive in both variables.
variable [N.functor.Additive] [∀ H, (N.functor.obj H).Additive]

/- The composition of the diagonal, of the Alexander–Whitney map and of the signed exchange of
the factors is homotopic to that of the diagonal and of the Alexander–Whitney map. -/
private def alternatingDiagonalHomotopy (Z : EilenbergZilberModel N) (X : PointedSpaces (k := k)) :
    Homotopy ((AlgebraicTopology.alternatingFaceMapComplex _).map (diagonalMap F N M X) ≫
        Z.alexanderWhitney _ _ ≫ totalSwap (ComplexShape.down ℕ) τ
          (alternatingChains ((reducedSimplicialFunctor F).obj X))
          (alternatingChains ((reducedSimplicialFunctor F).obj X)))
      ((AlgebraicTopology.alternatingFaceMapComplex _).map (diagonalMap F N M X) ≫
        Z.alexanderWhitney _ _) :=
  (Homotopy.ofEq (by
    conv_lhs => rw [← diagonalMap_simplicialSwap F M hτ X, Functor.map_comp, Category.assoc])).trans
    ((nonempty_homotopy_alexanderWhitney τ hτ' Z ((reducedSimplicialFunctor F).obj X)
      ((reducedSimplicialFunctor F).obj X)).some.compLeft
        ((AlgebraicTopology.alternatingFaceMapComplex _).map (diagonalMap F N M X)))

/- The normalized Moore complex of the reduced free sheaves of a pointed space. -/
private abbrev normalizedChains (X : PointedSpaces (k := k)) : ChainComplex (NisModules (k := k)) ℕ
    :=
  (AlgebraicTopology.normalizedMooreComplex _).obj ((reducedSimplicialFunctor F).obj X)

/- The map from the normalized chains of a pointed space to their tensor square given by the
diagonal. -/
private def normalizedDiagonal (Z : EilenbergZilberModel N) (X : PointedSpaces (k := k)) :
    normalizedChains F X ⟶ chainTensor N (normalizedChains F X) (normalizedChains F X) :=
  (AlgebraicTopology.normalizedMooreComplex _).map (diagonalMap F N M X) ≫
    normalizedAlexanderWhitney N Z ((reducedSimplicialFunctor F).obj X)
      ((reducedSimplicialFunctor F).obj X)

omit [N.functor.Additive] [∀ H, (N.functor.obj H).Additive] in
private theorem mooreInclusion_naturality {K L : SimplicialObject (NisModules (k := k))} (f : K ⟶ L)
    :
    (AlgebraicTopology.normalizedMooreComplex _).map f ≫ mooreInclusion L =
      mooreInclusion K ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map f := by
  have h₁ := (CategoryTheory.Abelian.DoldKan.comparisonN
    (A := NisModules (k := k))).hom.naturality f
  have h₂ := (Idempotents.DoldKan.inclusionN (C := NisModules (k := k))).naturality f
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Idempotents.DoldKan.inclusionN.app L)
    h₁)).trans ((Category.assoc _ _ _).trans ((congrArg
      (CategoryTheory.Abelian.DoldKan.comparisonN.hom.app K ≫ ·) h₂).trans
        (Category.assoc _ _ _).symm))

private theorem normalizedDiagonal_eq (Z : EilenbergZilberModel N) (X : PointedSpaces (k := k)) :
    normalizedDiagonal F M Z X = mooreInclusion ((reducedSimplicialFunctor F).obj X) ≫
      ((AlgebraicTopology.alternatingFaceMapComplex _).map (diagonalMap F N M X) ≫
        Z.alexanderWhitney _ _) ≫ HomologicalComplex.mapBifunctorMap
          (mooreProjection ((reducedSimplicialFunctor F).obj X))
          (mooreProjection ((reducedSimplicialFunctor F).obj X)) N.functor
            (ComplexShape.down ℕ) := by
  rw [normalizedDiagonal, normalizedAlexanderWhitney, ← Category.assoc,
    mooreInclusion_naturality, Category.assoc, Category.assoc]

/- The diagonal of the normalized chains of a pointed space, followed by the exchange of the two
factors with its Koszul sign, is chain homotopic to the diagonal itself. -/
private def normalizedDiagonalHomotopy (Z : EilenbergZilberModel N) (X : PointedSpaces (k := k)) :
    Homotopy (normalizedDiagonal F M Z X ≫
      totalSwap (ComplexShape.down ℕ) τ (normalizedChains F X)
        (normalizedChains F X)) (normalizedDiagonal F M Z X) :=
  (Homotopy.ofEq (by
    rw [normalizedDiagonal_eq, Category.assoc, Category.assoc,
      totalSwap_naturality]
    simp only [Category.assoc])).trans
    ((((alternatingDiagonalHomotopy F M hτ hτ' Z X).compRight
      (HomologicalComplex.mapBifunctorMap
        (mooreProjection ((reducedSimplicialFunctor F).obj X))
        (mooreProjection ((reducedSimplicialFunctor F).obj X)) N.functor
          (ComplexShape.down ℕ))).compLeft
            (mooreInclusion ((reducedSimplicialFunctor F).obj X))).trans
              (Homotopy.ofEq (by exact (normalizedDiagonal_eq F M Z X).symm)))

/- The map from the reduced chains of a pointed space to their tensor square given by the
diagonal: the reduced chains of the diagonal, followed by the reduced smash map. -/
private def reducedDiagonal (Z : EilenbergZilberModel N) (V : NegativeTensorComparison N)
    (X : PointedSpaces (k := k)) : (reducedComplexFunctor F).obj X ⟶
      cochainTensor N ((reducedComplexFunctor F).obj X) ((reducedComplexFunctor F).obj X) :=
  (reducedComplexFunctor F).map (smashDiagonal X) ≫ reducedSmashMap N F M Z V X X

private theorem reducedDiagonal_eq (Z : EilenbergZilberModel N) (V : NegativeTensorComparison N)
    (X : PointedSpaces (k := k)) :
    reducedDiagonal F M Z V X = (negativeEmbedding.extendFunctor (NisModules (k := k))).map
      (normalizedDiagonal F M Z X) ≫
        (V.iso (normalizedChains F X) (normalizedChains F X)).inv := by
  have h : (negativeEmbedding.extendFunctor (NisModules (k := k))).map
      (normalizedDiagonal F M Z X) =
      (negativeEmbedding.extendFunctor (NisModules (k := k))).map
        ((AlgebraicTopology.normalizedMooreComplex _).map
          ((reducedSimplicialFunctor F).map (smashDiagonal X))) ≫
        (negativeEmbedding.extendFunctor (NisModules (k := k))).map
          ((AlgebraicTopology.normalizedMooreComplex _).map (M.map X X) ≫
            normalizedAlexanderWhitney N Z ((reducedSimplicialFunctor F).obj X)
              ((reducedSimplicialFunctor F).obj X)) := by
    rw [← Functor.map_comp, ← Category.assoc, ← Functor.map_comp]
    rfl
  rw [h, Category.assoc]
  rfl

private theorem reducedDiagonal_totalSwap (Z : EilenbergZilberModel N)
    (V : NegativeTensorComparison N) (X : PointedSpaces (k := k)) :
    reducedDiagonal F M Z V X ≫ totalSwap (ComplexShape.up ℤ) τ
      ((reducedComplexFunctor F).obj X) ((reducedComplexFunctor F).obj X) =
      (negativeEmbedding.extendFunctor (NisModules (k := k))).map (normalizedDiagonal F M Z X ≫
        totalSwap (ComplexShape.down ℕ) τ (normalizedChains F X)
          (normalizedChains F X)) ≫
        (V.iso (normalizedChains F X) (normalizedChains F X)).inv := by
  let K := normalizedChains F X
  have h : (V.iso K K).inv ≫ totalSwap (ComplexShape.up ℤ) τ
      (K.extend negativeEmbedding) (K.extend negativeEmbedding) =
      (negativeEmbedding.extendFunctor (NisModules (k := k))).map
        (totalSwap (ComplexShape.down ℕ) τ K K) ≫
          (V.iso K K).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← totalSwap_negativeTensor, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [reducedDiagonal_eq, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) h

/- **The diagonal of the reduced chains of a pointed space is symmetric up to homotopy.** Let
`C(X)` be the reduced free complex of Nisnevich sheaves of a pointed space `X` over a field. This is
a chain homotopy from the composition of the map `C(X) ⟶ C(X) ⊗ C(X)` given by the diagonal of `X`
with the exchange of the two factors, with its Koszul sign, to this map. -/
private def reducedDiagonalHomotopy (Z : EilenbergZilberModel N) (V : NegativeTensorComparison N)
    (X : PointedSpaces (k := k)) :
    Homotopy (reducedDiagonal F M Z V X ≫ totalSwap (ComplexShape.up ℤ) τ
       ((reducedComplexFunctor F).obj X) ((reducedComplexFunctor F).obj X))
        (reducedDiagonal F M Z V X) :=
  (Homotopy.ofEq (by exact reducedDiagonal_totalSwap F M Z V X)).trans
    ((((normalizedDiagonalHomotopy F M hτ hτ' Z X).extend negativeEmbedding).compRight
      (V.iso (normalizedChains F X) (normalizedChains F X)).inv).trans
        (Homotopy.ofEq (by exact (reducedDiagonal_eq F M Z V X).symm)))

end MathlibExt.AlgebraicGeometry.MotivicReducedDiagonal

end

/-! ## The exchange of the factors in the derived tensor product of Nisnevich sheaves

Suppose that the tensor product of Nisnevich sheaves of abelian groups on smooth schemes over a
field is additive in both variables. A natural exchange of its two factors gives an exchange of the
factors of the derived tensor product of two complexes, which is defined by K-flat resolutions. This
exchange is natural for all morphisms of the derived category, and it is compatible with the
exchange of the factors in the tensor product of complexes.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicDerivedSwap

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open FiniteTransferCycleModels NisnevichTransferModels EffectiveMotivicComplexModels
open MotivicCycleProducts MotivicTensorOperations MotivicCohomologyProducts
open MotivicCupSquare MotivicCupSquare.Internal

variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (N : NisTensorSystem k) [N.functor.Additive] [∀ F, (N.functor.obj F).Additive]
  (F : KFlatResolutionSystem N) (D : DerivedTensorSource N F)

attribute [local instance] HasDerivedCategory.standard

private theorem derivedTensorMap_id (X Y : DerivedCategory (NisModules (k := k))) :
    derivedTensorMap N F D (𝟙 X) (𝟙 Y) = 𝟙 _ := by
  rw [derivedTensorMap, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    NatTrans.id_app, Category.comp_id]

/- The derived tensor product of Nisnevich sheaves of abelian groups is compatible with
compositions in both variables: `(a ≫ a') ⊗ (b ≫ b')` is `a ⊗ b` followed by `a' ⊗ b'`, for
morphisms of the derived category. -/
private theorem derivedTensorMap_comp {X X' X'' Y Y' Y'' : DerivedCategory (NisModules (k := k))}
    (a : X ⟶ X') (a' : X' ⟶ X'') (b : Y ⟶ Y') (b' : Y' ⟶ Y'') :
    derivedTensorMap N F D (a ≫ a') (b ≫ b') =
      derivedTensorMap N F D a b ≫ derivedTensorMap N F D a' b' := by
  rw [derivedTensorMap, derivedTensorMap, derivedTensorMap, Functor.map_comp, Functor.map_comp,
    NatTrans.comp_app, Category.assoc, Category.assoc, NatTrans.naturality_assoc]

private theorem derivedTensorMap_realization {X X' Y Y' : CochainComplex (NisModules (k := k)) ℤ}
    (a : X ⟶ X') (b : Y ⟶ Y') :
    derivedTensorMap N F D (DerivedCategory.Q.map a) (DerivedCategory.Q.map b) ≫
        (D.realization X' Y').hom =
      (D.realization X Y).hom ≫ DerivedCategory.Q.map (HomologicalComplex.mapBifunctorMap
        (F.functor.map a) (F.functor.map b) N.functor (ComplexShape.up ℤ)) := by
  rw [derivedTensorMap, Category.assoc]
  exact D.naturality X Y X' Y' a b

private theorem realization_inv_derivedTensorMap
    {X X' Y Y' : CochainComplex (NisModules (k := k)) ℤ}
    (a : X ⟶ X') (b : Y ⟶ Y') :
    (D.realization X Y).inv ≫
        derivedTensorMap N F D (DerivedCategory.Q.map a) (DerivedCategory.Q.map b) =
      DerivedCategory.Q.map (HomologicalComplex.mapBifunctorMap (F.functor.map a)
        (F.functor.map b) N.functor (ComplexShape.up ℤ)) ≫ (D.realization X' Y').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, derivedTensorMap_realization]

variable (τ : N.functor ⟶ N.functor.flip)

/- The exchange of the factors in the derived tensor product of two complexes of Nisnevich sheaves
of abelian groups, given by the exchange of the factors, with its Koszul sign, in the tensor product
of their K-flat resolutions. -/
private def derivedSwap (X Y : CochainComplex (NisModules (k := k)) ℤ) :
    (D.functor.obj (DerivedCategory.Q.obj X)).obj (DerivedCategory.Q.obj Y) ⟶
      (D.functor.obj (DerivedCategory.Q.obj Y)).obj (DerivedCategory.Q.obj X) :=
  (D.realization X Y).hom ≫ DerivedCategory.Q.map (totalSwap
    (ComplexShape.up ℤ) τ (F.functor.obj X) (F.functor.obj Y)) ≫
      (D.realization Y X).inv

/- The exchange of the factors is natural for two morphisms of complexes. -/
private theorem derivedTensorMap_Q_derivedSwap {X X' Y Y' : CochainComplex (NisModules (k := k)) ℤ}
    (a : X ⟶ X') (b : Y ⟶ Y') :
    derivedTensorMap N F D (DerivedCategory.Q.map a) (DerivedCategory.Q.map b) ≫
        derivedSwap N F D τ X' Y' =
      derivedSwap N F D τ X Y ≫
        derivedTensorMap N F D (DerivedCategory.Q.map b) (DerivedCategory.Q.map a) := by
  rw [derivedSwap, derivedSwap, ← Category.assoc, derivedTensorMap_realization, Category.assoc,
    Category.assoc, Category.assoc, realization_inv_derivedTensorMap, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, totalSwap_naturality]

/- **The exchange of the factors is natural for two morphisms of the derived category.** Let `X`,
`X'`, `Y` and `Y'` be complexes of Nisnevich sheaves of abelian groups on smooth schemes over a
field, and let `u : X ⟶ X'` and `v : Y ⟶ Y'` be morphisms of the derived category. Then `u ⊗ v`
followed by the exchange of the factors of the derived tensor product of `X'` and `Y'` is the
exchange of the factors of that of `X` and `Y` followed by `v ⊗ u`. -/
private theorem derivedTensorMap_derivedSwap {X X' Y Y' : CochainComplex (NisModules (k := k)) ℤ}
    (u : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj X')
    (v : DerivedCategory.Q.obj Y ⟶ DerivedCategory.Q.obj Y') :
    derivedTensorMap N F D u v ≫ derivedSwap N F D τ X' Y' =
      derivedSwap N F D τ X Y ≫ derivedTensorMap N F D v u := by
  obtain ⟨X₁, s, _, g, rfl⟩ := DerivedCategory.right_fac u
  obtain ⟨Y₁, t, _, h, rfl⟩ := DerivedCategory.right_fac v
  have h₁ : derivedTensorMap N F D (inv (DerivedCategory.Q.map s)) (inv (DerivedCategory.Q.map t)) ≫
      derivedTensorMap N F D (DerivedCategory.Q.map s) (DerivedCategory.Q.map t) = 𝟙 _ := by
    rw [← derivedTensorMap_comp, IsIso.inv_hom_id, IsIso.inv_hom_id, derivedTensorMap_id]
  have h₂ : derivedTensorMap N F D (inv (DerivedCategory.Q.map s)) (inv (DerivedCategory.Q.map t)) ≫
      derivedSwap N F D τ X₁ Y₁ = derivedSwap N F D τ X Y ≫
        derivedTensorMap N F D (inv (DerivedCategory.Q.map t)) (inv (DerivedCategory.Q.map s)) := by
    rw [← Category.comp_id (_ ≫ derivedSwap N F D τ X₁ Y₁)]
    have h₃ : derivedTensorMap N F D (DerivedCategory.Q.map t) (DerivedCategory.Q.map s) ≫
        derivedTensorMap N F D (inv (DerivedCategory.Q.map t)) (inv (DerivedCategory.Q.map s)) =
          𝟙 _ := by
      rw [← derivedTensorMap_comp, IsIso.hom_inv_id, IsIso.hom_inv_id, derivedTensorMap_id]
    rw [← h₃, Category.assoc, ← Category.assoc (derivedSwap N F D τ X₁ Y₁),
      ← derivedTensorMap_Q_derivedSwap, Category.assoc, ← Category.assoc, h₁, Category.id_comp]
  rw [derivedTensorMap_comp, derivedTensorMap_comp, Category.assoc, derivedTensorMap_Q_derivedSwap,
    ← Category.assoc, h₂, Category.assoc]

/- Let `X` and `Y` be complexes of Nisnevich sheaves of abelian groups on smooth schemes over a
field. The canonical maps from the derived tensor products to the tensor products of complexes carry
the exchange of the factors of the derived tensor product of `X` and `Y` to the exchange of the
factors of the tensor product of complexes, with its Koszul sign. -/
private theorem derivedSwap_tensorComparison (X Y : CochainComplex (NisModules (k := k)) ℤ) :
    derivedSwap N F D τ X Y ≫ tensorComparison N F D Y X =
      tensorComparison N F D X Y ≫ DerivedCategory.Q.map
        (totalSwap (ComplexShape.up ℤ) τ X Y) := by
  rw [derivedSwap, tensorComparison, tensorComparison, Category.assoc, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun f => (D.realization X Y).hom ≫ DerivedCategory.Q.map f)
    (totalSwap_naturality (ComplexShape.up ℤ) τ
      (F.augmentation.app X) (F.augmentation.app Y)).symm

end MathlibExt.AlgebraicGeometry.MotivicDerivedSwap

end

/-! ## The cup square -/

set_option backward.isDefEq.respectTransparency false

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicCupSquare

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open FiniteTransferCycleModels FiniteTransferProductModels
open NisnevichTransferModels MotivicStandardSchemes
open EffectiveMotivicComplexModels PointedMotivicModels
open ReducedMotivicCohomologyModels MotivicRealizationComparisons
open MotivicCycleProducts MotivicTensorOperations PointedMotivicQuotients
open MotivicCohomologyProducts MotivicReducedDiagonal MotivicDerivedSwap
open MotivicCupSquare.Internal

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (N : NisTensorSystem k) [N.functor.Additive]
  [∀ H, (N.functor.obj H).Additive]
  {D₀ : CompositionSystem k} {G : GraphSystem k}
  [CorrespondenceLaws D₀ G] [CorrespondenceAdditivity D₀ G]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D₀ G P E} {A : StandardSchemes P}
  {R : RepresentableSystem D₀ G} {S : TransferSheafificationModel D₀ G}
  {T : CycleComplexSystem (D := D₀) (G := G) (P := P) (E := E)
    (C := C) (A := A) (R := R)}
  (B : CoefficientComplexSystem (D := D₀) (G := G) (P := P) (E := E)
    (C := C) (A := A) (R := R) (S := S) T N)
  {J : TorusConcatenation A}
  {M₀ : SingularCycleProduct (S := S) N T J} {Z : EilenbergZilberModel N}
  {V : NegativeTensorComparison N}
  (L : CoefficientMultiplicationSystem N T B M₀ Z V)
  (F : KFlatResolutionSystem N) (D : DerivedTensorSource N F)
  (H : DerivedTensorShifts N F D) (R₁ : ReducedFreeNisSystem k)
  (M : ReducedSmashComultiplication N R₁)

attribute [local instance] HasDerivedCategory.standard

/- Let `K ⊗ K ⟶ K'` be a product which is homotopic to its composition with the signed exchange of
the factors. In the derived category, the signed exchange of the factors multiplies the product
`K⟦p⟧ ⊗ K⟦p⟧ ⟶ K'⟦p + p⟧` deduced from it by `(-1) ^ p`. -/
private theorem Q_map_totalSwap_shifted (τ : N.functor ⟶ N.functor.flip)
    {K K' : CochainComplex (NisModules (k := k)) ℤ}
    (m : cochainTensor N K K ⟶ K') (h : Nonempty (Homotopy
      (totalSwap (ComplexShape.up ℤ) τ K K ≫ m) m)) (p : ℤ) :
    DerivedCategory.Q.map (totalSwap (ComplexShape.up ℤ) τ
        (K⟦p⟧) (K⟦p⟧)) ≫
        DerivedCategory.Q.map ((tensorShiftIso N K K p p).hom ≫ m⟦p + p⟧') =
      ((p.negOnePow : ℤˣ) : ℤ) •
        DerivedCategory.Q.map ((tensorShiftIso N K K p p).hom ≫ m⟦p + p⟧') := by
  obtain ⟨h⟩ := h
  have h₁ := totalSwap_tensorShiftIso N τ K p
  rw [Int.negOnePow_mul_self, Units.smul_def] at h₁
  rw [← Functor.map_comp, ← Category.assoc, h₁, Preadditive.zsmul_comp, Functor.map_zsmul,
    Category.assoc, ← Functor.map_comp]
  exact congrArg (((p.negOnePow : ℤˣ) : ℤ) • ·)
    (DerivedCategory.Q_map_eq_of_homotopy _ ((h.shift (p + p)).compLeft _))

/- If `d` is invariant under `t`, and `t` multiplies `m` by an integer, then the composition of
`d` and `m` is multiplied by this integer. -/
private theorem comp_eq_zsmul_comp {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] {X Y Z : 𝒞} {d : X ⟶ Y}
    {t : Y ⟶ Y} {m : Y ⟶ Z} {a : ℤ} (hd : d ≫ t = d) (hm : t ≫ m = a • m) :
    d ≫ m = a • d ≫ m := by
  conv_lhs => rw [← hd, Category.assoc, hm, Preadditive.comp_zsmul]

/- A class of bidegree `(p, q)` in reduced motivic cohomology, as a morphism of the derived
category to the image of the coefficient complex shifted by `p`. -/
private def shiftedClass {X : PointedSpaces (k := k)} {p q : ℤ} {A₁ : ModuleCat.{1} ℤ}
    (u : ReducedCohomology B R₁ X p q A₁) :
    DerivedCategory.Q.obj ((reducedComplexFunctor R₁).obj X) ⟶
      DerivedCategory.Q.obj (((B.weightFunctor q).obj A₁)⟦p⟧) :=
  u ≫ (DerivedCategory.Q.commShiftIso p).inv.app _

/- The morphism given by the diagonal of `X` and by two classes, with values in the tensor
product of the shifted coefficient complexes. -/
private def diagonalProduct (hF : IsFreeTensorComparison N F D R₁) {X : PointedSpaces (k := k)}
    {p q r s : ℤ} {A₁ A₂ : ModuleCat.{1} ℤ} (u : ReducedCohomology B R₁ X p q A₁)
    (v : ReducedCohomology B R₁ X r s A₂) :
    DerivedCategory.Q.obj ((reducedComplexFunctor R₁).obj X) ⟶
      DerivedCategory.Q.obj (cochainTensor N (((B.weightFunctor q).obj A₁)⟦p⟧)
        (((B.weightFunctor s).obj A₂)⟦r⟧)) :=
  letI := hF X X
  DerivedCategory.Q.map (reducedDiagonal R₁ M Z V X) ≫
    inv (tensorComparison N F D ((reducedComplexFunctor R₁).obj X)
      ((reducedComplexFunctor R₁).obj X)) ≫
    derivedTensorMap N F D (shiftedClass N B R₁ u) (shiftedClass N B R₁ v) ≫
    tensorComparison N F D (((B.weightFunctor q).obj A₁)⟦p⟧) (((B.weightFunctor s).obj A₂)⟦r⟧)

/- The cup product of two classes, with the shifts carried by complexes. -/
private theorem cup_eq (hF : IsFreeTensorComparison N F D R₁) (X : PointedSpaces (k := k))
    (p q r s : ℤ) (A₁ A₂ A₃ : ModuleCat.{1} ℤ) (μ : TensorProduct ℤ A₁ A₂ →ₗ[ℤ] A₃)
    (u : ReducedCohomology B R₁ X p q A₁) (v : ReducedCohomology B R₁ X r s A₂) :
    cup N B L F D H R₁ M hF X p q r s A₁ A₂ A₃ μ u v =
      diagonalProduct (Z := Z) (V := V) N B F D R₁ M hF u v ≫
        DerivedCategory.Q.map ((tensorShiftIso N ((B.weightFunctor q).obj A₁)
          ((B.weightFunctor s).obj A₂) p r).hom ≫ (L.map A₁ A₂ A₃ μ q s)⟦p + r⟧') ≫
        (DerivedCategory.Q.commShiftIso (p + r)).hom.app _ := by
  let := hF X X
  have h₁ := H.normalization ((B.weightFunctor q).obj A₁) ((B.weightFunctor s).obj A₂) p r
  have h₂ : derivedTensorMap N F D (shiftedClass N B R₁ u) (shiftedClass N B R₁ v) =
      derivedTensorMap N F D u v ≫ derivedTensorMap N F D
        ((DerivedCategory.Q.commShiftIso p).inv.app ((B.weightFunctor q).obj A₁))
        ((DerivedCategory.Q.commShiftIso r).inv.app ((B.weightFunctor s).obj A₂)) :=
    derivedTensorMap_comp N F D _ _ _ _
  have h₃ := DerivedCategory.Q.commShiftIso_hom_naturality (L.map A₁ A₂ A₃ μ q s) (p + r)
  have h₄ : cup N B L F D H R₁ M hF X p q r s A₁ A₂ A₃ μ u v =
      DerivedCategory.Q.map (reducedDiagonal R₁ M Z V X) ≫
        inv (tensorComparison N F D ((reducedComplexFunctor R₁).obj X)
          ((reducedComplexFunctor R₁).obj X)) ≫ derivedTensorMap N F D u v ≫
        (H.iso (DerivedCategory.Q.obj ((B.weightFunctor q).obj A₁))
          (DerivedCategory.Q.obj ((B.weightFunctor s).obj A₂)) p r).hom ≫
        (derivedCoefficientMultiplication N T B L F D A₁ A₂ A₃ μ q s)⟦p + r⟧' := by
    unfold cup externalCup ReducedMotivicCohomologyModels.pullback reducedDiagonal
    rw [Functor.map_comp, Category.assoc]
    rfl
  rw [h₄, diagonalProduct, derivedCoefficientMultiplication, Functor.map_comp, reassoc_of% h₁, h₂]
  simp only [Category.assoc, Functor.map_comp]
  rw [h₃]

/- The product given by the diagonal and by one class is invariant under the exchange of the
factors. -/
private theorem diagonalProduct_totalSwap (hF : IsFreeTensorComparison N F D R₁)
    {τ : N.functor ⟶ N.functor.flip}
    (hτ : ∀ (K L : NisModules (k := k)) (U : (SmoothScheme k)ᵒᵖ) (x : K.obj.obj U)
      (y : L.obj.obj U),
      ((τ.app K).app L).hom.app U (tensorElement N K L U x y) = tensorElement N L K U y x)
    (hτ' : ∀ K L : NisModules (k := k), (τ.app K).app L ≫ (τ.app L).app K = 𝟙 _)
    {X : PointedSpaces (k := k)} {p q : ℤ} {A₁ : ModuleCat.{1} ℤ}
    (u : ReducedCohomology B R₁ X p q A₁) :
    diagonalProduct (Z := Z) (V := V) N B F D R₁ M hF u u ≫ DerivedCategory.Q.map
        (totalSwap (ComplexShape.up ℤ) τ
          (((B.weightFunctor q).obj A₁)⟦p⟧) (((B.weightFunctor q).obj A₁)⟦p⟧)) =
      diagonalProduct (Z := Z) (V := V) N B F D R₁ M hF u u := by
  let := hF X X
  have h₁ : DerivedCategory.Q.map (reducedDiagonal R₁ M Z V X) ≫ DerivedCategory.Q.map
      (totalSwap (ComplexShape.up ℤ) τ
        ((reducedComplexFunctor R₁).obj X) ((reducedComplexFunctor R₁).obj X)) =
      DerivedCategory.Q.map (reducedDiagonal R₁ M Z V X) := by
    rw [← Functor.map_comp]
    exact DerivedCategory.Q_map_eq_of_homotopy _ (reducedDiagonalHomotopy R₁ M hτ hτ' Z V X)
  have h₂ : inv (tensorComparison N F D ((reducedComplexFunctor R₁).obj X)
      ((reducedComplexFunctor R₁).obj X)) ≫ derivedSwap N F D τ _ _ =
      DerivedCategory.Q.map (totalSwap (ComplexShape.up ℤ) τ
        ((reducedComplexFunctor R₁).obj X) ((reducedComplexFunctor R₁).obj X)) ≫
          inv (tensorComparison N F D ((reducedComplexFunctor R₁).obj X)
            ((reducedComplexFunctor R₁).obj X)) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, derivedSwap_tensorComparison]
  rw [diagonalProduct, Category.assoc, Category.assoc, Category.assoc,
    ← derivedSwap_tensorComparison, ← Category.assoc (derivedTensorMap N F D _ _),
    derivedTensorMap_derivedSwap, Category.assoc, reassoc_of% h₂, reassoc_of% h₁]

/-- **The cup square of a class of degree `p` is `(-1) ^ p` times itself.** Consider motivic
cohomology over a field `k`, for motivic interface data such that the tensor product of Nisnevich
sheaves is additive in both variables and that the comparison map from the derived to the ordinary
tensor product of the reduced free complexes of two pointed spaces is always an isomorphism. Let
`μ : A ⊗ A ⟶ A'` be a symmetric bilinear map of abelian groups, and let `u` be a class of bidegree
`(p, q)` in the reduced motivic cohomology of a pointed space `X` with coefficients in `A`. Then the
cup product `u ∪ u` given by `μ` is equal to `(-1) ^ p` times itself.

Source: [V. Voevodsky, *Reduced power operations in motivic cohomology*
(§2, v1)][Voevodsky2001ReducedPowerOperations] (not read; unverified). The graded commutativity of
the motivic cup product is formalized here for two equal classes. -/
theorem cup_self (hF : IsFreeTensorComparison N F D R₁) (X : PointedSpaces (k := k))
    (p q : ℤ) (A₁ A₂ : ModuleCat.{1} ℤ) (μ : TensorProduct ℤ A₁ A₁ →ₗ[ℤ] A₂)
    (hμ : ∀ a b : A₁, μ (TensorProduct.tmul ℤ a b) = μ (TensorProduct.tmul ℤ b a))
    (u : ReducedCohomology B R₁ X p q A₁) :
    cup N B L F D H R₁ M hF X p q p q A₁ A₁ A₂ μ u u =
      ((p.negOnePow : ℤˣ) : ℤ) • cup N B L F D H R₁ M hF X p q p q A₁ A₁ A₂ μ u u := by
  obtain ⟨τ, hτ, hτ', h⟩ := exists_exchange N B L
  have h₁ := Q_map_totalSwap_shifted N τ (L.map A₁ A₁ A₂ μ q q) (h A₁ A₂ μ hμ q) p
  have h₂ := comp_eq_zsmul_comp
    (diagonalProduct_totalSwap (Z := Z) (V := V) N B F D R₁ M hF hτ hτ' u) h₁
  rw [cup_eq, ← Category.assoc, ← Preadditive.zsmul_comp, ← h₂]

/-- **The cup square of a class of odd degree vanishes when an odd integer annihilates the
coefficients.** Consider motivic cohomology over a field `k`, for motivic interface data such that
the tensor product of Nisnevich sheaves is additive in both variables and that the comparison map
from the derived to the ordinary tensor product of the reduced free complexes of two pointed spaces
is always an isomorphism. Let `μ : A ⊗ A ⟶ A'` be a symmetric bilinear map of abelian groups, where
`A'` is annihilated by an odd integer, and let `u` be a class of bidegree `(p, q)`, with `p` odd, in
the reduced motivic cohomology of a pointed space `X` with coefficients in `A`. Then the cup product
`u ∪ u` given by `μ` is zero.

Source: [V. Voevodsky, *Reduced power operations in motivic cohomology*
(§2, v1)][Voevodsky2001ReducedPowerOperations] (not read; unverified). This consequence of the
graded commutativity of the motivic cup product is formalized here. -/
theorem cup_self_eq_zero (hF : IsFreeTensorComparison N F D R₁) (X : PointedSpaces (k := k))
    (p q : ℤ) (A₁ A₂ : ModuleCat.{1} ℤ) (μ : TensorProduct ℤ A₁ A₁ →ₗ[ℤ] A₂)
    (hμ : ∀ a b : A₁, μ (TensorProduct.tmul ℤ a b) = μ (TensorProduct.tmul ℤ b a))
    (u : ReducedCohomology B R₁ X p q A₁) (hp : Odd p) {m : ℤ} (hm : Odd m)
    (hA : ∀ a : A₂, m • a = 0) : cup N B L F D H R₁ M hF X p q p q A₁ A₁ A₂ μ u u = 0 := by
  have h₁ := cup_self N B L F D H R₁ M hF X p q A₁ A₂ μ hμ u
  rw [Int.negOnePow_odd _ hp, Units.val_neg, Units.val_one, neg_one_zsmul] at h₁
  have h₂ : m • 𝟙 ((DerivedCategory.Q.obj ((B.weightFunctor (q + q)).obj A₂))⟦p + p⟧) = 0 := by
    have h := congrArg (fun f => (DerivedCategory.Q.map f)⟦p + p⟧')
      (zsmul_id_weightFunctor N B (q + q) A₂ m hA)
    rwa [Functor.map_zsmul, Functor.map_zsmul, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, Functor.map_zero, Functor.map_zero] at h
  generalize cup N B L F D H R₁ M hF X p q p q A₁ A₁ A₂ μ u u = c at h₁ ⊢
  have h₃ : m • c = 0 := by
    rw [← Category.comp_id (m • c), Preadditive.zsmul_comp, ← Preadditive.comp_zsmul, h₂,
      comp_zero]
  obtain ⟨n, rfl⟩ := hm
  have h₄ : (2 : ℤ) • c = 0 := by
    rw [two_zsmul]
    nth_rw 1 [h₁]
    exact neg_add_cancel c
  rwa [add_smul, one_smul, mul_comm, mul_smul, h₄, smul_zero, zero_add] at h₃

/-- **The cup square of a class of odd degree vanishes when the coefficient ring has odd
characteristic.** Consider motivic cohomology over a field `k`, for motivic interface data such that
the tensor product of Nisnevich sheaves is additive in both variables and that the comparison map
from the derived to the ordinary tensor product of the reduced free complexes of two pointed spaces
is always an isomorphism. Let `R` be a commutative ring of odd characteristic, and let `u` be a
class of bidegree `(p, q)`, with `p` odd, in the reduced motivic cohomology of a pointed space `X`
with coefficients in `R`. Then `u ∪ u = 0`.

Source: [V. Voevodsky, *Reduced power operations in motivic cohomology*
(§2, v1)][Voevodsky2001ReducedPowerOperations] (not read; unverified). This consequence of the
graded commutativity of the motivic cup product is formalized here. -/
theorem cupRing_self_eq_zero (hF : IsFreeTensorComparison N F D R₁) (R₂ : Type 1) [CommRing R₂]
    (n : ℕ) [CharP R₂ n] (hn : Odd n) (X : PointedSpaces (k := k)) (p q : ℤ) (hp : Odd p)
    (u : ReducedCohomology B R₁ X p q (ModuleCat.of ℤ R₂)) :
    cupRing N B L F D H R₁ M hF R₂ X p q p q u u = 0 := by
  refine cup_self_eq_zero N B L F D H R₁ M hF X p q (ModuleCat.of ℤ R₂) (ModuleCat.of ℤ R₂)
    (ringCoefficientMultiplication R₂) (fun a b => ?_) u hp (m := (n : ℤ)) (by exact_mod_cast hn)
    fun a => ?_
  · exact mul_comm (a : R₂) b
  · change (n : ℤ) • (a : R₂) = 0
    rw [zsmul_eq_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]

end MathlibExt.AlgebraicGeometry.MotivicCupSquare
