/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.CategoryHomology.BarSimplicial

/-!
# Functoriality of coefficient category bars

A natural transformation of coefficient functors gives maps of bar objects,
simplicial bars, normalized bar complexes and category homology with
coefficients. Their identity and composition laws follow from the coproduct
coordinates. The normalized-complex and homology constructions retain their
abelian coefficient-category hypotheses.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits CategoryTheory.nerve

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.CategoryHomology

variable {C : Type u₁} [Category.{v₁} C]
  {A : Type u₂} [Category.{v₂} A]
  [HasCoproducts.{max u₁ v₁} A]
  {M N P : CategoryTheory.Functor C A}

/-- The degree-`n` coproduct map induced by `α : M ⟶ N` keeps each chain index
`F : ComposableArrows C n` and applies `α.app F.left` to its coefficient. Its summand
formula is `coefficientBarι M F ≫ coefficientBarMap α n = α.app F.left ≫ coefficientBarι N F`. -/
noncomputable def coefficientBarMap (α : M ⟶ N) (n : ℕ) :
    coefficientBarObj M n ⟶ coefficientBarObj N n :=
  Limits.Sigma.map (f := coefficientBarFamily N n)
    (g := coefficientBarFamily M n) (fun F ↦ α.app F.left)

/-- For `F : ComposableArrows C n`, the coefficient map acts on the `F`-summand
at the left endpoint: `coefficientBarι M F ≫ coefficientBarMap α n =
α.app F.left ≫ coefficientBarι N F`. -/
@[reassoc (attr := simp)]
theorem coefficientBarι_map (α : M ⟶ N) {n : ℕ}
    (F : ComposableArrows C n) :
    coefficientBarι M F ≫ coefficientBarMap α n =
      α.app F.left ≫ coefficientBarι N F := by
  dsimp only [coefficientBarι, coefficientBarMap]
  exact Sigma.ι_map (fun F : ComposableArrows C n ↦ α.app F.left) F

/-- In degree `n`, the identity transformation induces the identity map:
`coefficientBarMap (𝟙 M) n = 𝟙 (coefficientBarObj M n)`. -/
@[simp]
theorem coefficientBarMap_id (n : ℕ) :
    coefficientBarMap (𝟙 M) n = 𝟙 _ := by
  change Limits.Sigma.map (fun F : ComposableArrows C n ↦ 𝟙 (M.obj F.left)) = 𝟙 _
  exact Limits.Sigma.map_id

/-- For `α : M ⟶ N` and `β : N ⟶ P`, the degree-`n` map of their composite is
`coefficientBarMap (α ≫ β) n = coefficientBarMap α n ≫ coefficientBarMap β n`. -/
@[simp]
theorem coefficientBarMap_comp (α : M ⟶ N) (β : N ⟶ P) (n : ℕ) :
    coefficientBarMap (α ≫ β) n =
      coefficientBarMap α n ≫ coefficientBarMap β n := by
  change Limits.Sigma.map (fun F : ComposableArrows C n ↦ α.app F.left ≫ β.app F.left) =
    Limits.Sigma.map (fun F : ComposableArrows C n ↦ α.app F.left) ≫
      Limits.Sigma.map (fun F : ComposableArrows C n ↦ β.app F.left)
  exact (Limits.Sigma.map_comp_map
    (fun F : ComposableArrows C n ↦ β.app F.left)
    (fun F : ComposableArrows C n ↦ α.app F.left)).symm

/-- Let `M,N : C → A` be covariant coefficient functors, with `A` admitting the
chain-indexed coproducts. A natural transformation `α : M → N` commutes with the bar map
of every simplex arrow `f : Δ → Δ'`: coefficient transport in degree `Δ.len` followed by
reindexing equals reindexing followed by coefficient transport in degree `Δ'.len`. -/
theorem coefficientBarMap_naturality_simplex (α : M ⟶ N)
    {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ') :
    coefficientBarMap α Δ.unop.len ≫ coefficientBarSimplexMap N f =
      coefficientBarSimplexMap M f ≫ coefficientBarMap α Δ'.unop.len := by
  apply coefficientBar_hom_ext M
  intro F
  have hN : coefficientBarι N F ≫ coefficientBarSimplexMap N f =
      N.map (nerve.mapLeftHom f F) ≫ coefficientBarι N ((nerve C).map f F) :=
    coefficientBarι_simplexMap (Δ := Δ) (Δ' := Δ') N f F
  have hα : coefficientBarι M ((nerve C).map f F) ≫
      coefficientBarMap α Δ'.unop.len =
        α.app ((nerve C).map f F).left ≫ coefficientBarι N ((nerve C).map f F) :=
    coefficientBarι_map α ((nerve C).map f F)
  have hNat : α.app F.left ≫ N.map (nerve.mapLeftHom f F) =
      M.map (nerve.mapLeftHom f F) ≫ α.app ((nerve C).map f F).left :=
    (α.naturality (nerve.mapLeftHom f F)).symm
  calc
    coefficientBarι M F ≫ coefficientBarMap α Δ.unop.len ≫
        coefficientBarSimplexMap N f =
          α.app F.left ≫ coefficientBarι N F ≫ coefficientBarSimplexMap N f :=
      coefficientBarι_map_assoc α F (coefficientBarSimplexMap N f)
    _ = α.app F.left ≫
        (N.map (nerve.mapLeftHom f F) ≫ coefficientBarι N ((nerve C).map f F)) :=
      congrArg (fun k : N.obj F.left ⟶ coefficientBarObj N Δ'.unop.len =>
        α.app F.left ≫ k) hN
    _ = (α.app F.left ≫ N.map (nerve.mapLeftHom f F)) ≫
        coefficientBarι N ((nerve C).map f F) := (Category.assoc _ _ _).symm
    _ = (M.map (nerve.mapLeftHom f F) ≫ α.app ((nerve C).map f F).left) ≫
        coefficientBarι N ((nerve C).map f F) :=
      congrArg (fun k : M.obj F.left ⟶ N.obj ((nerve C).map f F).left =>
        k ≫ coefficientBarι N ((nerve C).map f F)) hNat
    _ = M.map (nerve.mapLeftHom f F) ≫
        (α.app ((nerve C).map f F).left ≫ coefficientBarι N ((nerve C).map f F)) :=
      Category.assoc _ _ _
    _ = M.map (nerve.mapLeftHom f F) ≫
        (coefficientBarι M ((nerve C).map f F) ≫ coefficientBarMap α Δ'.unop.len) :=
      congrArg (fun k : M.obj ((nerve C).map f F).left ⟶
          coefficientBarObj N Δ'.unop.len => M.map (nerve.mapLeftHom f F) ≫ k) hα.symm
    _ = coefficientBarι M F ≫ coefficientBarSimplexMap M f ≫
        coefficientBarMap α Δ'.unop.len :=
      (coefficientBarι_simplexMap_assoc (Δ := Δ) (Δ' := Δ') M f F
        (coefficientBarMap α Δ'.unop.len)).symm

/-- For `i : Fin (n + 2)`, coefficient transport commutes with the `i`-th face:
`coefficientBarMap α (n + 1) ≫ coefficientBarFace N i =
coefficientBarFace M i ≫ coefficientBarMap α n`. -/
theorem coefficientBarMap_naturality_face (α : M ⟶ N)
    {n : ℕ} (i : Fin (n + 2)) :
    coefficientBarMap α (n + 1) ≫ coefficientBarFace N i =
      coefficientBarFace M i ≫ coefficientBarMap α n := by
  exact coefficientBarMap_naturality_simplex α (SimplexCategory.δ i).op

/-- For `i : Fin (n + 1)`, coefficient transport commutes with the `i`-th degeneracy:
`coefficientBarMap α n ≫ coefficientBarDegeneracy N i =
coefficientBarDegeneracy M i ≫ coefficientBarMap α (n + 1)`. -/
theorem coefficientBarMap_naturality_degeneracy (α : M ⟶ N)
    {n : ℕ} (i : Fin (n + 1)) :
    coefficientBarMap α n ≫ coefficientBarDegeneracy N i =
      coefficientBarDegeneracy M i ≫ coefficientBarMap α (n + 1) := by
  exact coefficientBarMap_naturality_simplex α (SimplexCategory.σ i).op

/-- The simplicial-data morphism induced by `α : M ⟶ N`, whose degree-`n`
component is `coefficientBarMap α n`; it keeps the chain and acts by `α.app F.left`
on each summand. Its face and degeneracy squares are the coefficient naturality laws. -/
noncomputable def coefficientBarDataMap (α : M ⟶ N) :
    coefficientBarData M ⟶ coefficientBarData N where
  app := coefficientBarMap α
  w_δ := coefficientBarMap_naturality_face α
  w_σ := coefficientBarMap_naturality_degeneracy α

/-- The morphism of coefficient simplicial data induced by an identity is the identity. -/
@[simp]
theorem coefficientBarDataMap_id :
    coefficientBarDataMap (𝟙 M) = 𝟙 _ := by
  apply SimplicialObject.Data.Hom.ext
  intro n
  exact coefficientBarMap_id n

/-- Composition of coefficient natural transformations induces composition of their simplicial
data morphisms. -/
@[simp]
theorem coefficientBarDataMap_comp (α : M ⟶ N) (β : N ⟶ P) :
    coefficientBarDataMap (α ≫ β) =
      coefficientBarDataMap α ≫ coefficientBarDataMap β := by
  apply SimplicialObject.Data.Hom.ext
  intro n
  exact coefficientBarMap_comp α β n

/-- The coefficient functor `M ↦ coefficientBarData M`, sending `α : M ⟶ N`
to the degreewise coproduct map `coefficientBarDataMap α` with summand component `α.app F.left`. -/
noncomputable def coefficientBarDataFunctor :
    (C ⥤ A) ⥤ SimplicialObject.Data A where
  obj := coefficientBarData
  map := coefficientBarDataMap

/-- The map between canonical simplicial bars induced by `α : M ⟶ N`.
At `Δ : SimplexCategoryᵒᵖ` its component is `coefficientBarMap α Δ.unop.len`, keeping each
chain index and acting on its left coefficient by `α.app F.left`. -/
noncomputable def coefficientBarSimplicialMap (α : M ⟶ N) :
    coefficientBarSimplicial M ⟶ coefficientBarSimplicial N where
  app Δ := coefficientBarMap α Δ.unop.len
  naturality := by
    intro Δ Δ' f
    exact (coefficientBarMap_naturality_simplex α f).symm

/-- The functor `M ↦ coefficientBarSimplicial M`, with
`α ↦ coefficientBarSimplicialMap α`; in every degree its map is the coproduct of
`F ↦ α.app F.left` over the chains in that degree. -/
noncomputable def coefficientBarSimplicialFunctor :
    (C ⥤ A) ⥤ SimplicialObject A where
  obj := coefficientBarSimplicial
  map := coefficientBarSimplicialMap
  map_id M := by
    apply NatTrans.ext
    funext Δ
    change coefficientBarMap (𝟙 M) Δ.unop.len =
      𝟙 (coefficientBarObj M Δ.unop.len)
    exact coefficientBarMap_id (M := M) Δ.unop.len
  map_comp {M N P} α β := by
    apply NatTrans.ext
    funext Δ
    change coefficientBarMap (α ≫ β) Δ.unop.len =
      coefficientBarMap α Δ.unop.len ≫ coefficientBarMap β Δ.unop.len
    exact coefficientBarMap_comp α β Δ.unop.len

/-- The coefficient simplicial bar functor evaluates to the simplicial bar of its given
coefficient diagram. -/
@[simp]
theorem coefficientBarSimplicialFunctor_obj (M : C ⥤ A) :
    (coefficientBarSimplicialFunctor (C := C) (A := A)).obj M =
      coefficientBarSimplicial M := rfl

/-- The coefficient simplicial bar functor sends a natural transformation to the induced
simplicial bar map. -/
@[simp]
theorem coefficientBarSimplicialFunctor_map (α : M ⟶ N) :
    (coefficientBarSimplicialFunctor (C := C) (A := A)).map α =
      coefficientBarSimplicialMap α := rfl

section

variable [Abelian A]

/-- The functor sending `M` to the normalized Moore complex of
`coefficientBarSimplicial M`, and `α` to the normalized Moore complex map induced by
`coefficientBarSimplicialMap α`. It is the composite with
`AlgebraicTopology.normalizedMooreComplex A`. -/
noncomputable def normalizedCoefficientBarComplexFunctor :
    (C ⥤ A) ⥤ ChainComplex A ℕ :=
  coefficientBarSimplicialFunctor ⋙ AlgebraicTopology.normalizedMooreComplex A

/-- The normalized coefficient bar functor evaluates to the normalized bar complex of its
coefficient diagram. -/
@[simp]
theorem normalizedCoefficientBarComplexFunctor_obj (M : C ⥤ A) :
    (normalizedCoefficientBarComplexFunctor (C := C) (A := A)).obj M =
      normalizedCoefficientBarComplex M := rfl

/-- The functor sending `M` to degree-`n` homology of its normalized Moore
coefficient bar, and `α` to the homology map induced by the normalized chain map of
`coefficientBarSimplicialMap α`. -/
noncomputable def homologyWithCoefficientsFunctor (n : ℕ) :
    (C ⥤ A) ⥤ A :=
  normalizedCoefficientBarComplexFunctor ⋙
    HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) n

/-- The degree-n coefficient homology functor evaluates to category homology with the given
coefficient diagram. -/
@[simp]
theorem homologyWithCoefficientsFunctor_obj (M : C ⥤ A) (n : ℕ) :
    (homologyWithCoefficientsFunctor (C := C) (A := A) n).obj M =
      homologyWithCoefficients M n := rfl

end
end CategoryTheory.CategoryHomology

end
