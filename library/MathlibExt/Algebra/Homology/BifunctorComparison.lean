/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Total complexes and functors preserving coproducts

The total complex of `S (F (U Kᵖ) (V L^q))` is the image under `S` of the total complex of
`F (U Kᵖ) (V L^q)` when `S` preserves coproducts (`isoT`), naturally in the complexes `K` and `L`
(`isoT_naturality`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace MathlibExt.BifunctorComparison

noncomputable section

-- The differential of the total complex on a summand.
lemma ι_d {A B D : Type*} [Category* A] [Category* B] [Category* D] [Preadditive A]
    [Preadditive B] [Preadditive D] (K : CochainComplex A ℤ) (L : CochainComplex B ℤ)
    (F : A ⥤ B ⥤ D) [F.PreservesZeroMorphisms] [∀ A, (F.obj A).PreservesZeroMorphisms]
    [HasMapBifunctor K L F (ComplexShape.up ℤ)] (i₁ i₂ n m : ℤ) (h : i₁ + i₂ = n)
    (h₁ : i₁ + 1 + i₂ = m) (h₂ : i₁ + (i₂ + 1) = m) :
    ιMapBifunctor K L F (ComplexShape.up ℤ) i₁ i₂ n h ≫
      (mapBifunctor K L F (ComplexShape.up ℤ)).d n m =
    (F.map (K.d i₁ (i₁ + 1))).app (L.X i₂) ≫
      ιMapBifunctor K L F (ComplexShape.up ℤ) (i₁ + 1) i₂ m h₁ +
    i₁.negOnePow • ((F.obj (K.X i₁)).map (L.d i₂ (i₂ + 1)) ≫
      ιMapBifunctor K L F (ComplexShape.up ℤ) i₁ (i₂ + 1) m h₂) := by
  have e₁ : (ComplexShape.up ℤ).Rel i₁ (i₁ + 1) := rfl
  have e₂ : (ComplexShape.up ℤ).Rel i₂ (i₂ + 1) := rfl
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq _ _ _ _ e₁ i₂ m h₁, mapBifunctor.d₂_eq _ _ _ _ i₁ e₂ m h₂]
  have h3 : ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (i₁, i₂) = 1 := by simp
  have h4 : ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (i₁, i₂) = i₁.negOnePow := by simp
  rw [h3, h4, one_smul]

variable {A₁ A₂ B₁ B₂ D₁ D₂ : Type*} [Category* A₁] [Category* A₂] [Category* B₁] [Category* B₂]
  [Category* D₁] [Category* D₂] [Preadditive A₁] [Preadditive A₂] [Preadditive B₁] [Preadditive B₂]
  [Preadditive D₁] [Preadditive D₂] (U : A₁ ⥤ A₂) (V : B₁ ⥤ B₂) (F : A₂ ⥤ B₂ ⥤ D₁) (S : D₁ ⥤ D₂)
  [U.Additive] [V.Additive] [F.PreservesZeroMorphisms] [∀ A, (F.obj A).PreservesZeroMorphisms]
  [S.Additive]

-- The composite bifunctor.
abbrev comp₂ : A₁ ⥤ B₁ ⥤ D₂ :=
  U ⋙ F ⋙ (Functor.whiskeringLeft _ _ _).obj V ⋙ (Functor.whiskeringRight _ _ _).obj S

instance instPreservesZeroMorphismsComp₂ : (comp₂ U V F S).PreservesZeroMorphisms := ⟨fun M N => by
  ext B
  change S.map ((F.map (U.map 0)).app (V.obj B)) = 0
  rw [Functor.map_zero, Functor.map_zero, NatTrans.app_zero, Functor.map_zero]⟩

instance instPreservesZeroMorphismsComp₂Obj (A : A₁) :
    ((comp₂ U V F S).obj A).PreservesZeroMorphisms := ⟨fun M N => by
  change S.map ((F.obj (U.obj A)).map (V.map 0)) = 0
  rw [Functor.map_zero, Functor.map_zero, Functor.map_zero]⟩

variable
  [∀ (K : CochainComplex A₁ ℤ) (L : CochainComplex B₁ ℤ),
    HasMapBifunctor K L (comp₂ U V F S) (ComplexShape.up ℤ)]
  [∀ (K : CochainComplex A₂ ℤ) (L : CochainComplex B₂ ℤ), HasMapBifunctor K L F (ComplexShape.up ℤ)]

-- The comparison in a given degree.
def cmpX (K : CochainComplex A₁ ℤ) (L : CochainComplex B₁ ℤ) (n : ℤ) :
    (mapBifunctor K L (comp₂ U V F S) (ComplexShape.up ℤ)).X n ⟶
      S.obj ((mapBifunctor ((U.mapHomologicalComplex _).obj K) ((V.mapHomologicalComplex _).obj L) F
        (ComplexShape.up ℤ)).X n) :=
  mapBifunctorDesc fun i₁ i₂ h => S.map (ιMapBifunctor ((U.mapHomologicalComplex _).obj K)
    ((V.mapHomologicalComplex _).obj L) F (ComplexShape.up ℤ) i₁ i₂ n h)

-- The comparison of total complexes.
def cmpT (K : CochainComplex A₁ ℤ) (L : CochainComplex B₁ ℤ) :
    mapBifunctor K L (comp₂ U V F S) (ComplexShape.up ℤ) ⟶
      (S.mapHomologicalComplex _).obj (mapBifunctor ((U.mapHomologicalComplex _).obj K)
        ((V.mapHomologicalComplex _).obj L) F (ComplexShape.up ℤ)) where
  f n := cmpX U V F S K L n
  comm' n m h := by
    apply mapBifunctor.hom_ext
    intro i₁ i₂ h'
    have hm : n + 1 = m := h
    have hi : i₁ + i₂ = n := h'
    have h₁ : i₁ + 1 + i₂ = m := by omega
    have h₂ : i₁ + (i₂ + 1) = m := by omega
    let K' := (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
    let L' := (V.mapHomologicalComplex (ComplexShape.up ℤ)).obj L
    have hl : ιMapBifunctor K L (comp₂ U V F S) (ComplexShape.up ℤ) i₁ i₂ n h' ≫
        cmpX U V F S K L n = S.map (ιMapBifunctor K' L' F (ComplexShape.up ℤ) i₁ i₂ n h') :=
      ι_mapBifunctorDesc _ _ _ _
    have hr₁ : ιMapBifunctor K L (comp₂ U V F S) (ComplexShape.up ℤ) (i₁ + 1) i₂ m h₁ ≫
        cmpX U V F S K L m = S.map (ιMapBifunctor K' L' F (ComplexShape.up ℤ) (i₁ + 1) i₂ m h₁) :=
      ι_mapBifunctorDesc _ _ _ _
    have hr₂ : ιMapBifunctor K L (comp₂ U V F S) (ComplexShape.up ℤ) i₁ (i₂ + 1) m h₂ ≫
        cmpX U V F S K L m = S.map (ιMapBifunctor K' L' F (ComplexShape.up ℤ) i₁ (i₂ + 1) m h₂) :=
      ι_mapBifunctorDesc _ _ _ _
    rw [← Category.assoc, hl, ← Category.assoc, ι_d K L _ i₁ i₂ n m hi h₁ h₂, Preadditive.add_comp,
      Linear.units_smul_comp, Category.assoc, Category.assoc, hr₁, hr₂]
    refine (S.map_comp _ _).symm.trans
      ((congrArg S.map (ι_d K' L' F i₁ i₂ n m hi h₁ h₂)).trans ?_)
    rw [S.map_add, Functor.map_units_smul, S.map_comp, S.map_comp]
    rfl

lemma isIso_cmpX [∀ (J : Type), PreservesColimitsOfShape (Discrete J) S]
    (K : CochainComplex A₁ ℤ) (L : CochainComplex B₁ ℤ) (n : ℤ) :
    IsIso (cmpX U V F S K L n) := by
  let K' := (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let L' := (V.mapHomologicalComplex (ComplexShape.up ℤ)).obj L
  let J := ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {n}
  let g : J → D₁ := fun i => (F.obj (K'.X i.1.1)).obj (L'.X i.1.2)
  have h1 : HasCoproduct g := (inferInstance : HasMapBifunctor K' L' F (ComplexShape.up ℤ)) n
  have h2 : HasCoproduct (fun i => S.obj (g i)) :=
    (inferInstance : HasMapBifunctor K L (comp₂ U V F S) (ComplexShape.up ℤ)) n
  have h3 : cmpX U V F S K L n = sigmaComparison S g := by
    apply mapBifunctor.hom_ext
    intro i₁ i₂ h
    refine (ι_mapBifunctorDesc _ _ _ _).trans ?_
    exact (ι_comp_sigmaComparison S g ⟨(i₁, i₂), h⟩).symm
  have h4 : PreservesColimit (Discrete.functor g) S := inferInstance
  rw [h3, ← PreservesCoproduct.inv_hom]
  exact ⟨(PreservesCoproduct.iso S g).hom, Iso.inv_hom_id _, Iso.hom_inv_id _⟩

/-- **Total complexes and functors that preserve coproducts.** Let `U`, `V` and `S` be additive
functors between preadditive categories and `F` a bifunctor that preserves zero morphisms in each
variable. Assume that the total complexes of the bicomplexes below exist for all cochain complexes
and that `S` preserves the coproducts indexed by the types in `Type`. For cochain complexes `K` and
`L`, the total complex of the bicomplex `S (F (U Kᵖ) (V L^q))` is isomorphic to the image under `S`
of the total complex of the bicomplex `F (U Kᵖ) (V L^q)`. -/
def isoT [∀ (J : Type), PreservesColimitsOfShape (Discrete J) S]
    (K : CochainComplex A₁ ℤ) (L : CochainComplex B₁ ℤ) :
    mapBifunctor K L (comp₂ U V F S) (ComplexShape.up ℤ) ≅
      (S.mapHomologicalComplex _).obj (mapBifunctor ((U.mapHomologicalComplex _).obj K)
        ((V.mapHomologicalComplex _).obj L) F (ComplexShape.up ℤ)) :=
  haveI : ∀ n, IsIso ((cmpT U V F S K L).f n) := isIso_cmpX U V F S K L
  haveI : IsIso (cmpT U V F S K L) := HomologicalComplex.Hom.isIso_of_components _
  asIso (cmpT U V F S K L)

lemma isoT_naturality [∀ (J : Type), PreservesColimitsOfShape (Discrete J) S]
    {K K' : CochainComplex A₁ ℤ} {L L' : CochainComplex B₁ ℤ} (f : K ⟶ K') (g : L ⟶ L') :
    mapBifunctorMap f g (comp₂ U V F S) (ComplexShape.up ℤ) ≫ (isoT U V F S K' L').hom =
      (isoT U V F S K L).hom ≫ (S.mapHomologicalComplex _).map
        (mapBifunctorMap ((U.mapHomologicalComplex _).map f) ((V.mapHomologicalComplex _).map g) F
          (ComplexShape.up ℤ)) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply mapBifunctor.hom_ext
  intro i₁ i₂ h
  have h1 : ∀ (K : CochainComplex A₁ ℤ) (L : CochainComplex B₁ ℤ),
      ιMapBifunctor K L (comp₂ U V F S) (ComplexShape.up ℤ) i₁ i₂ n h ≫
        cmpX U V F S K L n = S.map (ιMapBifunctor ((U.mapHomologicalComplex _).obj K)
          ((V.mapHomologicalComplex _).obj L) F (ComplexShape.up ℤ) i₁ i₂ n h) := fun K L =>
    ι_mapBifunctorDesc _ _ _ _
  change _ ≫ (mapBifunctorMap f g (comp₂ U V F S) (ComplexShape.up ℤ)).f n ≫
    cmpX U V F S K' L' n = _ ≫ cmpX U V F S K L n ≫ S.map _
  rw [← Category.assoc, ι_mapBifunctorMap, Category.assoc, Category.assoc, h1,
    ← Category.assoc _ (cmpX U V F S K L n), h1,
    ← S.map_comp, ι_mapBifunctorMap, S.map_comp, S.map_comp]
  rfl

end

end MathlibExt.BifunctorComparison
