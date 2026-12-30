/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.FreeSheaf
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# The augmented Čech complex of a covering morphism

For a morphism `T ⟶ V` of a site `(C, J)`, `cechAug J` is the complex of free abelian sheaves
`⋯ ⟶ ℤ[T ×_V T] ⟶ ℤ[T] ⟶ ℤ[V]`, functorial in the arrow. It is exact when `T ⟶ V` generates a
covering sieve.
-/

@[expose] public noncomputable section

universe w v u v' u'

open CategoryTheory Limits Opposite Simplicial

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

section Augmented

variable {A : Type u'} [Category.{v'} A] [Preadditive A]

theorem d_comp_augmentation (Y : SimplicialObject.Augmented A) :
    ((AlgebraicTopology.alternatingFaceMapComplex A).obj Y.left).d 1 0 ≫
      Y.hom.app (op ⦋0⦌) = 0 := by
  have h : ∀ i : Fin 2, Y.left.δ i ≫ Y.hom.app (op ⦋0⦌) = Y.hom.app (op ⦋1⦌) := fun i ↦ by
    have := Y.hom.naturality (SimplexCategory.δ i).op
    exact this.trans (Category.comp_id _)
  have hd : ((AlgebraicTopology.alternatingFaceMapComplex A).obj Y.left).d 1 0 =
      Y.left.δ 0 - Y.left.δ 1 := by
    rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d]
    refine (Fin.sum_univ_two (fun i : Fin 2 ↦ (-1 : ℤ) ^ (i : ℕ) • Y.left.δ i)).trans ?_
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, sub_eq_add_neg]
  rw [hd, Preadditive.sub_comp, h, h, sub_self]

-- The augmented alternating face map complex of an augmented simplicial object: the augmentation
-- sits in degree `0` and the `n`-simplices in degree `n + 1`.
def augComplex : SimplicialObject.Augmented A ⥤ ChainComplex A ℕ where
  obj Y := ((AlgebraicTopology.alternatingFaceMapComplex A).obj Y.left).augment
    (Y.hom.app (op ⦋0⦌)) (d_comp_augmentation Y)
  map φ :=
    { f := fun n ↦ match n with
        | 0 => φ.right
        | n + 1 => φ.left.app (op ⦋n⦌)
      comm' := by
        rintro i j rfl
        match j with
        | 0 =>
          have := congrArg (fun t ↦ t.app (op ⦋0⦌)) φ.w
          exact this
        | j + 1 =>
          exact ((AlgebraicTopology.alternatingFaceMapComplex A).map φ.left).comm (j + 1) j }
  map_id Y := by
    ext n
    match n with
    | 0 => rfl
    | n + 1 => rfl
  map_comp φ ψ := by
    ext n
    match n with
    | 0 => rfl
    | n + 1 => rfl

end Augmented

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{max w v}]

-- The free abelian sheaf on an object.
def freeSheaf : C ⥤ Sheaf J AddCommGrpCat.{max w v} :=
  freePresheaf.{w} ⋙ presheafToSheaf J _

-- Morphisms out of a free abelian sheaf are sections.
def freeSheafHomEquiv (U : C) (F : Sheaf J AddCommGrpCat.{max w v}) :
    ((freeSheaf.{w} J).obj U ⟶ F) ≃ F.obj.obj (op U) :=
  ((sheafificationAdjunction J _).homEquiv _ _).trans (freePresheafHomEquiv.{w} U F.obj)

theorem freeSheafHomEquiv_apply (U : C) (F : Sheaf J AddCommGrpCat.{max w v})
    (g : (freeSheaf.{w} J).obj U ⟶ F) :
    freeSheafHomEquiv J U F g = uliftYonedaEquiv.{w} (F := F.obj ⋙ forget AddCommGrpCat.{max w v})
      ((AddCommGrpCat.adj.{max w v}.whiskerRight Cᵒᵖ).homEquiv (uliftYoneda.{w}.obj U) F.obj
        ((sheafificationAdjunction J AddCommGrpCat.{max w v}).homEquiv
          (freePresheaf.{w}.obj U) F g)) := rfl

theorem freeSheafHomEquiv_naturality {U V : C} (f : U ⟶ V) (F : Sheaf J AddCommGrpCat.{max w v})
    (g : (freeSheaf.{w} J).obj V ⟶ F) :
    freeSheafHomEquiv J U F ((freeSheaf.{w} J).map f ≫ g) =
      F.obj.map f.op (freeSheafHomEquiv J V F g) := by
  rw [freeSheafHomEquiv_apply, freeSheafHomEquiv_apply]
  have h1 := (sheafificationAdjunction J AddCommGrpCat.{max w v}).homEquiv_naturality_left
    (freePresheaf.{w}.map f) g
  refine (congrArg (fun t ↦ uliftYonedaEquiv.{w} (F := F.obj ⋙ forget AddCommGrpCat.{max w v})
    ((AddCommGrpCat.adj.{max w v}.whiskerRight Cᵒᵖ).homEquiv _ _ t)) h1).trans ?_
  have h2 := (AddCommGrpCat.adj.{max w v}.whiskerRight Cᵒᵖ).homEquiv_naturality_left
    (uliftYoneda.{w}.map f) (((sheafificationAdjunction J AddCommGrpCat.{max w v}).homEquiv
      (freePresheaf.{w}.obj V) F) g)
  refine (congrArg (uliftYonedaEquiv.{w} (F := F.obj ⋙ forget AddCommGrpCat.{max w v}))
    h2).trans ?_
  exact (uliftYonedaEquiv_naturality.{w} (F := F.obj ⋙ forget AddCommGrpCat.{max w v})
    _ f.op).symm

theorem freeSheafHomEquiv_apply_comp (U : C) {F G : Sheaf J AddCommGrpCat.{max w v}} (φ : F ⟶ G)
    (g : (freeSheaf.{w} J).obj U ⟶ F) :
    freeSheafHomEquiv J U G (g ≫ φ) = φ.hom.app (op U) (freeSheafHomEquiv J U F g) := by
  rw [freeSheafHomEquiv_apply, freeSheafHomEquiv_apply]
  have h1 := (sheafificationAdjunction J AddCommGrpCat.{max w v}).homEquiv_naturality_right g φ
  refine (congrArg (fun t ↦ uliftYonedaEquiv.{w} (F := G.obj ⋙ forget AddCommGrpCat.{max w v})
    ((AddCommGrpCat.adj.{max w v}.whiskerRight Cᵒᵖ).homEquiv _ _ t)) h1).trans ?_
  have h2 := (AddCommGrpCat.adj.{max w v}.whiskerRight Cᵒᵖ).homEquiv_naturality_right
    (((sheafificationAdjunction J AddCommGrpCat.{max w v}).homEquiv
      (freePresheaf.{w}.obj U) F) g) φ.hom
  refine (congrArg (uliftYonedaEquiv.{w} (F := G.obj ⋙ forget AddCommGrpCat.{max w v}))
    h2).trans ?_
  rfl

theorem freeSheafHomEquiv_zero (U : C) (F : Sheaf J AddCommGrpCat.{max w v}) :
    freeSheafHomEquiv.{w} J U F 0 = 0 := by
  have h1 := freeSheafHomEquiv_apply_comp.{w} J U (0 : F ⟶ F) 0
  rw [comp_zero] at h1
  exact h1

omit [HasSheafify J AddCommGrpCat.{max w v}] in
-- A section of an abelian sheaf that vanishes on a cover vanishes.
theorem section_eq_zero {V : C} (F : Sheaf J AddCommGrpCat.{max w v}) (S : Sieve V) (hS : S ∈ J V)
    (s : F.obj.obj (op V)) (h : ∀ ⦃W : C⦄ (g : W ⟶ V), S g → F.obj.map g.op s = 0) : s = 0 := by
  let e := AddCommGrpCat.uliftZMultiplesAddEquiv (F.obj.obj (op V))
  suffices h1 : e.symm s = 0 by rw [← e.apply_symm_apply s, h1, map_zero]
  refine F.property.hom_ext ⟨S, hS⟩ _ _ fun ⟨W, g, hg⟩ ↦ ?_
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv (F.obj.obj (op W))).injective
  rw [zero_comp, map_zero]
  have h2 : F.obj.map g.op (e (e.symm s)) = 0 := by rw [e.apply_symm_apply, h g hg]
  exact h2

-- The free sheaf of a covering morphism is an epimorphism.
theorem epi_freeSheaf_map {T V : C} (f : T ⟶ V) (hf : Sieve.generate (Presieve.singleton f) ∈ J V) :
    Epi ((freeSheaf.{w} J).map f) := by
  refine Preadditive.epi_of_cancel_zero _ fun {F} g hg ↦ ?_
  apply (freeSheafHomEquiv.{w} J V F).injective
  have h1 : F.obj.map f.op (freeSheafHomEquiv J V F g) = 0 := by
    rw [← freeSheafHomEquiv_naturality, hg, freeSheafHomEquiv_zero]
  rw [freeSheafHomEquiv_zero]
  refine section_eq_zero J F _ hf _ ?_
  rintro W _ ⟨T', a, b, ⟨⟩, rfl⟩
  have h2 := congrArg (F.obj.map a.op) h1
  rw [map_zero] at h2
  rw [op_comp, Functor.map_comp]
  exact h2

variable [HasFiniteLimits C]

-- The augmented Čech complex of free abelian sheaves of a morphism.
def cechAug : Arrow C ⥤ ChainComplex (Sheaf J AddCommGrpCat.{max w v}) ℕ :=
  SimplicialObject.augmentedCechNerve ⋙
    (SimplicialObject.Augmented.whiskering C _).obj (freeSheaf.{w} J) ⋙ augComplex

theorem cechAug_d_one_zero {T V : C} (f : T ⟶ V) :
    ((cechAug.{w} J).obj (Arrow.mk f)).d 1 0 =
      (presheafToSheaf J _).map (freePresheaf.{w}.map (cechBase f 0)) := rfl

theorem cechAug_d_succ {T V : C} (f : T ⟶ V) (n : ℕ) :
    ((cechAug.{w} J).obj (Arrow.mk f)).d (n + 2) (n + 1) =
      (presheafToSheaf J _).map ((cechPresheafComplex.{w} (f := f)).d (n + 1) n) := by
  rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d]
  change ((AlgebraicTopology.alternatingFaceMapComplex _).obj _).d (n + 1) n = _
  rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d]
  simp only [AlgebraicTopology.AlternatingFaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul]
  rfl

omit [HasFiniteLimits C] in
-- Exactness only depends on the maps up to equality.
theorem exact_of_eq {𝒜 : Type*} [Category* 𝒜] [HasZeroMorphisms 𝒜] {X Y Z : 𝒜} {f f' : X ⟶ Y}
    {g g' : Y ⟶ Z} (hf : f = f') (hg : g = g') (w : f ≫ g = 0) (w' : f' ≫ g' = 0)
    (h : (ShortComplex.mk f g w).Exact) : (ShortComplex.mk f' g' w').Exact := by
  subst hf hg
  exact h

theorem cechAug_exactAt {T V : C} (f : T ⟶ V)
    (hf : Sieve.generate (Presieve.singleton f) ∈ J V) (n : ℕ) :
    ((cechAug.{w} J).obj (Arrow.mk f)).ExactAt n := by
  match n with
  | 0 =>
    rw [HomologicalComplex.exactAt_iff' _ 1 0 0 (by simp) (by simp)]
    have hd : ((cechAug.{w} J).obj (Arrow.mk f)).d 0 0 = 0 :=
      HomologicalComplex.shape _ _ _ (by simp)
    have h1 : Epi (((cechAug.{w} J).obj (Arrow.mk f)).d 1 0) := by
      rw [cechAug_d_one_zero]
      have h2 : Epi ((freeSheaf.{w} J).map f) := epi_freeSheaf_map.{w} J f hf
      let s : T ⟶ cech f _⦋0⦌ := WidePullback.lift f (fun _ ↦ 𝟙 T) (fun _ ↦ Category.id_comp _)
      have hs : s ≫ cechBase f 0 = f := WidePullback.lift_base _ _ _ _
      have h3 : (freeSheaf.{w} J).map s ≫ (freeSheaf.{w} J).map (cechBase f 0) =
          (freeSheaf.{w} J).map f := by rw [← Functor.map_comp, hs]
      exact @epi_of_epi_fac _ _ _ _ _ _ _ _ h2 h3
    exact (ShortComplex.exact_iff_epi _ hd).2 h1
  | 1 =>
    rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)]
    exact exact_of_eq (cechAug_d_succ.{w} J f 0).symm (cechAug_d_one_zero.{w} J f).symm _ _
      ((cechPresheafComplex_exact_zero.{w} f).map (presheafToSheaf J _))
  | n + 2 =>
    rw [HomologicalComplex.exactAt_iff' _ (n + 3) (n + 2) (n + 1) (by simp) (by simp)]
    exact exact_of_eq (cechAug_d_succ.{w} J f (n + 1)).symm (cechAug_d_succ.{w} J f n).symm _ _
      ((cechPresheafComplex_exact_succ.{w} f n).map (presheafToSheaf J _))

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
