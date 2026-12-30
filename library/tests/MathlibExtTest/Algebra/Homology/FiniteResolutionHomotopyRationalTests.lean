/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.FiniteResolutionHomotopyFunctorNaturality
public import MathlibExt.Algebra.Homology.FiniteResolutionProjectiveComplexLift
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Tactic.NormNum
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Lean.Elab.Tactic.Omega

/-!
# Rational comparisons of finite resolutions

Chosen comparison maps between degree-zero rational resolutions recover multiplication
by two and three. Their homotopy classes add, while harmless zero padding changes only
recorded bounds. Target transport to a larger module universe retains the resolving
maps. A projective-source lift along an augmentation scaled by two represents the
composite scalar six, using the augmentation equation rather than a chosen lift formula.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian CategoryTheory.Abelian.FiniteResolution

namespace MathlibExtTest.FiniteResolutionHomotopyRational

private abbrev C := ModuleCat.{0} ℚ
private abbrev D := ModuleCat.{1} ℚ
private abbrev V : C := ModuleCat.of ℚ ℚ
private abbrev U : C ⥤ D := ModuleCat.uliftFunctor.{1, 0} ℚ

private def resolution (X : C) (N : ℕ) : FiniteResolution (𝟭 C) X where
  complex := (ChainComplex.single₀ C).obj X
  augmentation := 𝟙 _
  bound := N
  isZero_above n hn :=
    HomologicalComplex.isZero_single_obj_X
      (ComplexShape.down ℕ) 0 X n (by omega)

private abbrev R := resolution V 0
private abbrev S := resolution V 2

private def scale (r : ℚ) : V ⟶ V :=
  ModuleCat.ofHom (r • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))

private lemma projectiveTerms (X : C) : Projective X :=
  ModuleCat.projective_of_free (Module.Basis.ofVectorSpace ℚ X)

private abbrev chosen (r : ℚ) := comparisonHom R R (scale r) (fun n => projectiveTerms (R.complex.X
  n)) (fun n => projectiveTerms (R.complex.X n))

private lemma component {N M : ℕ} {f : V ⟶ V}
    (φ : FiniteResolution.Hom (resolution V N) (resolution V M) f) :
    φ.map.f 0 = f := by
  let a : V ⟶ V := φ.map.f 0
  change a = f
  have h : a ≫ (𝟙 V) = (𝟙 V) ≫ f := by
    have h' := HomologicalComplex.congr_hom φ.augmentation_comm 0
    change a ≫ (𝟙 V) = (𝟙 V) ≫ ((ChainComplex.single₀ C).map f).f 0 at h'
    simpa only [ChainComplex.single₀_map_f_zero] using! h'
  simpa only [Category.comp_id, Category.id_comp] using h

-- The noncanonical lift is detected through its actual augmentation square.
example : ModuleCat.Hom.hom ((chosen 2).map.f 0) (3 : ℚ) = (6 : ℚ) := by
  rw [component]
  change (2 : ℚ) * 3 = 6
  norm_num

example : (chosen 2).map.f 0 ≠ 0 := by
  intro h
  have h' := congrArg (fun f : V ⟶ V => ModuleCat.Hom.hom f (3 : ℚ)) h
  rw [component] at h'
  change (2 : ℚ) * 3 = 0 at h'
  norm_num at h'

-- Addition is tested on actual comparison maps, then in the homotopy category.
example : ModuleCat.Hom.hom (((chosen 2).add (chosen 3)).map.f 0) (3 : ℚ) = (15 : ℚ) := by
  rw [FiniteResolution.Hom.add_map, HomologicalComplex.add_f_apply, component, component]
  change (2 : ℚ) * 3 + 3 * 3 = 15
  norm_num

example :
    (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map
        (comparisonHom R R (scale 2 + scale 3) (fun n => projectiveTerms (R.complex.X n)) (fun n =>
          projectiveTerms (R.complex.X n))).map =
      (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map (chosen 2).map +
        (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map (chosen 3).map :=
  comparisonHom_quotient_add R R (scale 2) (scale 3) projectiveTerms

-- Zero padding leaves the degree-zero comparison equal to the identity.
example : ModuleCat.Hom.hom ((comparisonHom R S (𝟙 V) (fun n => projectiveTerms (R.complex.X n))
  (fun n => projectiveTerms (S.complex.X n))).map.f 0)
    (3 : ℚ) = (3 : ℚ) := by
  let comparison := comparisonHom R S (𝟙 V) (fun n => projectiveTerms (R.complex.X n))
    (fun n => projectiveTerms (S.complex.X n))
  let a : V ⟶ V := comparison.map.f 0
  have ha : a = 𝟙 V := component comparison
  change a (3 : ℚ) = (3 : ℚ)
  exact Eq.trans (congrArg (fun f : V ⟶ V => f (3 : ℚ)) ha)
    (ModuleCat.id_apply V (3 : ℚ))

example :
    (finiteResolutionComparisonIso R S projectiveTerms).hom ≫
        (finiteResolutionComparisonIso R S projectiveTerms).inv =
      𝟙 ((HomotopyCategory.quotient C (ComplexShape.down ℕ)).obj R.complex) :=
  (finiteResolutionComparisonIso R S projectiveTerms).hom_inv_id

-- The target coefficient universe changes from zero to one; the source map remains.
example : ModuleCat.Hom.hom
    (((chosen 3).mapTarget U (Functor.leftUnitor U)).map.f 0)
      (2 : ℚ) = (6 : ℚ) := by
  rw [FiniteResolution.Hom.mapTarget_map_f, component]
  change (3 : ℚ) * 2 = 6
  norm_num

example :
    Homotopy ((chosen 2).mapTarget U (Functor.leftUnitor U)).map
      ((chosen 2).mapTarget U (Functor.leftUnitor U)).map :=
  FiniteResolution.Hom.mapTargetHomotopy U (Functor.leftUnitor U)
    (chosen 2) (chosen 2) (Homotopy.refl _)

-- The input augmentation is scaled by two and the base map by three.
private abbrev sourceComplex := (ChainComplex.single₀ C).obj V
private abbrev twiceAugmentation := (ChainComplex.single₀ C).map (scale 2)

private lemma sourceProjective (n : ℕ) : Projective (sourceComplex.X n) :=
  projectiveTerms (sourceComplex.X n)

private abbrev lifted := liftFromProjectiveComplex sourceComplex twiceAugmentation
  sourceProjective R (scale 3) projectiveTerms

example : ModuleCat.Hom.hom (lifted.f 0) (3 : ℚ) = (18 : ℚ) := by
  let a : V ⟶ V := lifted.f 0
  have h : a ≫ (𝟙 V) = scale 2 ≫ scale 3 := by
    have h' := liftFromProjectiveComplex_f_zero_comp sourceComplex twiceAugmentation
      sourceProjective R (scale 3) projectiveTerms
    change a ≫ (𝟙 V) = twiceAugmentation.f 0 ≫ scale 3 at h'
    simpa only [ChainComplex.single₀_map_f_zero] using! h'
  have ha : a = scale 2 ≫ scale 3 := by
    simpa only [Category.comp_id] using h
  change ModuleCat.Hom.hom a (3 : ℚ) = (18 : ℚ)
  rw [ha]
  change (3 : ℚ) * (2 * 3) = 18
  norm_num

example : lifted ≫ R.augmentation =
    twiceAugmentation ≫ (ChainComplex.single₀ C).map (scale 3) :=
  liftFromProjectiveComplex_commutes sourceComplex twiceAugmentation
    sourceProjective R (scale 3) projectiveTerms

end MathlibExtTest.FiniteResolutionHomotopyRational
