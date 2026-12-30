/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EquivariantDerivedObstructionModels
import MathlibExt.AlgebraicGeometry.SphericalTwists.PullbackStalk
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# The torus action on the source of an equivariant obstruction morphism

Let $X$ be a scheme over $\mathbb{C}$ with a $\mathbb{G}_m$-action, and let $a$ and $p$ be the
action map and the projection $\mathbb{G}_m \times X \to X$. For a morphism $E^{-1} \to E^0$ of
vector bundles on $X$ that is compatible with given linearizations of $E^{-1}$ and $E^0$, this
module constructs the cochain map from $a^*[E^{-1} \to E^0]$ to $p^*[E^{-1} \to E^0]$ which is the
given linearization in degrees $-1$ and $0$. It also shows that the complex $[E^{-1} \to E^0]$ is
acyclic for the derived inverse images along $a$ and $p$; acyclicity is proved along every flat
morphism.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.VirtualLocalizationSources

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

section TwoTermCone

open HomologicalComplex CochainComplex.mappingCone

variable {C D : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {A B : C} (d : A ⟶ B)

/-- The mapping cone of a morphism `d : A ⟶ B`, with `A` and `B` placed in degree zero. -/
private abbrev cone : CochainComplex C ℤ :=
  CochainComplex.mappingCone ((CochainComplex.singleFunctor C 0).map d)

private theorem isZero_cone_X (n : ℤ) (h₀ : n ≠ 0) (h₁ : n ≠ -1) : IsZero ((cone d).X n) :=
  (isZero_X_iff _ n).mpr
    ⟨isZero_single_obj_X _ _ _ _ (by omega), isZero_single_obj_X _ _ _ _ h₀⟩

/-- The term of degree zero of the cone is `B`. -/
private def coneZero : B ≅ (cone d).X 0 :=
  (singleObjXSelf (.up ℤ) 0 B).symm ≪≫
    { hom := (inr ((CochainComplex.singleFunctor C 0).map d)).f 0
      inv := (snd _).v 0 0 (add_zero 0)
      hom_inv_id := inr_f_snd_v _ 0
      inv_hom_id := by
        rw [← id_X _ 0 1 (zero_add 1),
          (isZero_single_obj_X (.up ℤ) 0 A 1 one_ne_zero).eq_zero_of_tgt
            ((fst ((CochainComplex.singleFunctor C 0).map d)).1.v 0 1 _), zero_comp, zero_add] }

/-- The term of degree minus one of the cone is `A`. -/
private def coneNegative : A ≅ (cone d).X (-1) :=
  (singleObjXSelf (.up ℤ) 0 A).symm ≪≫
    { hom := (inl ((CochainComplex.singleFunctor C 0).map d)).v 0 (-1) (by omega)
      inv := (fst _).1.v (-1) 0 (by omega)
      hom_inv_id := inl_v_fst_v _ 0 (-1) _
      inv_hom_id := by
        rw [← id_X _ (-1) 0 (by omega),
          (isZero_single_obj_X (.up ℤ) 0 B (-1) (by decide)).eq_zero_of_tgt
            ((snd ((CochainComplex.singleFunctor C 0).map d)).v (-1) (-1) _), zero_comp, add_zero] }

private theorem coneNegative_d :
    (coneNegative d).hom ≫ (cone d).d (-1) 0 = d ≫ (coneZero d).hom := by
  let φ := (CochainComplex.singleFunctor C 0).map d
  have h : (inl φ).v 0 (-1) (by omega) ≫ (cone d).d (-1) 0 = φ.f 0 ≫ (inr φ).f 0 := by
    rw [inl_v_d φ 0 (-1) 1 (by omega) (by omega),
      (isZero_single_obj_X (.up ℤ) 0 A 1 one_ne_zero).eq_zero_of_tgt
        (((CochainComplex.singleFunctor C 0).obj A).d 0 1), zero_comp, sub_zero]
  have h' : (singleObjXSelf (.up ℤ) 0 A).inv ≫ φ.f 0 = d ≫ (singleObjXSelf (.up ℤ) 0 B).inv :=
    (Iso.inv_comp_eq _).mpr (single_map_f_self (.up ℤ) 0 d)
  exact (Category.assoc _ _ _).trans ((congrArg _ h).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (inr φ).f 0) h').trans (Category.assoc _ _ _))))

variable [Category* D] [Preadditive D] (F G : C ⥤ D) [F.Additive] [G.Additive]
  (a : F.obj A ⟶ G.obj A) (b : F.obj B ⟶ G.obj B) (h : F.map d ≫ b = a ≫ G.map d)

/-- The cochain map between the images of the cone of `d` under two additive functors that is `a` in
degree minus one and `b` in degree zero. -/
private def coneMap :
    (F.mapHomologicalComplex (.up ℤ)).obj (cone d) ⟶
      (G.mapHomologicalComplex (.up ℤ)).obj (cone d) where
  f n := match n with
    | 0 => F.map (coneZero d).inv ≫ b ≫ G.map (coneZero d).hom
    | -1 => F.map (coneNegative d).inv ≫ a ≫ G.map (coneNegative d).hom
    | _ => 0
  comm' := by
    rintro n _ rfl
    by_cases h₁ : n = -1
    · subst h₁
      change (F.map (coneNegative d).inv ≫ a ≫ G.map (coneNegative d).hom) ≫
        G.map ((cone d).d (-1) 0) =
          F.map ((cone d).d (-1) 0) ≫ F.map (coneZero d).inv ≫ b ≫ G.map (coneZero d).hom
      have e : (cone d).d (-1) 0 ≫ (coneZero d).inv = (coneNegative d).inv ≫ d := by
        rw [Iso.eq_inv_comp, ← Category.assoc, coneNegative_d, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
      rw [← F.map_comp_assoc, e, F.map_comp_assoc, reassoc_of% h, Category.assoc, Category.assoc,
        ← G.map_comp, coneNegative_d, G.map_comp]
    by_cases h₀ : n = 0
    · subst h₀
      exact (G.map_isZero (isZero_cone_X d 1 (by decide) (by decide))).eq_of_tgt _ _
    exact (F.map_isZero (isZero_cone_X d n h₀ h₁)).eq_of_src _ _

private theorem map_coneZero_coneMap :
    F.map (coneZero d).hom ≫ (coneMap d F G a b h).f 0 = b ≫ G.map (coneZero d).hom :=
  (coneZero d).hom_inv_id_map_assoc F _

private theorem map_coneNegative_coneMap :
    F.map (coneNegative d).hom ≫ (coneMap d F G a b h).f (-1) = a ≫ G.map (coneNegative d).hom :=
  (coneNegative d).hom_inv_id_map_assoc F _

end TwoTermCone

open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open _root_.CategoryTheory.MonObj
open MathlibExt.AlgebraicGeometry
open GlobalPOTVirtualClass AlgebraicWeightBundleModels DerivedTwoTermObstructionModels
open SchemeDerivedCotangentPullbacks EquivariantDerivedObstructionModels

section Acyclic

attribute [local instance] HasDerivedCategory.standard

/-- A two-term source complex is acyclic for the derived inverse image along a flat morphism. -/
private theorem sourceAcyclic_of_flat {X Y : Scheme.{0}} (f : X ⟶ Y) [Flat f]
    (P : DerivedPullbackSource f) (E : TwoTermModel Y) : SourceAcyclic f P E := by
  have := P.hasLeftDerived
  have : (derivedPullback f P).IsLeftDerivedFunctor (derivedPullbackCounit f P)
      (HomologicalComplex.quasiIso Y.Modules (.up ℤ)) :=
    inferInstanceAs (((pullbackBefore f).totalLeftDerived DerivedCategory.Q _).IsLeftDerivedFunctor
      ((pullbackBefore f).totalLeftDerivedCounit DerivedCategory.Q _) _)
  have : IsIso (derivedPullbackCounit f P) :=
    Functor.isIso_of_isLeftDerivedFunctor_of_inverts _ _
      ((Scheme.Modules.pullback f).mapHomologicalComplex_upToQuasiIso_Q_inverts_quasiIso (.up ℤ))
  exact NatIso.isIso_app_of_isIso _ _

end Acyclic

section Action

variable (X : Over base) [ModObj Gm X]

private instance instFlatProjectionMap : Flat (projectionMap X) :=
  have : Flat Gm.hom := inferInstance
  inferInstanceAs (Flat (pullback.snd Gm.hom X.hom))

/-- The automorphism `(g, x) ↦ (g, g • x)` of `Gm ⊗ X`. -/
private def shear : Gm ⊗ X ≅ Gm ⊗ X where
  hom := lift (fst Gm X) (fst Gm X • snd Gm X)
  inv := lift (fst Gm X) ((fst Gm X)⁻¹ • snd Gm X)
  hom_inv_id := by
    rw [comp_lift, ModObj.comp_smul, GrpObj.comp_inv, lift_fst, lift_snd, inv_smul_smul,
      lift_fst_snd]
  inv_hom_id := by
    rw [comp_lift, ModObj.comp_smul, lift_fst, lift_snd, smul_inv_smul, lift_fst_snd]

private instance instFlatActionMap : Flat (actionMap X) := by
  have h : actionMap X = (shear X).hom.left ≫ projectionMap X := by
    change γ[Gm, X].left = ((shear X).hom ≫ snd Gm X).left
    congr 1
    simp [shear, Hom.smul_def]
  rw [h]
  infer_instance

end Action

/-- Source transport is computed from the original two term linearizations. -/
@[nolint defsWithUnderscore]
public def actual_obstruction_source_action (X : Over base) [ModObj Gm X]
    (E : EquivariantObstructionTerms X) (C : CotangentActionData X E.obstruction.cotangent) :
    SourceActionData E C where
  actionAcyclic := sourceAcyclic_of_flat _ _ _
  projectionAcyclic := sourceAcyclic_of_flat _ _ _
  map := coneMap E.obstruction.model.differential _ _ E.negative.comparison.hom
    E.degreeZero.comparison.hom E.differential
  zero := map_coneZero_coneMap ..
  negative := map_coneNegative_coneMap ..

end WantedExt.AlgebraicGeometry.VirtualLocalizationSources
