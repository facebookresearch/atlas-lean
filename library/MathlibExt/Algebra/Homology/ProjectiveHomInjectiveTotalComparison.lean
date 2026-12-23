/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Injective
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import MathlibExt.Algebra.Homology.BicomplexTotalAugmentation
public import MathlibExt.Algebra.Homology.FirstQuadrantTotalQuasiIso

/-!
# Hom out of a projective resolution into a complex of injectives

Given a projective resolution `P` of `T` and a nonnegative cochain complex `U`,
precomposition with the resolution augmentation gives a map from `Hom(T,U)`
to the finite-diagonal product total of `Hom(P_u,U^v)`. The column index `v`
comes first and `u` is the inner index. When each `U.X v` is injective, this
comparison is a quasi-isomorphism by the first-quadrant column criterion.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

open CategoryTheory Limits Opposite HomologicalComplex HomologicalComplex₂

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Hom into `J` as a covariant functor with values in the opposite of abelian groups. -/
abbrev oppositeHom (J : C) : C ⥤ AddCommGrpCat.{v}ᵒᵖ :=
  (preadditiveYoneda.obj J).rightOp

/-- The Hom complex out of a chain complex, presented in the opposite category. -/
def oppositeHomColumns (K : ChainComplex C ℕ) :
    Cᵒᵖ ⥤ ChainComplex AddCommGrpCat.{v}ᵒᵖ ℕ where
  obj J := ((oppositeHom (unop J)).mapHomologicalComplex (ComplexShape.down ℕ)).obj K
  map f := ((preadditiveYoneda.map f.unop).rightOp.mapHomologicalComplex
    (ComplexShape.down ℕ)).app K
  map_id J := by
    apply HomologicalComplex.hom_ext
    intro n
    apply Quiver.Hom.unop_inj
    apply AddCommGrpCat.ext
    intro z
    change z ≫ 𝟙 (unop J) = z
    exact Category.comp_id z
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro n
    apply Quiver.Hom.unop_inj
    apply AddCommGrpCat.ext
    intro z
    change z ≫ (g.unop ≫ f.unop) = (z ≫ g.unop) ≫ f.unop
    exact (Category.assoc z g.unop f.unop).symm

instance (K : ChainComplex C ℕ) : (oppositeHomColumns K).PreservesZeroMorphisms where
  map_zero J J' := by
    apply HomologicalComplex.hom_ext
    intro n
    apply Quiver.Hom.unop_inj
    apply AddCommGrpCat.ext
    intro z
    change z ≫ (0 : unop J' ⟶ unop J) = 0
    exact comp_zero

/-- Precomposition in the first Hom argument, with the direction reversed by the opposite. -/
def oppositeHomColumnsMap {K L : ChainComplex C ℕ} (a : K ⟶ L) :
    oppositeHomColumns K ⟶ oppositeHomColumns L where
  app J := ((oppositeHom (unop J)).mapHomologicalComplex (ComplexShape.down ℕ)).map a
  naturality _ _ f :=
    (NatTrans.mapHomologicalComplex_naturality (c := ComplexShape.down ℕ)
      (preadditiveYoneda.map f.unop).rightOp a).symm

/-- Hom out of the complex supported on `T` in degree zero is supported in degree zero. -/
def oppositeHomColumnsSingleIso (T : C) :
    oppositeHomColumns ((ChainComplex.single₀ C).obj T) ≅
      (preadditiveCoyoneda.obj (op T)).op ⋙ ChainComplex.single₀ AddCommGrpCat.{v}ᵒᵖ :=
  NatIso.ofComponents
    (fun J => (singleMapHomologicalComplex (oppositeHom (unop J))
      (ComplexShape.down ℕ) 0).app T) (by
    intro J J' f
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero =>
        simp only [HomologicalComplex.comp_f, Iso.app_hom,
          singleMapHomologicalComplex_hom_app_self, ChainComplex.single₀ObjXSelf,
          Iso.refl_hom, Iso.refl_inv, Functor.map_id, Category.id_comp, Category.comp_id,
          Functor.comp_map, ChainComplex.single₀_map_f_zero] <;>
            apply Quiver.Hom.unop_inj <;> apply AddCommGrpCat.ext <;> intro z <;> rfl
    | succ n =>
        exact (isZero_single_obj_X (ComplexShape.down ℕ) 0
          ((preadditiveCoyoneda.obj (op T)).op.obj J') (n + 1) (Nat.succ_ne_zero n)).eq_of_tgt _ _)

variable {T : C} (P : ProjectiveResolution T)

/-- Applying Hom into an injective object preserves the actual resolution quasi-isomorphism. -/
theorem quasiIso_oppositeHom_map_π (J : C) [Injective J] :
    QuasiIso (((oppositeHom J).mapHomologicalComplex (ComplexShape.down ℕ)).map P.π) := by
  letI : (preadditiveYoneda.obj J).PreservesEpimorphisms :=
    (Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj J).1 inferInstance
  letI : (preadditiveYoneda.obj J).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels (preadditiveYoneda.obj J)
  let opπ : ((ChainComplex.single₀ C).obj T).op ⟶ P.complex.op :=
    (HomologicalComplex.opFunctor C (ComplexShape.down ℕ)).map P.π.op
  have hopπ : QuasiIso opπ := (HomologicalComplex.quasiIso_opFunctor_map_iff P.π).2 P.quasiIso
  exact (HomologicalComplex.quasiIso_unopFunctor_map_iff
    (((oppositeHom J).mapHomologicalComplex (ComplexShape.down ℕ)).map P.π)).1 (by
      change QuasiIso (((preadditiveYoneda.obj J).mapHomologicalComplex (ComplexShape.up ℕ)).map opπ)
      exact HomologicalComplex.quasiIso_map_of_preservesHomology
        (c := ComplexShape.up ℕ) opπ (preadditiveYoneda.obj J) (hφ := hopπ))

variable (U : CochainComplex C ℕ)

/-- The bicomplex with outside index `v` and inside index `u`, before taking the opposite total. -/
abbrev injectiveHomBicomplex :
    HomologicalComplex₂ AddCommGrpCat.{v}ᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ((oppositeHomColumns P.complex).mapHomologicalComplex (ComplexShape.down ℕ)).obj U.op

/-- The outer differential is postcomposition with the coefficient differential. -/
theorem injectiveHomBicomplex_d_outer (n n' k : ℕ) (z : P.complex.X k ⟶ U.X n) :
    (((P.injectiveHomBicomplex U).d n' n).f k).unop z = z ≫ U.d n n' := rfl

/-- The inner differential is precomposition with the original projective differential. -/
theorem injectiveHomBicomplex_d_inner (n k k' : ℕ) (z : P.complex.X k ⟶ U.X n) :
    (((P.injectiveHomBicomplex U).X n).d k' k).unop z = P.complex.d k' k ≫ z := rfl

/-- The ordinary Hom complex into the coefficient complex. -/
abbrev homIntoCochain : CochainComplex AddCommGrpCat.{v} ℕ :=
  ((preadditiveCoyoneda.obj (op T)).mapHomologicalComplex (ComplexShape.up ℕ)).obj U

/-- The finite-diagonal product total of the actual double Hom complex. -/
abbrev injectiveHomProductTotal : CochainComplex AddCommGrpCat.{v} ℕ :=
  ((P.injectiveHomBicomplex U).total (ComplexShape.down ℕ)).unop

/-- The double Hom map induced by the original augmentation, in the opposite category. -/
def injectiveHomColumnAugmentation :
    P.injectiveHomBicomplex U ⟶
      singleMapBicomplexFunctorDownNat.obj
        (((preadditiveCoyoneda.obj (op T)).op.mapHomologicalComplex (ComplexShape.down ℕ)).obj
          U.op) :=
  ((oppositeHomColumnsMap P.π ≫ (oppositeHomColumnsSingleIso T).hom).mapHomologicalComplex
    (ComplexShape.down ℕ)).app U.op

/-- The augmentation on the `u = 0` coordinate is exactly precomposition by `P.π.f 0`. -/
theorem injectiveHomColumnAugmentation_zero (n : ℕ) (z : T ⟶ U.X n) :
    (((P.injectiveHomColumnAugmentation U).f n).f 0).unop z = P.π.f 0 ≫ z := by
  let F : C ⥤ AddCommGrpCat.{v}ᵒᵖ := oppositeHom (U.X n)
  let augmentation : F.obj (P.complex.X 0) ⟶ F.obj T := F.map (P.π.f 0)
  let comparison : F.obj T ⟶ F.obj T :=
    ((singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).hom.app T).f 0
  change (augmentation ≫ comparison).unop z = P.π.f 0 ≫ z
  have comparison_zero : comparison = F.map (𝟙 T) ≫ 𝟙 (F.obj T) :=
    singleMapHomologicalComplex_hom_app_self F (ComplexShape.down ℕ) 0 T
  have comparison_id : comparison = 𝟙 (F.obj T) :=
    comparison_zero.trans ((Category.comp_id (F.map (𝟙 T))).trans (F.map_id T))
  have h : augmentation ≫ comparison = augmentation :=
    (congrArg (fun g : F.obj T ⟶ F.obj T => augmentation ≫ g) comparison_id).trans
      (Category.comp_id augmentation)
  exact (congrArg (fun f : F.obj (P.complex.X 0) ⟶ F.obj T => f.unop z) h).trans
    (show augmentation.unop z = P.π.f 0 ≫ z from rfl)

/-- Every column of the augmentation is a quasi-isomorphism if each coefficient is injective. -/
theorem quasiIso_injectiveHomColumnAugmentation (n : ℕ) [Injective (U.X n)] :
    QuasiIso ((P.injectiveHomColumnAugmentation U).f n) := by
  change QuasiIso ((((oppositeHom (U.X n)).mapHomologicalComplex (ComplexShape.down ℕ)).map
    P.π) ≫ (singleMapHomologicalComplex (oppositeHom (U.X n))
      (ComplexShape.down ℕ) 0).hom.app T)
  letI := P.quasiIso_oppositeHom_map_π (U.X n)
  infer_instance

/-- The native finite-diagonal comparison from Hom of `T` into the coefficient complex. -/
def injectiveHomTotalComparison : homIntoCochain (T := T) U ⟶ P.injectiveHomProductTotal U :=
  (HomologicalComplex.unopFunctor AddCommGrpCat.{v} (ComplexShape.down ℕ)).map
    (totalAugmentationDownNat (P.injectiveHomColumnAugmentation U)).op

/-- Projecting the total augmentation to `(v,u) = (n,0)` reads the actual augmentation. -/
theorem injectiveHomTotalComparison_coord_zero (n : ℕ) (z : T ⟶ U.X n) :
    ((P.injectiveHomTotalComparison U).f n ≫
      ((P.injectiveHomBicomplex U).ιTotal (ComplexShape.down ℕ) n 0 n (Nat.add_zero n)).unop) z =
      P.π.f 0 ≫ z := by
  have h := ιTotal_comp_totalAugmentationDownNat_zero (P.injectiveHomColumnAugmentation U) n
  simp only [ChainComplex.single₀ObjXSelf, Iso.refl_hom, Category.comp_id] at h
  change (((totalAugmentationDownNat (P.injectiveHomColumnAugmentation U)).f n).unop ≫
    ((P.injectiveHomBicomplex U).ιTotal (ComplexShape.down ℕ) n 0 n (Nat.add_zero n)).unop) z =
      P.π.f 0 ≫ z
  rw [← unop_comp, h]
  exact P.injectiveHomColumnAugmentation_zero U n z

/-- The total augmentation has zero projection at every positive projective degree. -/
theorem injectiveHomTotalComparison_coord_succ (n k : ℕ) :
    (P.injectiveHomTotalComparison U).f (n + (k + 1)) ≫
      ((P.injectiveHomBicomplex U).ιTotal (ComplexShape.down ℕ) n (k + 1)
        (n + (k + 1)) rfl).unop = 0 := by
  have hz : ((P.injectiveHomColumnAugmentation U).f n).f (k + 1) = 0 :=
    (isZero_single_obj_X (ComplexShape.down ℕ) 0
      ((preadditiveCoyoneda.obj (op T)).op.obj (op (U.X n)))
      (k + 1) (Nat.succ_ne_zero k)).eq_of_tgt _ _
  have h := ιTotal_comp_totalAugmentationDownNat (P.injectiveHomColumnAugmentation U)
    n (k + 1) (n + (k + 1)) rfl
  rw [hz, zero_comp] at h
  change (((totalAugmentationDownNat (P.injectiveHomColumnAugmentation U)).f
      (n + (k + 1))).unop ≫
    ((P.injectiveHomBicomplex U).ιTotal (ComplexShape.down ℕ) n (k + 1)
      (n + (k + 1)) rfl).unop) = 0
  rw [← unop_comp, h, unop_zero]

/-- The finite first-quadrant criterion applies to this actual total comparison. -/
theorem quasiIso_injectiveHomTotalComparison [∀ n : ℕ, Injective (U.X n)] :
    QuasiIso (P.injectiveHomTotalComparison U) := by
  letI : QuasiIso (HomologicalComplex₂.total.map (P.injectiveHomColumnAugmentation U)
      (ComplexShape.down ℕ)) :=
    quasiIso_totalMap_of_objwise_firstQuadrant (P.injectiveHomColumnAugmentation U)
      (fun n => P.quasiIso_injectiveHomColumnAugmentation U n)
  exact (HomologicalComplex.quasiIso_unopFunctor_map_iff
    (totalAugmentationDownNat (P.injectiveHomColumnAugmentation U))).2 (by
      dsimp only [totalAugmentationDownNat]
      infer_instance)

end CategoryTheory.ProjectiveResolution
