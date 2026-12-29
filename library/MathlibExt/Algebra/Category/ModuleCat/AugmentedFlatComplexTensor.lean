/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.RingTheory.Flat.KernelOfFlatSurjection
public import MathlibExt.Algebra.Category.ModuleCat.TensorBifunctor
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Tensoring augmented complexes of flat modules

A quasi-isomorphic augmentation from a nonnegative complex of flat modules to a flat module
remains a quasi-isomorphism after tensoring with an arbitrary coefficient. Successive differential
kernels and ranges, flat kernels, and tensor-kernel injections prove the result. The ring,
complex, and coefficient carrier universes are independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v w t

namespace ModuleCat

variable (R : Type u) [CommRing R]

private theorem kernel_flat_of_flat_range
    {N P : Type v} [AddCommGroup N] [AddCommGroup P] [Module R N] [Module R P]
    [Module.Flat R N] (f : N →ₗ[R] P) [Module.Flat R (LinearMap.range f)] :
    Module.Flat R (LinearMap.ker f) := by
  have : Module.Flat R (LinearMap.ker f.rangeRestrict) :=
    Module.Flat.kernel_of_surjective f.rangeRestrict f.surjective_rangeRestrict
  exact Module.Flat.of_linearEquiv
    (LinearEquiv.ofEq _ _ f.ker_rangeRestrict.symm)

private theorem tensor_exact_of_flat_kernel_quotient
    {L N P : Type v} [AddCommGroup L] [AddCommGroup N] [AddCommGroup P]
    [Module R L] [Module R N] [Module R P]
    (f : L →ₗ[R] N) (g : N →ₗ[R] P) (h : Function.Exact f g)
    (M : Type w) [AddCommGroup M] [Module R M]
    (hι : Function.Injective ((LinearMap.range g).subtype.lTensor M)) :
    Function.Exact (f.lTensor M) (g.lTensor M) := by
  have h' : Function.Exact f g.rangeRestrict := by
    rw [← (LinearMap.range g).subtype_injective.comp_exact_iff_exact,
      g.subtype_comp_rangeRestrict]
    exact h
  have ht := lTensor_exact M h' g.surjective_rangeRestrict
  have hcomp := hι.comp_exact_iff_exact.mpr ht
  simpa only [← LinearMap.lTensor_comp, g.subtype_comp_rangeRestrict] using hcomp

section Augmentation

variable (Q : ChainComplex (ModuleCat.{v} R) ℕ) (X : ModuleCat.{v} R)
  (π : Q ⟶ (ChainComplex.single₀ (ModuleCat.{v} R)).obj X) [QuasiIso π]

/-- For a commutative ring `R`, a chain map `φ : C ⟶ single₀ Y` from an `ℕ`-indexed
(nonnegative) chain complex `C` of `R`-modules to an `R`-module `Y` placed in degree `0` is a
quasi-isomorphism in degree `0` exactly when `C.X 1 ⟶ C.X 0 ⟶ Y`, given by `C.d 1 0` and
`φ.f 0`, is exact and `φ.f 0` is surjective. -/
private theorem quasiIsoAt_zero_single₀_iff {C : ChainComplex (ModuleCat.{t} R) ℕ}
    {Y : ModuleCat.{t} R} (φ : C ⟶ (ChainComplex.single₀ (ModuleCat.{t} R)).obj Y) :
    QuasiIsoAt φ 0 ↔
      Function.Exact (C.d 1 0).hom (φ.f 0).hom ∧ Function.Surjective (φ.f 0).hom := by
  rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _
    (C.shape 0 0 (by simp [ComplexShape.down_Rel]))
    (HomologicalComplex.single_obj_d (ComplexShape.down ℕ) 0 Y 1 0)
    (HomologicalComplex.single_obj_d (ComplexShape.down ℕ) 0 Y 0 0),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact, ModuleCat.epi_iff_surjective]
  rfl

omit [QuasiIso π] in
private theorem augmentation_exact [QuasiIsoAt π 0] :
    Function.Exact (Q.d 1 0).hom (π.f 0).hom :=
  ((quasiIsoAt_zero_single₀_iff R π).mp inferInstance).1

omit [QuasiIso π] in
private theorem augmentation_surjective [QuasiIsoAt π 0] : Function.Surjective (π.f 0).hom :=
  ((quasiIsoAt_zero_single₀_iff R π).mp inferInstance).2

omit [QuasiIso π] in
include X π in
private theorem positive_exact (n : ℕ) [QuasiIsoAt π (n + 1)] :
    Function.Exact (Q.d (n + 2) (n + 1)).hom (Q.d (n + 1) n).hom := by
  have hn : Q.ExactAt (n + 1) :=
    (quasiIsoAt_iff_exactAt' π (n + 1)
      (HomologicalComplex.exactAt_single_obj (ComplexShape.down ℕ) 0 X
        (n + 1) (by omega))).mp inferInstance
  have he := (Q.exactAt_iff' (n + 2) (n + 1) n
    (ComplexShape.prev_eq' _ (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) from rfl))
    (ComplexShape.next_eq' _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl))).mp hn
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp he

variable [Module.Flat R X] [∀ n, Module.Flat R (Q.X n)]

include X π in
private theorem differential_range_flat (n : ℕ) :
    Module.Flat R (LinearMap.range (Q.d (n + 1) n).hom) := by
  induction n with
  | zero =>
      have : Module.Flat R (LinearMap.ker (π.f 0).hom) :=
        Module.Flat.kernel_of_surjective (show Q.X 0 →ₗ[R] X from (π.f 0).hom)
          (augmentation_surjective R Q X π)
      exact Module.Flat.of_linearEquiv
        (LinearEquiv.ofEq _ _ (augmentation_exact R Q X π).linearMap_ker_eq.symm)
  | succ n ih =>
      let : Module.Flat R (LinearMap.range (Q.d (n + 1) n).hom) := ih
      have : Module.Flat R (LinearMap.ker (Q.d (n + 1) n).hom) :=
        kernel_flat_of_flat_range R (Q.d (n + 1) n).hom
      exact Module.Flat.of_linearEquiv
        (LinearEquiv.ofEq _ _ (positive_exact R Q X π n).linearMap_ker_eq.symm)

include X π in
/-- The differential image is flat, with its submodule action. -/
theorem augmentedFlatComplexTensor_range_flat (n : ℕ) :
    Module.Flat R (LinearMap.range (Q.d (n + 1) n).hom) :=
  differential_range_flat R Q X π n

variable (M : ModuleCat.{w} R)

/-- The fixed-coefficient heterogeneous tensor functor. -/
abbrev originalCoefficientTensorFunctor :
    ModuleCat.{v} R ⥤ ModuleCat.{max v w} R :=
  (tensorBifunctorAt R).obj M

/-- The image of the complex under that same tensor functor. -/
abbrev originalCoefficientTensorComplex : ChainComplex (ModuleCat.{max v w} R) ℕ :=
  ((originalCoefficientTensorFunctor R M).mapHomologicalComplex (ComplexShape.down ℕ)).obj Q

local notation "F" => originalCoefficientTensorFunctor R M
local notation "TQ" => originalCoefficientTensorComplex R Q M

/--
Apply the tensor functor to the augmentation, followed by the single-zero transport. Both factors
are retained.
-/
def augmentedFlatComplexTensorAugmentation :
    TQ ⟶ (ChainComplex.single₀ (ModuleCat.{max v w} R)).obj ((F).obj X) :=
  ((F).mapHomologicalComplex (ComplexShape.down ℕ)).map π ≫
    (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).hom.app X

omit [QuasiIso π] [Module.Flat R X] [∀ n, Module.Flat R (Q.X n)] in
/-- Degree zero is precisely the coefficient tensor of the augmentation map. -/
theorem augmentedFlatComplexTensorAugmentation_f_zero :
    (augmentedFlatComplexTensorAugmentation R Q X π M).f 0 = (F).map (π.f 0) := by
  simp only [augmentedFlatComplexTensorAugmentation, HomologicalComplex.comp_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    ChainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv]
  change (F).map (π.f 0) ≫ (F).map (𝟙 _) ≫ 𝟙 _ = (F).map (π.f 0)
  rw [(F).map_id, Category.comp_id, Category.comp_id]

include X π in
private theorem positive_tensor_exact (n : ℕ) :
    Function.Exact ((Q.d (n + 2) (n + 1)).hom.lTensor M)
      ((Q.d (n + 1) n).hom.lTensor M) := by
  let g := (Q.d (n + 1) n).hom
  have hι : Function.Injective ((LinearMap.range g).subtype.lTensor M) := by
    cases n with
    | zero =>
        let k : Q.X 0 →ₗ[R] X := (π.f 0).hom
        refine LinearMap.lTensor_injective_of_exact_of_flat k (augmentation_surjective R Q X π)
          (LinearMap.range g).subtype (LinearMap.range g).subtype_injective ?_ M
        rw [LinearMap.exact_iff, Submodule.range_subtype]
        exact (augmentation_exact R Q X π).linearMap_ker_eq
    | succ n =>
        let h := (Q.d (n + 1) n).hom
        let : Module.Flat R (LinearMap.range h) := differential_range_flat R Q X π n
        exact LinearMap.lTensor_injective_of_exact_of_flat h.rangeRestrict
          h.surjective_rangeRestrict (LinearMap.range g).subtype
          (LinearMap.range g).subtype_injective
          (positive_exact R Q X π n).linearMap_rangeRestrict M
  exact tensor_exact_of_flat_kernel_quotient R
    (Q.d (n + 2) (n + 1)).hom g (positive_exact R Q X π n) M hι

/--
The heterogeneous coefficient tensor augmentation is a quasi-isomorphism. Only the complex terms
and target are flat; the coefficient is arbitrary.
-/
theorem augmentedFlatComplexTensorAugmentation_quasiIso :
    QuasiIso (augmentedFlatComplexTensorAugmentation R Q X π M) := by
  let τ := augmentedFlatComplexTensorAugmentation R Q X π M
  refine ⟨fun n => ?_⟩
  cases n with
  | zero =>
      refine (quasiIsoAt_zero_single₀_iff R
        (augmentedFlatComplexTensorAugmentation R Q X π M)).mpr ⟨?_, ?_⟩
      · rw [augmentedFlatComplexTensorAugmentation_f_zero]
        change Function.Exact ((Q.d 1 0).hom.lTensor M) ((π.f 0).hom.lTensor M)
        exact lTensor_exact M (augmentation_exact R Q X π)
          (augmentation_surjective R Q X π)
      · rw [augmentedFlatComplexTensorAugmentation_f_zero]
        change Function.Surjective ((π.f 0).hom.lTensor M)
        exact LinearMap.lTensor_surjective M (augmentation_surjective R Q X π)
  | succ n =>
      apply (quasiIsoAt_iff_exactAt' τ (n + 1)
        (HomologicalComplex.exactAt_single_obj (ComplexShape.down ℕ) 0
          ((F).obj X) (n + 1) (by omega))).mpr
      rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n
        (ComplexShape.prev_eq' _ (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) from rfl))
    (ComplexShape.next_eq' _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl))]
      rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
      exact positive_tensor_exact R Q X π M n

end Augmentation

end ModuleCat
