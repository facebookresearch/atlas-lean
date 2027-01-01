/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.ActionCharacteristics
public import MathlibExt.Algebra.Homology.Hochschild.HomologyZero

/-!
# Coefficient-linear degree-zero Hochschild classes and descent

The existing empty-tensor and opcycle construction gives the original coefficient class.
Its computed coefficient-ring action is the class of the original coefficient action.
Consequently a boundary-vanishing coefficient functional intertwining that action
induces a coefficient-linear map out of the actual degree-zero homology.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w s

namespace ModuleCat.Algebra.Hochschild

variable {k : Type u} [CommRing k]
  {A : Type v} [Ring A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]

/-- The inverse empty-tensor chart is the original empty pure tensor. -/
@[simp]
theorem zeroEquiv_symm_tprod (m : M) :
    (zeroEquiv k A M).symm m = m ⊗ₜ[k] PiTensorProduct.tprod k (Fin.elim0 : Fin 0 → A) := by
  apply (zeroEquiv k A M).injective
  rw [LinearEquiv.apply_symm_apply, zeroEquiv_tprod]

variable {S : Type s} [Semiring S]
  (ρ : S →+* Module.End k M)
  (hl : ∀ (s : S) (a : A) (m : M), ρ s (a • m) = a • ρ s m)
  (hr : ∀ (s : S) (a : A) (m : M), ρ s (MulOpposite.op a • m) = MulOpposite.op a • ρ s m)

/-- The degree-zero coefficient action retains the inverse empty-tensor chart. -/
theorem coefficientEndRingHom_zero_coordinate (s : S) (m : M) :
    (((coefficientEndRingHom ρ hl hr s).asHom).f 0).hom ((zeroEquiv k A M).symm m) =
      (zeroEquiv k A M).symm (ρ s m) := by
  rw [zeroEquiv_symm_tprod, coefficientEndRingHom_f_tprod, zeroEquiv_symm_tprod]

/-- The original opcycle class map intertwines the coefficient action in degree zero. -/
@[reassoc]
theorem coefficientHomologyEndRingHom_zero_class (s : S) :
    (chainComplex k A M).pOpcycles 0 ≫ (chainComplex k A M).isoHomologyι₀.inv ≫
        (coefficientHomologyEndRingHom ρ hl hr 0 s).asHom =
      ((coefficientEndRingHom ρ hl hr s).asHom).f 0 ≫
        (chainComplex k A M).pOpcycles 0 ≫ (chainComplex k A M).isoHomologyι₀.inv := by
  change (chainComplex k A M).pOpcycles 0 ≫ (chainComplex k A M).isoHomologyι₀.inv ≫
    HomologicalComplex.homologyMap (coefficientEndRingHom ρ hl hr s).asHom 0 = _
  rw [ChainComplex.isoHomologyι₀_inv_naturality, ← Category.assoc,
    HomologicalComplex.p_opcyclesMap, Category.assoc]

/-- The computed scalar action sends an original coefficient class to its scalar class. -/
theorem coefficientHomologyModule_zeroClassMap (s : S) (m : M) :
    letI := coefficientHomologyModule ρ hl hr 0
    s • zeroClassMap k A M m = zeroClassMap k A M (ρ s m) := by
  letI := coefficientHomologyModule ρ hl hr 0
  have h := congrArg (fun f => f.hom ((zeroEquiv k A M).symm m))
    (coefficientHomologyEndRingHom_zero_class ρ hl hr s)
  change (coefficientHomologyEndRingHom ρ hl hr 0 s).asHom.hom
    (zeroClassMap k A M m) =
      (chainComplex k A M).isoHomologyι₀.inv.hom
        (((chainComplex k A M).pOpcycles 0).hom
          ((((coefficientEndRingHom ρ hl hr s).asHom).f 0).hom
            ((zeroEquiv k A M).symm m))) at h
  rw [coefficientEndRingHom_zero_coordinate] at h
  exact h

variable {N : Type*} [AddCommGroup N] [Module k N] [Module S N]
  (f : M →ₗ[k] N)
  (hf : ∀ (a : A) (m : M), f (a • m - MulOpposite.op a • m) = 0)
  (hρ : ∀ (s : S) (m : M), f (ρ s m) = s • f m)

include hρ in
/-- A coefficient-equivariant, boundary-vanishing functional descends equivariantly. -/
theorem descZero_coefficient_smul (s : S) (x : homology k A M 0) :
    letI := coefficientHomologyModule ρ hl hr 0
    descZero k A M f hf (s • x) = s • descZero k A M f hf x := by
  letI := coefficientHomologyModule ρ hl hr 0
  obtain ⟨m, rfl⟩ := zeroClassMap_surjective k A M x
  rw [coefficientHomologyModule_zeroClassMap, descZero_zeroClassMap, descZero_zeroClassMap]
  exact hρ s m

/-- The original degree-zero descent bundled over the external coefficient ring. -/
def descZeroCoefficientLinear :
    letI := coefficientHomologyModule ρ hl hr 0
    homology k A M 0 →ₗ[S] N := by
  letI := coefficientHomologyModule ρ hl hr 0
  exact
    { toFun := descZero k A M f hf
      map_add' := (descZero k A M f hf).map_add
      map_smul' := descZero_coefficient_smul ρ hl hr f hf hρ }

/-- The coefficient-linear descent retains the exact original coefficient functional. -/
@[simp]
theorem descZeroCoefficientLinear_zeroClassMap (m : M) :
    descZeroCoefficientLinear ρ hl hr f hf hρ (zeroClassMap k A M m) = f m :=
  descZero_zeroClassMap k A M f hf m

/-- A coefficient-linear map with this class characteristic is the original descent. -/
theorem descZeroCoefficientLinear_unique
    (g : letI := coefficientHomologyModule ρ hl hr 0; homology k A M 0 →ₗ[S] N)
    (hg : ∀ m, g (zeroClassMap k A M m) = f m) :
    g = descZeroCoefficientLinear ρ hl hr f hf hρ := by
  letI : Module S (homology k A M 0).carrier := coefficientHomologyModule ρ hl hr 0
  apply LinearMap.ext
  intro x
  obtain ⟨m, rfl⟩ := zeroClassMap_surjective k A M x
  rw [hg, descZeroCoefficientLinear_zeroClassMap]

end ModuleCat.Algebra.Hochschild
