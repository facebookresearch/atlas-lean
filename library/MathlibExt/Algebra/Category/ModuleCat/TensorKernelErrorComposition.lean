/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.MixedUniverseRightTensor
public import MathlibExt.Algebra.Homology.KernelComparisonErrorComposition
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Composition of tensor coefficient kernel errors

Two independent-universe right tensor functors compose through the native
tensor associator. The induced coefficient-functor isomorphism identifies
their kernel-comparison errors with the error for the combined tensor
factor. The generic comparison-error sequence therefore gives an exact
row relating the first, combined and second tensor errors, with epic last map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe uR uM uQ uP

namespace ModuleCat

variable {R : Type uR} [CommRing R]
  (Q : Type uQ) [AddCommGroup Q] [Module R Q]
  (P : Type uP) [AddCommGroup P] [Module R P]

local notation "F" => rightTensorFunctor (R := R) (uM := uM) Q
local notation "G" => rightTensorFunctor (R := R) (uM := max uM uQ) P
local notation "H" => rightTensorFunctor (R := R) (uM := uM) (Q ⊗[R] P)

/-- The native associator identifies composition of two tensor coefficient functors. -/
def rightTensorAssocNatIso : F ⋙ G ≅ H :=
  NatIso.ofComponents (fun M => (TensorProduct.assoc R M Q P).toModuleIso) (by
    intro M N f
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    intro z p
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul m q =>
      simp only [Functor.comp_map, ModuleCat.hom_comp, LinearMap.comp_apply,
        rightTensorFunctor_map_tmul, TensorProduct.assoc_tmul]
    | add z z' hz hz' =>
      simp only [TensorProduct.add_tmul, map_add, hz, hz'])

variable {M N : ModuleCat.{uM} R} (f : M ⟶ N)

local notation "midIso" =>
  ((F ⋙ G).kernelComparisonCokernelCoefficientNatIso H (rightTensorAssocNatIso Q P)).app
    (Arrow.mk f)
local notation "baseRow" => F.kernelComparisonErrorComposition G f

/-- The combined tensor error sits in the transported native composition-error row. -/
def rightTensorKernelErrorComposition : ShortComplex (ModuleCat.{max uM uQ uP} R) where
  X₁ := G.obj (cokernel (kernelComparison f F))
  X₂ := cokernel (kernelComparison f H)
  X₃ := cokernel (kernelComparison (F.map f) G)
  f := baseRow.f ≫ midIso.hom
  g := midIso.inv ≫ baseRow.g
  zero := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ShortComplex.zero]

/-- The combined-tensor row is exact at its middle comparison error. -/
theorem rightTensorKernelErrorComposition_exact :
    (rightTensorKernelErrorComposition (uM := uM) Q P f).Exact := by
  let e : rightTensorKernelErrorComposition (uM := uM) Q P f ≅ baseRow :=
    ShortComplex.isoMk (Iso.refl _) midIso.symm (Iso.refl _)
      (by
        change 𝟙 _ ≫ baseRow.f = (baseRow.f ≫ midIso.hom) ≫ midIso.inv
        simp only [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id])
      (by
        change midIso.inv ≫ baseRow.g = (midIso.inv ≫ baseRow.g) ≫ 𝟙 _
        rw [Category.comp_id])
  exact ShortComplex.exact_of_iso e.symm (F.kernelComparisonErrorComposition_exact G f)

/-- The final map remains epic under the actual tensor-associator transport. -/
theorem rightTensorKernelErrorComposition_epi_g :
    Epi (rightTensorKernelErrorComposition (uM := uM) Q P f).g := by
  letI := F.kernelComparisonErrorComposition_epi_g G f
  change Epi (midIso.inv ≫ baseRow.g)
  infer_instance

/-- Vanishing of the first and second tensor errors forces vanishing for the combined factor. -/
theorem isZero_combinedTensor_kernelComparison_cokernel
    (hQ : IsZero (cokernel (kernelComparison f F)))
    (hP : IsZero (cokernel (kernelComparison (F.map f) G))) :
    IsZero (cokernel (kernelComparison f H)) :=
  (rightTensorKernelErrorComposition_exact Q P f).isZero_of_both_isZero
    (G.map_isZero hQ) hP

end ModuleCat
