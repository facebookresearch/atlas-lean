/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.IntegerPrimary.CategoryFunctors
public import MathlibExt.Algebra.Module.IntegerPrimary.StageKernels

/-!
# Actual categorical scalar kernels in native primary support

The native module-category kernel chart and original finite-stage inclusion
compose to the actual primary support map. Its original kernel inclusion is
retained exactly, and arbitrary original ring-linear coefficients commute with
that map. No new generic kernel-comparison factory or preservation premise is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

universe u v w

variable (R : Type u) [Ring R]
variable (M : Type v) [AddCommGroup M] [Module R M]

/-- The actual original scalar-power kernel maps to its existing native primary support. -/
def integerPrimaryFromPowerKernel (p : ℤ) (r : ℕ) :
    kernel (p ^ r • 𝟙 (ModuleCat.of R M)) ⟶
      ModuleCat.of R (Submodule.integerPrimaryOverRing R M p) :=
  (kernelIsoKer (p ^ r • 𝟙 (ModuleCat.of R M))).hom ≫
    ofHom (Submodule.integerPrimaryStageInclusion R M p r)

/-- The primary support map retains the actual original categorical kernel inclusion. -/
@[reassoc] theorem integerPrimaryFromPowerKernel_subtype (p : ℤ) (r : ℕ) :
    integerPrimaryFromPowerKernel R M p r ≫
      ofHom (Submodule.integerPrimaryOverRing R M p).subtype =
        kernel.ι (p ^ r • 𝟙 (ModuleCat.of R M)) := by
  rw [integerPrimaryFromPowerKernel, Category.assoc]
  change (kernelIsoKer (p ^ r • 𝟙 (ModuleCat.of R M))).hom ≫
    ofHom (p ^ r • (LinearMap.id : M →ₗ[R] M)).ker.subtype = _
  exact kernelIsoKer_hom_ker_subtype _

/-- The primary support map retains the actual original kernel representative. -/
theorem integerPrimaryFromPowerKernel_value (p : ℤ) (r : ℕ)
    (x : kernel (p ^ r • 𝟙 (ModuleCat.of R M))) :
    (integerPrimaryFromPowerKernel R M p r).hom x =
      ⟨(kernel.ι (p ^ r • 𝟙 (ModuleCat.of R M))).hom x, by
        apply (Submodule.integerPrimaryOverRing_mem_iff R M p _).2
        refine ⟨r, ?_⟩
        have H := congrArg (fun f => f.hom x)
          (kernel.condition (p ^ r • 𝟙 (ModuleCat.of R M)))
        simpa [ModuleCat.hom_comp] using H⟩ := by
  apply Subtype.ext
  have H := congrArg (fun f => f.hom x) (integerPrimaryFromPowerKernel_subtype R M p r)
  simpa [ModuleCat.hom_comp] using H

/-- Original coefficient maps commute with the actual categorical kernel-to-primary map. -/
@[reassoc] theorem integerPrimaryFromPowerKernel_naturality
    {N : Type w} [AddCommGroup N] [Module R N] (p : ℤ) (r : ℕ) (u : M →ₗ[R] N) :
    kernel.map (p ^ r • 𝟙 (ModuleCat.of R M)) (p ^ r • 𝟙 (ModuleCat.of R N))
        (ofHom u) (ofHom u) (by simp [Preadditive.zsmul_comp, Preadditive.comp_zsmul]) ≫
        integerPrimaryFromPowerKernel R N p r =
      integerPrimaryFromPowerKernel R M p r ≫
        ofHom (Submodule.integerPrimaryOverRingMap R p u) := by
  letI : Mono (ofHom (Submodule.integerPrimaryOverRing R N p).subtype) :=
    (mono_iff_injective _).2 (Submodule.injective_subtype _)
  apply (cancel_mono (ofHom (Submodule.integerPrimaryOverRing R N p).subtype)).1
  calc
    (kernel.map (p ^ r • 𝟙 (ModuleCat.of R M)) (p ^ r • 𝟙 (ModuleCat.of R N))
        (ofHom u) (ofHom u) (by simp [Preadditive.zsmul_comp, Preadditive.comp_zsmul]) ≫
        integerPrimaryFromPowerKernel R N p r) ≫
        ofHom (Submodule.integerPrimaryOverRing R N p).subtype =
          kernel.ι (p ^ r • 𝟙 (ModuleCat.of R M)) ≫ ofHom u := by
      simp [kernel.map, Category.assoc, integerPrimaryFromPowerKernel_subtype]
    _ = integerPrimaryFromPowerKernel R M p r ≫
        ofHom (Submodule.integerPrimaryOverRing R M p).subtype ≫ ofHom u := by
      rw [integerPrimaryFromPowerKernel_subtype]
    _ = (integerPrimaryFromPowerKernel R M p r ≫
        ofHom (Submodule.integerPrimaryOverRingMap R p u)) ≫
        ofHom (Submodule.integerPrimaryOverRing R N p).subtype := by
      rw [Category.assoc]
      congr 1
      apply ModuleCat.hom_ext
      exact (Submodule.integerPrimaryOverRingMap_subtype R p u).symm

end ModuleCat
