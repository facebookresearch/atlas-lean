/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.IntegerPrimary.Quotients
public import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# Native categorical kernel and coinvariant charts for integer primary support

The native module-category kernel chart applied to the actual primary quotient
projection gives the primary submodule. The native cokernel-range-quotient chart
applied to its original subtype inclusion gives the primary quotient. Both charts
retain the original categorical inclusion and projection; their coefficient-ring
and module universes remain independent.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

universe u v

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M] (p : ℤ)

/-- The actual primary quotient projection has the native primary categorical kernel. -/
def integerPrimaryKernelQuotientIso :
    kernel (ofHom (Submodule.integerPrimaryOverRing R M p).mkQ) ≅
      ModuleCat.of R (Submodule.integerPrimaryOverRing R M p) :=
  kernelIsoKer (ofHom (Submodule.integerPrimaryOverRing R M p).mkQ) ≪≫
    (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ (Submodule.integerPrimaryOverRing R M p))).toModuleIso

/-- The native kernel chart retains the actual original primary subtype inclusion. -/
@[reassoc] theorem integerPrimaryKernelQuotientIso_hom_subtype :
    (integerPrimaryKernelQuotientIso R M p).hom ≫
      ofHom (Submodule.integerPrimaryOverRing R M p).subtype =
        kernel.ι (ofHom (Submodule.integerPrimaryOverRing R M p).mkQ) := by
  apply ModuleCat.hom_ext
  ext x
  have H := congrArg (fun f => f.hom x)
    (kernelIsoKer_hom_ker_subtype (ofHom (Submodule.integerPrimaryOverRing R M p).mkQ))
  simpa [integerPrimaryKernelQuotientIso, ModuleCat.hom_comp] using H

/-- The inverse native kernel chart retains the original inclusion characteristic. -/
@[reassoc] theorem integerPrimaryKernelQuotientIso_inv_ι :
    (integerPrimaryKernelQuotientIso R M p).inv ≫
      kernel.ι (ofHom (Submodule.integerPrimaryOverRing R M p).mkQ) =
        ofHom (Submodule.integerPrimaryOverRing R M p).subtype := by
  rw [← integerPrimaryKernelQuotientIso_hom_subtype R M p]
  simp

/-- The original primary inclusion has its actual native categorical coinvariant quotient. -/
def integerPrimaryCokernelSubtypeIso :
    cokernel (ofHom (Submodule.integerPrimaryOverRing R M p).subtype) ≅
      ModuleCat.of R (M ⧸ Submodule.integerPrimaryOverRing R M p) :=
  cokernelIsoRangeQuotient (ofHom (Submodule.integerPrimaryOverRing R M p).subtype) ≪≫
    (Submodule.quotEquivOfEq _ _
      (Submodule.range_subtype (Submodule.integerPrimaryOverRing R M p))).toModuleIso

/-- The native coinvariant chart retains the actual original primary quotient projection. -/
@[reassoc] theorem integerPrimaryCokernelSubtypeIso_π_hom :
    cokernel.π (ofHom (Submodule.integerPrimaryOverRing R M p).subtype) ≫
      (integerPrimaryCokernelSubtypeIso R M p).hom =
        ofHom (Submodule.integerPrimaryOverRing R M p).mkQ := by
  rw [integerPrimaryCokernelSubtypeIso, Iso.trans_hom, ← Category.assoc,
    cokernel_π_cokernelIsoRangeQuotient_hom]
  apply ModuleCat.hom_ext
  ext x
  simp [ModuleCat.hom_comp, Submodule.quotEquivOfEq_mk]

/-- The inverse native coinvariant chart retains the original categorical projection. -/
@[reassoc] theorem integerPrimaryCokernelSubtypeIso_mkQ_inv :
    ofHom (Submodule.integerPrimaryOverRing R M p).mkQ ≫
      (integerPrimaryCokernelSubtypeIso R M p).inv =
        cokernel.π (ofHom (Submodule.integerPrimaryOverRing R M p).subtype) := by
  apply (cancel_mono (integerPrimaryCokernelSubtypeIso R M p).hom).1
  simp [Category.assoc, integerPrimaryCokernelSubtypeIso_π_hom]

end ModuleCat
