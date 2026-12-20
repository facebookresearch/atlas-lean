/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-!
# Naturality of the native cokernel-lift homology chart

The native homology isomorphism to the cokernel of the cycle lift is
compatible with the cycle projection and with every morphism of short
complexes. Its induced cokernel map uses the original left component and
the native kernel map of the right square. These formulas also hold in
the inverse direction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  (S : ShortComplex C)

private theorem canonicalLeftData_cyclesIso :
    (LeftHomologyData.ofHasKernelOfHasCokernel S).cyclesIso = S.cyclesIsoKernel := by
  apply Iso.ext
  apply (cancel_mono (kernel.ι S.g)).1
  have h : S.cyclesIsoKernel.hom ≫ kernel.ι S.g = S.iCycles := kernel.lift_ι _ _ _
  rw [h]
  exact (LeftHomologyData.ofHasKernelOfHasCokernel S).cyclesIso_hom_comp_i

/-- The canonical cokernel-lift chart identifies the homology and cokernel projections. -/
@[reassoc]
theorem homologyIsoCokernelLift_π :
    S.homologyπ ≫ S.homologyIsoCokernelLift.hom =
      S.cyclesIsoKernel.hom ≫ cokernel.π (kernel.lift S.g S.f S.zero) := by
  let h := LeftHomologyData.ofHasKernelOfHasCokernel S
  change S.homologyπ ≫ h.homologyIso.hom =
    S.cyclesIsoKernel.hom ≫ cokernel.π (kernel.lift S.g S.f S.zero)
  rw [← canonicalLeftData_cyclesIso S]
  exact h.homologyπ_comp_homologyIso_hom

/-- The inverse chart sends the chosen cokernel projection to the homology projection. -/
@[reassoc]
theorem homologyIsoCokernelLift_π_inv :
    cokernel.π (kernel.lift S.g S.f S.zero) ≫ S.homologyIsoCokernelLift.inv =
      S.cyclesIsoKernel.inv ≫ S.homologyπ := by
  let h := LeftHomologyData.ofHasKernelOfHasCokernel S
  change cokernel.π (kernel.lift S.g S.f S.zero) ≫ h.homologyIso.inv =
    S.cyclesIsoKernel.inv ≫ S.homologyπ
  rw [← canonicalLeftData_cyclesIso S]
  exact h.π_comp_homologyIso_inv

variable {S} {T : ShortComplex C} (φ : S ⟶ T)

/-- Cycle-kernel isomorphisms intertwine the original right square. -/
theorem cyclesIsoKernel_naturality :
    cyclesMap φ ≫ T.cyclesIsoKernel.hom =
      S.cyclesIsoKernel.hom ≫ kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm := by
  apply (cancel_mono (kernel.ι T.g)).1
  have hl : (cyclesMap φ ≫ T.cyclesIsoKernel.hom) ≫ kernel.ι T.g =
      S.iCycles ≫ φ.τ₂ := by
    simp only [Category.assoc, cyclesIsoKernel_hom, kernel.lift_ι, cyclesMap_i]
  have hr : (S.cyclesIsoKernel.hom ≫
      kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm) ≫ kernel.ι T.g =
      S.iCycles ≫ φ.τ₂ := by
    rw [Category.assoc, kernel.lift_ι, ← Category.assoc, cyclesIsoKernel_hom, kernel.lift_ι]
  exact hl.trans hr.symm

/-- The native homology charts commute with the cokernel map of the cycle-lift square. -/
theorem homologyIsoCokernelLift_naturality :
    homologyMap φ ≫ T.homologyIsoCokernelLift.hom =
      S.homologyIsoCokernelLift.hom ≫
        cokernel.map (kernel.lift S.g S.f S.zero) (kernel.lift T.g T.f T.zero) φ.τ₁
          (kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm)
          (kernel.lift_map S.f S.g S.zero T.f T.g T.zero
            φ.τ₁ φ.τ₂ φ.τ₃ φ.comm₁₂.symm φ.comm₂₃.symm) := by
  let b := kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm
  let k := cokernel.map (kernel.lift S.g S.f S.zero) (kernel.lift T.g T.f T.zero) φ.τ₁ b
    (kernel.lift_map S.f S.g S.zero T.f T.g T.zero
      φ.τ₁ φ.τ₂ φ.τ₃ φ.comm₁₂.symm φ.comm₂₃.symm)
  have hk : cokernel.π (kernel.lift S.g S.f S.zero) ≫ k =
      b ≫ cokernel.π (kernel.lift T.g T.f T.zero) := by
    simp only [k, cokernel.map, cokernel.π_desc]
  apply (cancel_epi S.homologyπ).1
  change S.homologyπ ≫ (homologyMap φ ≫ T.homologyIsoCokernelLift.hom) = _
  calc
    S.homologyπ ≫ (homologyMap φ ≫ T.homologyIsoCokernelLift.hom) =
        (cyclesMap φ ≫ T.homologyπ) ≫ T.homologyIsoCokernelLift.hom := by
      rw [← Category.assoc, homologyπ_naturality]
    _ = cyclesMap φ ≫
        (T.cyclesIsoKernel.hom ≫ cokernel.π (kernel.lift T.g T.f T.zero)) := by
      rw [Category.assoc, homologyIsoCokernelLift_π]
    _ = (S.cyclesIsoKernel.hom ≫ b) ≫ cokernel.π (kernel.lift T.g T.f T.zero) := by
      rw [← Category.assoc, cyclesIsoKernel_naturality]
    _ = S.cyclesIsoKernel.hom ≫ (cokernel.π (kernel.lift S.g S.f S.zero) ≫ k) := by
      rw [Category.assoc, hk]
    _ = (S.homologyπ ≫ S.homologyIsoCokernelLift.hom) ≫ k := by
      rw [← Category.assoc, homologyIsoCokernelLift_π]
    _ = S.homologyπ ≫ (S.homologyIsoCokernelLift.hom ≫ k) := Category.assoc _ _ _

/-- The inverse homology charts satisfy the same naturality square. -/
theorem homologyIsoCokernelLift_inv_naturality :
    S.homologyIsoCokernelLift.inv ≫ homologyMap φ =
      cokernel.map (kernel.lift S.g S.f S.zero) (kernel.lift T.g T.f T.zero) φ.τ₁
          (kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm)
          (kernel.lift_map S.f S.g S.zero T.f T.g T.zero
            φ.τ₁ φ.τ₂ φ.τ₃ φ.comm₁₂.symm φ.comm₂₃.symm) ≫
        T.homologyIsoCokernelLift.inv := by
  apply (cancel_mono T.homologyIsoCokernelLift.hom).1
  rw [Category.assoc, homologyIsoCokernelLift_naturality,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

end CategoryTheory.ShortComplex
