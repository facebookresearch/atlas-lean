/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ExactFourTermBoundaryHomologyCharts
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Tactic.Abel

/-!
# Obstruction classes and lift fibers for transported module boundaries

The second mapped interior homology contains the obstruction to lifting a last-kernel
class through the transported boundary. Vanishing of this explicit class is equivalent
to existence of a lift. Once one lift is given, the complete lift fiber is a translate
of the first mapped interior homology, with its native kernel inclusion as the correction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC uR vM

namespace CategoryTheory.ComposableArrows.Exact

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {R : Type uR} [Ring R]
  {S : ComposableArrows C 3} (hS : S.Exact)
  (H : C ⥤ ModuleCat.{vM} R) [H.Additive]

local notation "T₁" => (hS.sc' 0 1 2).map H
local notation "T₂" => (hS.sc' 1 2 3).map H
local notation "B" => hS.fourTermBoundaryTransport H
local notation "U" => cokernel (H.map (S.map' 0 1))
local notation "V" => kernel (H.map (S.map' 2 3))

/-- The native second mapped homology receives the actual boundary obstruction class. -/
def boundaryObstruction : V ⟶ T₂.homology :=
  cokernel.π B ≫ (hS.secondMappedHomologyCokernelIso H).inv

/-- Every actual boundary lift has zero obstruction. -/
@[reassoc]
theorem boundary_comp_obstruction : B ≫ hS.boundaryObstruction H = 0 := by
  rw [boundaryObstruction, ← Category.assoc, cokernel.condition, zero_comp]

/-- The obstruction readout agrees with the native quotient of the last mapped cycles. -/
theorem boundaryObstruction_cycles :
    hS.boundaryObstruction H = T₂.cyclesIsoKernel.inv ≫ T₂.homologyπ :=
  hS.cokernelπ_secondMappedHomologyCokernelIso_inv H

/-- A native cokernel projection vanishes precisely on values of the actual boundary map. -/
theorem boundaryCokernel_zero_iff_lift (y : V) :
    (cokernel.π B) y = 0 ↔ ∃ z : U, B z = y := by
  let T := ShortComplex.mk B (cokernel.π B) (cokernel.condition B)
  have hT : T.Exact := by
    rw [ShortComplex.exact_iff_mono_cokernel_desc]
    have he : cokernel.desc B (cokernel.π B) (cokernel.condition B) = 𝟙 _ := by
      apply (cancel_epi (cokernel.π B)).1
      simp only [cokernel.π_desc, Category.comp_id]
    rw [he]
    infer_instance
  change y ∈ LinearMap.ker (cokernel.π B).hom ↔ y ∈ LinearMap.range B.hom
  rw [hT.moduleCat_range_eq_ker]

/-- Vanishing of the second mapped homology obstruction is equivalent to existence of a lift. -/
theorem boundaryObstruction_zero_iff_lift (y : V) :
    hS.boundaryObstruction H y = 0 ↔ ∃ z : U, B z = y := by
  rw [← hS.boundaryCokernel_zero_iff_lift H]
  let e := hS.secondMappedHomologyCokernelIso H
  have hi := (ModuleCat.mono_iff_injective e.inv).1 inferInstance
  constructor
  · intro hy
    apply hi
    simpa only [boundaryObstruction, ModuleCat.comp_apply, map_zero] using hy
  · intro hy
    change e.inv ((cokernel.π B) y) = 0
    rw [hy, map_zero]

/-- With a specified existing lift, differences identify the full lift fiber with the kernel. -/
def boundaryLiftFiberEquivKernel (y : V) (z₀ : U) (hz₀ : B z₀ = y) :
    { z : U // B z = y } ≃ kernel B := by
  let e : kernel B ≃ₗ[R] LinearMap.ker B.hom :=
    (ModuleCat.kernelIsoKer B).toLinearEquiv
  refine {
    toFun := fun z => e.symm ⟨z.val - z₀, ?_⟩
    invFun := fun k => ⟨z₀ + (e k).val, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · change B (z.val - z₀) = 0
    rw [map_sub, z.property, hz₀, sub_self]
  · change B (z₀ + (e k).val) = y
    rw [map_add, hz₀, (e k).property, add_zero]
  · intro z
    apply Subtype.ext
    dsimp only
    rw [e.apply_symm_apply]
    change z₀ + (z.val - z₀) = z.val
    abel
  · intro k
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    change z₀ + (e k).val - z₀ = (e k).val
    abel

/-- The inverse lift chart adds exactly the native boundary-kernel correction. -/
theorem boundaryLiftFiberEquivKernel_symm_val (y : V) (z₀ : U) (hz₀ : B z₀ = y)
    (k : kernel B) :
    ((hS.boundaryLiftFiberEquivKernel H y z₀ hz₀).symm k).val = z₀ + (kernel.ι B) k := by
  change z₀ + ((ModuleCat.kernelIsoKer B).hom k).val = z₀ + (kernel.ι B) k
  congr 1
  exact congrArg (fun f : kernel B ⟶ U => f k) (ModuleCat.kernelIsoKer_hom_ker_subtype B)

/-- The first mapped interior homology parametrizes all lifts of one liftable class. -/
def boundaryLiftFiberEquivHomology (y : V) (z₀ : U) (hz₀ : B z₀ = y) :
    { z : U // B z = y } ≃ T₁.homology :=
  (hS.boundaryLiftFiberEquivKernel H y z₀ hz₀).trans
    (hS.firstMappedHomologyKernelIso H).toLinearEquiv.symm.toEquiv

/-- The homology parameter adds its native inclusion as the unique difference from the anchor. -/
theorem boundaryLiftFiberEquivHomology_symm_val (y : V) (z₀ : U) (hz₀ : B z₀ = y)
    (a : T₁.homology) :
    ((hS.boundaryLiftFiberEquivHomology H y z₀ hz₀).symm a).val =
      z₀ + (kernel.ι B) ((hS.firstMappedHomologyKernelIso H).hom a) := by
  exact hS.boundaryLiftFiberEquivKernel_symm_val H y z₀ hz₀
    ((hS.firstMappedHomologyKernelIso H).hom a)

end CategoryTheory.ComposableArrows.Exact
