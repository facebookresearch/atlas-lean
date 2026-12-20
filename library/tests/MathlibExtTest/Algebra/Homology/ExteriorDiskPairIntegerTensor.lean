/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ExteriorDiskPairScalar
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega

/-!
# Integral homology doubling and nonflat coefficient loss

The disk map that doubles its first factor and fixes its second factor
acts as doubling on degree-one exterior homology. The computed
integer coordinate proves this map monic and non-surjective. Tensoring
with `ZMod 2` sends it to zero on a detected nonzero tensor module.
The same additive coefficient functor still preserves the contraction
of the original disk pair.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.ExteriorDiskPairIntegerTensor

open CategoryTheory Limits HomologicalComplex MonoidalCategory exteriorPower
open scoped TensorProduct

local notation "Z" => ModuleCat.of ℤ ℤ
local notation "K" => ChainComplex.diskPair ℤ Z Z
local notation "E" => exteriorDiskPair ℤ Z Z
local notation "H" => E.homology 1
local notation "P" => (exteriorDiskPairScalarHomologyIso ℤ).hom

/-- The integral disk map doubles the first factor and fixes the second.

\(E(2,1):E\to E\).

Source: derived here. -/
def integralDiskDouble : E ⟶ E := exteriorDiskPairScalarMap ℤ 2 1

/-- Its degree-one homology map is scalar doubling.

\(H_1(E(2,1))=2\,\mathrm{id}_H\).

Source: derived here. -/
theorem integralDiskDouble_homology :
    HomologicalComplex.homologyMap integralDiskDouble 1 = (2 : ℤ) • (𝟙 H) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hi : Function.Injective P := (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hi
  have h := congrArg (fun f => f x) (exteriorDiskPairScalarMap_homology ℤ 2 1)
  change P (HomologicalComplex.homologyMap integralDiskDouble 1 x) = (2 * 1) * P x at h
  change P (HomologicalComplex.homologyMap integralDiskDouble 1 x) = P ((2 : ℤ) • x)
  rw [map_smul, smul_eq_mul]
  simpa only [mul_one] using h

/-- Doubling on the computed integral homology module is injective.

\(2x=2y\Longrightarrow x=y\text{ in }H\).

Source: derived here. -/
theorem integral_homology_double_injective : Function.Injective ((2 : ℤ) • (𝟙 H)) := by
  intro x y h
  have hi : Function.Injective P := (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hi
  change (2 : ℤ) • x = (2 : ℤ) • y at h
  have hp := congrArg P h
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hp
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hp

/-- The homology map of the integral disk action is monic.

\(H_1(E(2,1))\text{ is monic}\).

Source: derived here. -/
theorem integralDiskDouble_homology_mono :
    Mono (HomologicalComplex.homologyMap integralDiskDouble 1) := by
  rw [integralDiskDouble_homology, ModuleCat.mono_iff_injective]
  exact integral_homology_double_injective

/-- The mixed unit class is not in the image of integral homology doubling.

\(g\notin\operatorname{im}(2:H\to H)\).

Source: derived here. -/
theorem integral_class_no_half (x : H) :
    HomologicalComplex.homologyMap integralDiskDouble 1 x ≠ exteriorDiskPairScalarClass ℤ := by
  intro h
  rw [integralDiskDouble_homology] at h
  have hp := congrArg P h
  change P ((2 : ℤ) • x) = P (exteriorDiskPairScalarClass ℤ) at hp
  rw [map_smul, exteriorDiskPairScalarClass_readout, smul_eq_mul] at hp
  omega

/-- Integral homology doubling is not surjective.

\(H_1(E(2,1))\text{ is not surjective}\).

Source: derived here. -/
theorem integralDiskDouble_homology_not_surjective :
    ¬Function.Surjective (HomologicalComplex.homologyMap integralDiskDouble 1) := by
  intro h
  obtain ⟨x, hx⟩ := h (exteriorDiskPairScalarClass ℤ)
  exact integral_class_no_half x hx

/-- The coefficient functor is tensoring with the exponent-two integral module.

\(F=(\mathbf Z/2)\otimes_{\mathbf Z}(-)\).

Source: derived here. -/
def tensorTwo : ModuleCat ℤ ⥤ ModuleCat ℤ := tensorLeft (ModuleCat.of ℤ (ZMod 2))

private theorem two_smul_mod_two (x : ZMod 2) : (2 : ℤ) • x = 0 := by
  norm_num [zsmul_eq_mul]

/-- The coefficient image of the homology doubling map is zero.

\(F(H_1(E(2,1)))=0\).

Source: derived here. -/
theorem tensorTwo_integralDiskDouble_homology_eq_zero :
    tensorTwo.map (HomologicalComplex.homologyMap integralDiskDouble 1) = 0 := by
  rw [integralDiskDouble_homology]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  refine TensorProduct.inductionOn t ?_ ?_
  · intro s x
    change s ⊗ₜ[ℤ] ((2 : ℤ) • x) = 0
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', two_smul_mod_two,
      TensorProduct.zero_tmul]
  · intro u v hu hv
    simp only [map_add, hu, hv, add_zero]

/-- The coefficient tensor module has a nonzero mixed unit tensor.

\(1\otimes g\ne0\text{ in }(\mathbf Z/2)\otimes_{\mathbf Z}H\).

Source: derived here. -/
theorem tensorTwo_mixed_unit_ne_zero :
    (1 : ZMod 2) ⊗ₜ[ℤ] exteriorDiskPairScalarClass ℤ ≠ 0 := by
  intro h
  let r : (ZMod 2) ⊗[ℤ] H →ₗ[ℤ] ZMod 2 :=
    (TensorProduct.rid ℤ (ZMod 2)).toLinearMap.comp
      (TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2) P.hom)
  have hr := congrArg r h
  have h₀ : (1 : ZMod 2) = 0 := by
    simpa only [r, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      exteriorDiskPairScalarClass_readout, TensorProduct.rid_tmul, one_smul, map_zero] using hr
  exact one_ne_zero h₀

/-- The tensor coefficient image of the originally monic homology map is not monic.

\(F(H_1(E(2,1)))\text{ is not monic}\).

Source: derived here. -/
theorem tensorTwo_integralDiskDouble_homology_not_mono :
    ¬Mono (tensorTwo.map (HomologicalComplex.homologyMap integralDiskDouble 1)) := by
  rw [ModuleCat.mono_iff_injective]
  intro h
  apply tensorTwo_mixed_unit_ne_zero
  apply h
  rw [tensorTwo_integralDiskDouble_homology_eq_zero]
  rfl

/-- This additive coefficient functor still transports the original disk contraction.

\(\mathrm{id}_{F(K)}\simeq0\).

Source: derived here. -/
theorem tensorTwo_original_disk_contractible :
    Nonempty (Homotopy (𝟙 ((tensorTwo.mapHomologicalComplex (ComplexShape.down ℕ)).obj K)) 0) :=
  ⟨ChainComplex.diskPairMappedContraction ℤ Z Z tensorTwo⟩

/-- Its original zero quasi-isomorphism also remains a quasi-isomorphism.

\(0:F(K)\to F(K)\text{ is a quasi-isomorphism}\).

Source: derived here. -/
theorem tensorTwo_original_disk_zero_quasiIso :
    QuasiIso (0 : (tensorTwo.mapHomologicalComplex (ComplexShape.down ℕ)).obj K ⟶
      (tensorTwo.mapHomologicalComplex (ComplexShape.down ℕ)).obj K) :=
  ChainComplex.diskPairMapped_zero_quasiIso ℤ Z Z tensorTwo

end MathlibExtTest.ExteriorDiskPairIntegerTensor
