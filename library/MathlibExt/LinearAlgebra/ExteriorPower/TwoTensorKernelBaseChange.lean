/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorKernelSymmetrization
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Two-torsion of the scalar-extended kernel inclusion

The symmetrizer after the wedge-kernel inclusion is multiplication by two.
After scalar extension this remains the coefficient scalar two. Thus
every element lost by the extended inclusion is two-torsion. If two is a
coefficient unit, the extended inclusion is injective. These are statements
about the native scalar-extension maps and require no flatness assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uS

namespace exteriorPower

open scoped TensorProduct

variable (R : Type uR) [CommRing R]
  (M : Type uM) [AddCommGroup M] [Module R M]
  (S : Type uS) [CommRing S] [Algebra R S]

/-- Scalar extension preserves the symmetrizer/inclusion identity with coefficient scalar two.

\((S\otimes\sigma_M)(S\otimes i_M)=2,1_{S\otimes\ker\mu_M}\).

Source: derived here. -/
theorem kernelSymmetrization_baseChange_comp_inclusion :
    ((twoTensorKernelSymmetrization R M).baseChange S).comp
        ((LinearMap.ker (twoTensorWedge R M)).subtype.baseChange S) =
      (2 : S) • (LinearMap.id : S ⊗[R] LinearMap.ker (twoTensorWedge R M) →ₗ[S]
        S ⊗[R] LinearMap.ker (twoTensorWedge R M)) := by
  apply LinearMap.ext
  intro x
  change (twoTensorKernelSymmetrization R M).baseChange S
      ((LinearMap.ker (twoTensorWedge R M)).subtype.baseChange S x) = (2 : S) • x
  refine TensorProduct.inductionOn x ?_ ?_
  · intro s d
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, kernelSymmetrization_subtype,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    simp only [Algebra.smul_def, map_ofNat]
  · intro x y hx hy
    simp only [map_add, hx, hy, smul_add]

/-- The actual kernel of the extended inclusion is annihilated by two.

\((S\otimes i_M)(x)=0\Longrightarrow2x=0\).

Source: derived here. -/
theorem kernel_inclusion_baseChange_two_torsion
    (x : S ⊗[R] LinearMap.ker (twoTensorWedge R M))
    (hx : (LinearMap.ker (twoTensorWedge R M)).subtype.baseChange S x = 0) :
    (2 : S) • x = 0 := by
  have h := LinearMap.congr_fun (kernelSymmetrization_baseChange_comp_inclusion R M S) x
  change (twoTensorKernelSymmetrization R M).baseChange S
      ((LinearMap.ker (twoTensorWedge R M)).subtype.baseChange S x) = (2 : S) • x at h
  rw [hx, map_zero] at h
  exact h.symm

/-- Invertible coefficient two makes the scalar-extended inclusion injective.

\(2\in S^\times\Longrightarrow\operatorname{Injective}(S\otimes i_M)\).

Source: derived here. -/
theorem kernel_inclusion_baseChange_injective_of_unit_two (u : Sˣ) (hu : (u : S) = 2) :
    Function.Injective ((LinearMap.ker (twoTensorWedge R M)).subtype.baseChange S) := by
  intro x y h
  have hk : (LinearMap.ker (twoTensorWedge R M)).subtype.baseChange S (x - y) = 0 := by
    rw [map_sub, h, sub_self]
  have h2 := kernel_inclusion_baseChange_two_torsion R M S (x - y) hk
  have hi : (↑u⁻¹ : S) * (2 : S) = 1 := by rw [← hu]; simp
  apply sub_eq_zero.mp
  calc
    x - y = (↑u⁻¹ : S) • ((2 : S) • (x - y)) := by
      rw [smul_smul, hi, one_smul]
    _ = 0 := by rw [h2, smul_zero]

end exteriorPower
