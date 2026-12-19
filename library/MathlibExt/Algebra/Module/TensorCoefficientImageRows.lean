/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Original coefficient exact pairs give actual image-corrected tensor rows

Fix a commutative ring R, original coefficient maps f:C₀→C₁ and g:C₁→C₂
forming an exact pair with g surjective, and an arbitrary R-module M. Native
right exactness gives range(id_M⊗f)=ker(id_M⊗g). The actual range inclusion
therefore forms an exact row ending in M⊗C₂, and is injective by its subtype.

No flatness or injectivity of id_M⊗f is assumed. Every first-term element is
its original tensor image, retaining the coefficient maps and module worlds.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM u0 u1 u2

namespace MathlibExt.TensorCoefficientImageRows

open TensorProduct

variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {C₀ : Type u0} [AddCommGroup C₀] [Module R C₀]
variable {C₁ : Type u1} [AddCommGroup C₁] [Module R C₁]
variable {C₂ : Type u2} [AddCommGroup C₂] [Module R C₂]

/-- For original f,g with exact coefficient pair and surjective g, an actual
image tensor in range(f_M) is killed by g_M. Its original representative and
both coefficient maps are retained.

Source: native tensor right exactness of the original coefficient pair. -/
theorem tensorImageRow_zero (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (x : (f.lTensor M).range) : (g.lTensor M) x.val = 0 := by
  have ht := _root_.lTensor_exact M hfg hg
  obtain ⟨y, hy⟩ := x.property
  rw [← hy]
  exact (ht _).mpr ⟨y, rfl⟩

/-- The actual image inclusion and final tensor map form an exact original
row range(f_M)→M⊗C₁→M⊗C₂, with no tensor-left-injectivity premise.

Source: native tensor right exactness and actual range representatives. -/
theorem tensorImageRow_exact (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Exact (f.lTensor M).range.subtype (g.lTensor M) := by
  have ht := _root_.lTensor_exact M hfg hg
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (ht x).mp hx
    exact ⟨⟨x, ⟨y, hy⟩⟩, rfl⟩
  · rintro ⟨y, hy⟩
    rw [← hy]
    exact tensorImageRow_zero f g hfg hg y

/-- The first actual image-row map is injective because it is the native
subtype inclusion, independently of injectivity of the original f_M.

Source: native subtype equality for the actual tensor range. -/
theorem tensorImageRow_first_injective (f : C₀ →ₗ[R] C₁) :
    Function.Injective (f.lTensor M).range.subtype := by
  intro x y h
  exact Subtype.ext h

/-- The last actual image-row map is surjective, earned from the original
coefficient surjection g and native tensor right exactness.

Source: native `LinearMap.lTensor_surjective`. -/
theorem tensorImageRow_last_surjective (g : C₁ →ₗ[R] C₂)
    (hg : Function.Surjective g) : Function.Surjective (g.lTensor M) :=
  LinearMap.lTensor_surjective M hg

/-- The original image row is an actual short exact linear row: its first
subtype map is injective, it is exact, and its last tensor map is surjective.
All original coefficient exactness data remain explicit; no flatness is added.

Source: actual range inclusion, native exactness and tensor surjectivity. -/
theorem tensorImageRow_shortExact (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Injective (f.lTensor M).range.subtype ∧
      Function.Exact (f.lTensor M).range.subtype (g.lTensor M) ∧
      Function.Surjective (g.lTensor M) :=
  ⟨tensorImageRow_first_injective f, tensorImageRow_exact f g hfg hg,
    tensorImageRow_last_surjective g hg⟩

/-- The actual image-row zero composite is the original linear map equation
 g_M∘ι_range=0, suitable for the native short-complex constructor.

Source: the earned actual image-row exactness. -/
theorem tensorImageRow_comp_zero (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    (g.lTensor M).comp (f.lTensor M).range.subtype = 0 :=
  (tensorImageRow_exact f g hfg hg).linearMap_comp_eq_zero

end MathlibExt.TensorCoefficientImageRows
