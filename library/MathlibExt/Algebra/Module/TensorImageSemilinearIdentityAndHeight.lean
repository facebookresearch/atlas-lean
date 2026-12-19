/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageSemilinearOriginalConnecting

/-!
# Actual semilinear identity maps and original connecting height coherence

Fix an arbitrary commutative ring R and original source/coefficient maps
with independent carrier worlds. Identity ring and module maps give
identity on the actual tensor-image, tensor-kernel and original
image-quotient objects, using the native semilinear constructors.

For an exact coefficient pair with surjective last map, the original
native connecting map is independent of its auxiliary common lift
height. This equality is earned from the actual semilinear identity
square and the original connecting transport theorem, without supplying
a chart isomorphism or a desired equality as an input.

Source: native tensor identity, actual quotient values and original
semilinear connecting naturality with two independent heights.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorImageSemilinearIdentityAndHeight

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorImageSemilinearOriginalSquares
open MathlibExt.TensorImageSemilinearOriginalQuotients
open MathlibExt.TensorImageSemilinearOriginalConnecting

universe uR uM uN u0 u1 u2 uH vH

variable {R : Type uR} [CommRing R]
variable {M : Type uM} {N : Type uN}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {C₀ : Type u0} {C₁ : Type u1} {C₂ : Type u2}
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup C₂] [Module R C₂]

/-- Actual identity ring and coefficient maps give identity on the
original tensor image. Every original module and image value is retained.

Source: native tensor identity and actual semilinear image-map values. -/
theorem tensorImageSemilinearCoefficientMap_id (f : C₀ →ₗ[R] C₁) :
    tensorImageSemilinearCoefficientMap (RingHom.id R) f f
      (LinearMap.id : M →ₗ[R] M) LinearMap.id LinearMap.id (by simp) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  simp only [tensorImageSemilinearCoefficientMap_value, TensorProduct.map_id, LinearMap.id_apply]

/-- Actual identity ring, source and coefficient maps give identity on
the original tensor kernel. No kernel-comparison isomorphism is assumed.

Source: native tensor identity and actual semilinear kernel-map values. -/
theorem tensorImageSemilinearKernelMap_id (i : M →ₗ[R] N) :
    tensorImageSemilinearKernelMap (RingHom.id R) i i LinearMap.id LinearMap.id
      (LinearMap.id : C₂ →ₗ[R] C₂) (by simp) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [tensorImageSemilinearKernelMap_value, TensorProduct.map_id, LinearMap.id_apply]

/-- Actual identity ring, source and coefficient maps give identity on
the specified original image quotient. Both quotient projections and
original tensor images remain fixed.

Source: actual semilinear quotient values and the original image identity. -/
theorem tensorImageSemilinearCokernelMap_id (f : C₀ →ₗ[R] C₁) (i : M →ₗ[R] N) :
    tensorImageSemilinearCokernelMap (RingHom.id R) f f i i
      LinearMap.id LinearMap.id LinearMap.id LinearMap.id (by simp) (by simp) = LinearMap.id := by
  apply LinearMap.ext
  intro y
  obtain ⟨z, rfl⟩ := (tensorImageSourceMap f i).range.mkQ_surjective y
  simp only [tensorImageSemilinearCokernelMap_mkQ, tensorImageSemilinearCoefficientMap_id,
    LinearMap.id_apply]

/-- The original native connecting map retains its actual value when
the common lift height changes from uH to vH. All coefficient maps,
exactness/surjectivity witnesses and original source i are unchanged.

Source: actual semilinear identity naturality, with both connecting heights independent. -/
theorem tensorImageOriginalConnecting_height_independent
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N) :
    tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i =
      tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, vH} f g hfg hg i := by
  have hs : (tensorImageSemilinearCokernelMap (RingHom.id R) f f i i
      LinearMap.id LinearMap.id LinearMap.id LinearMap.id (by simp) (by simp)).comp
        (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i) =
    (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, vH} f g hfg hg i).comp
      (tensorImageSemilinearKernelMap (RingHom.id R) i i LinearMap.id LinearMap.id
        (LinearMap.id : C₂ →ₗ[R] C₂) (by simp)) :=
    tensorImageSemilinearOriginalConnecting_naturality (RingHom.id R)
      f g hfg hg f g hfg hg i i LinearMap.id LinearMap.id
        LinearMap.id LinearMap.id LinearMap.id (by simp) (by simp) (by simp)
  simpa only [tensorImageSemilinearCokernelMap_id, tensorImageSemilinearKernelMap_id,
    LinearMap.id_comp, LinearMap.comp_id] using hs

end MathlibExt.TensorImageSemilinearIdentityAndHeight
