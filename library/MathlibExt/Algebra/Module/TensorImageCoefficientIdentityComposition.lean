/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorCoefficientImageCoefficientMaps

/-!
# Identity and ordered composition of original tensor-image coefficient maps

Let R be a commutative ring, i:M→N an original source, and f,f',f'' three
coefficient maps with independent domain/codomain worlds. Original
coefficient squares a₁f=f'a₀ and b₁f'=f''b₀ earn their composite square.
Write \(\phi_a\) for the actual image map and \(\bar\phi_a\) for the
specified original image-quotient map. The identities and ordered laws
\(\phi_b\circ\phi_a=\phi_{ba}\) and
\(\bar\phi_b\circ\bar\phi_a=\bar\phi_{ba}\) retain the original values.

No exactness, scalar-annihilator, flatness, faithful-reader or expected
comparison input is required for these coefficient laws.

Source: original coefficient-image and quotient values, native lTensor
composition and actual quotient projection surjectivity.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorImageCoefficientIdentityComposition

open MathlibExt.TensorCoefficientImageRows

universe uR uM uN u0 u1 v0 v1 w0 w1

variable {R : Type uR} [CommRing R]
variable {M : Type uM} {N : Type uN}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {C₀ : Type u0} {C₁ : Type u1}
variable {D₀ : Type v0} {D₁ : Type v1}
variable {E₀ : Type w0} {E₁ : Type w1}
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup D₀] [Module R D₀] [AddCommGroup D₁] [Module R D₁]
variable [AddCommGroup E₀] [Module R E₀] [AddCommGroup E₁] [Module R E₁]

/-- Two actual original coefficient squares earn the ordered composite
square \((b_1a_1)f=f''(b_0a_0)\). All six coefficient worlds remain
independent; no desired quotient-map equality is an input.

Source: the two actual linear-map equalities and evaluation at original coefficients. -/
theorem tensorImageCoefficientSquare_comp
    (f : C₀ →ₗ[R] C₁) (f' : D₀ →ₗ[R] D₁) (f'' : E₀ →ₗ[R] E₁)
    (a₀ : C₀ →ₗ[R] D₀) (a₁ : C₁ →ₗ[R] D₁)
    (b₀ : D₀ →ₗ[R] E₀) (b₁ : D₁ →ₗ[R] E₁)
    (ha : a₁.comp f = f'.comp a₀) (hb : b₁.comp f' = f''.comp b₀) :
    (b₁.comp a₁).comp f = f''.comp (b₀.comp a₀) := by
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun ha x
  have hy := LinearMap.congr_fun hb (a₀ x)
  change b₁ (a₁ (f x)) = f'' (b₀ (a₀ x))
  exact (congrArg b₁ hx).trans hy

/-- The actual image coefficient map for identity coefficients is the
identity on \(\operatorname{range}(f_M)\). This retains the native image
subtype and its original tensor values.

Source: actual image-map values and native identity tensor action. -/
theorem tensorImageCoefficientMap_id (f : C₀ →ₗ[R] C₁) :
    tensorImageCoefficientMap (M := M) f f LinearMap.id LinearMap.id (by simp) =
      LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [tensorImageCoefficientMap_value, LinearMap.lTensor_id, LinearMap.id_apply]

/-- The ordered actual image maps satisfy
\(\phi_b\circ\phi_a=\phi_{ba}\). The composite coefficient square is
earned from the two original squares; the tensor image is unchanged.

Source: native tensor-map composition and original image values. -/
theorem tensorImageCoefficientMap_comp
    (f : C₀ →ₗ[R] C₁) (f' : D₀ →ₗ[R] D₁) (f'' : E₀ →ₗ[R] E₁)
    (a₀ : C₀ →ₗ[R] D₀) (a₁ : C₁ →ₗ[R] D₁)
    (b₀ : D₀ →ₗ[R] E₀) (b₁ : D₁ →ₗ[R] E₁)
    (ha : a₁.comp f = f'.comp a₀) (hb : b₁.comp f' = f''.comp b₀) :
    (tensorImageCoefficientMap (M := M) f' f'' b₀ b₁ hb).comp
      (tensorImageCoefficientMap (M := M) f f' a₀ a₁ ha) =
    tensorImageCoefficientMap (M := M) f f'' (b₀.comp a₀) (b₁.comp a₁)
      (tensorImageCoefficientSquare_comp f f' f'' a₀ a₁ b₀ b₁ ha hb) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [LinearMap.comp_apply, tensorImageCoefficientMap_value, LinearMap.lTensor_comp]

/-- Identity coefficients induce identity on the actual original image
quotient \(\operatorname{range}(f_N)/\operatorname{range}(\operatorname{imageMap}_i)\).
No quotient-model equivalence or faithful-reader hypothesis is required.

Source: actual quotient values, original image identity and native quotient surjectivity. -/
theorem tensorImageCoefficientCokernelMap_id (f : C₀ →ₗ[R] C₁) (i : M →ₗ[R] N) :
    tensorImageCoefficientCokernelMap f f LinearMap.id LinearMap.id (by simp) i =
      LinearMap.id := by
  apply LinearMap.ext
  intro y
  obtain ⟨z, rfl⟩ := (tensorImageSourceMap f i).range.mkQ_surjective y
  simp only [tensorImageCoefficientCokernelMap_mk, tensorImageCoefficientMap_id,
    LinearMap.id_apply]

/-- Actual original quotient maps preserve ordered composition:
\(\bar\phi_b\circ\bar\phi_a=\bar\phi_{ba}\). Each quotient remains
the specified native image quotient and the composite square is earned.

Source: actual quotient values, original image composition and native quotient surjectivity. -/
theorem tensorImageCoefficientCokernelMap_comp
    (f : C₀ →ₗ[R] C₁) (f' : D₀ →ₗ[R] D₁) (f'' : E₀ →ₗ[R] E₁)
    (a₀ : C₀ →ₗ[R] D₀) (a₁ : C₁ →ₗ[R] D₁)
    (b₀ : D₀ →ₗ[R] E₀) (b₁ : D₁ →ₗ[R] E₁)
    (ha : a₁.comp f = f'.comp a₀) (hb : b₁.comp f' = f''.comp b₀) (i : M →ₗ[R] N) :
    (tensorImageCoefficientCokernelMap f' f'' b₀ b₁ hb i).comp
      (tensorImageCoefficientCokernelMap f f' a₀ a₁ ha i) =
    tensorImageCoefficientCokernelMap f f'' (b₀.comp a₀) (b₁.comp a₁)
      (tensorImageCoefficientSquare_comp f f' f'' a₀ a₁ b₀ b₁ ha hb) i := by
  apply LinearMap.ext
  intro y
  obtain ⟨z, rfl⟩ := (tensorImageSourceMap f i).range.mkQ_surjective y
  simp only [LinearMap.comp_apply, tensorImageCoefficientCokernelMap_mk]
  have hs := tensorImageCoefficientMap_comp (M := N) f f' f'' a₀ a₁ b₀ b₁ ha hb
  exact congrArg (tensorImageSourceMap f'' i).range.mkQ (LinearMap.congr_fun hs z)

end MathlibExt.TensorImageCoefficientIdentityComposition
