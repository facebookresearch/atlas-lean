/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageSemilinearScalarReadouts

/-!
# Actual scalar coefficient laws for the semilinear annihilator bridge

Fix a commutative ring R, original source i:M→N and coefficient maps
f,g, with an exact pair and surjective last map when connecting is used.
A scalar s gives actual coefficient maps s•id on each coefficient
module. Their input squares are earned from original linearity.

For the identity ring map, the resulting actual semilinear image,
image-quotient and connecting-cokernel maps are s•id on their specified
original objects. No coefficient scalar is assumed invertible or
surjective. All source/coefficient worlds and the original connecting
height remain independent.

Common notation: \(I_R=\operatorname{Ann}_R(C_2)\), \(A_R=T_R/\operatorname{range}D_R\),
\(\Lambda_R:I_R\to\operatorname{Hom}_R(A_R,T_R)\), and \(B_R:I_R\otimes_R A_R\to T_R\).

Source: native scalar tensor laws, original quotient values and the
actual semilinear image/kernel/cokernel constructors.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorAnnihilatorScalarCoefficientLaws

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorImageSemilinearOriginalSquares
open MathlibExt.TensorImageSemilinearOriginalQuotients
open MathlibExt.TensorImageSemilinearScalarReadouts

universe uR uM uN u0 u1 u2 uH

variable {R : Type uR} [CommRing R]
variable {M : Type uM} {N : Type uN}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {C₀ : Type u0} {C₁ : Type u1} {C₂ : Type u2}
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup C₂] [Module R C₂]

/-- The actual scalar coefficient maps earn their original square
\((s\,\mathrm{id})f=f(s\,\mathrm{id})\), without a supplied diagram.

\((s\,\mathrm{id})f=f(s\,\mathrm{id})\).

Source: native linear-map scalar compatibility. -/
theorem annihilatorScalarCoefficient_square (f : C₀ →ₗ[R] C₁) (s : R) :
    (s • (LinearMap.id : C₁ →ₗ[R] C₁)).comp f =
      f.comp (s • (LinearMap.id : C₀ →ₗ[R] C₀)) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul]

/-- The actual semilinear image map for scalar coefficients and the
identity ring map is s•id on the original tensor image. The scalar
square is earned; no coefficient isomorphism is assumed.

\(\Psi_{\rm image,s}=s\,\mathrm{id}\) on the actual original image.

Source: native scalar tensor law and actual restricted-image values. -/
theorem annihilatorSemilinearImage_scalar (f : C₀ →ₗ[R] C₁) (s : R) :
    tensorImageSemilinearCoefficientMap (RingHom.id R) f f
      (LinearMap.id : M →ₗ[R] M) (s • LinearMap.id) (s • LinearMap.id)
        (annihilatorScalarCoefficient_square f s) = s • LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change TensorProduct.map (LinearMap.id : M →ₗ[R] M) (s • (LinearMap.id : C₁ →ₗ[R] C₁)) x.val =
    s • x.val
  rw [← LinearMap.lTensor_def, LinearMap.lTensor_smul, LinearMap.lTensor_id]

/-- The actual original image-quotient map for scalar coefficients is
s•id. The native quotient and original image-source map remain fixed.

\(\Psi_{T,s}=s\,\mathrm{id}_T\).

Source: actual semilinear quotient values and original scalar image law. -/
theorem annihilatorSemilinearImageQuotient_scalar
    (f : C₀ →ₗ[R] C₁) (i : M →ₗ[R] N) (s : R) :
    tensorImageSemilinearCokernelMap (RingHom.id R) f f i i
      LinearMap.id LinearMap.id (s • LinearMap.id) (s • LinearMap.id)
        (annihilatorScalarCoefficient_square f s) (by simp) = s • LinearMap.id := by
  apply LinearMap.ext
  intro y
  obtain ⟨z, rfl⟩ := (tensorImageSourceMap f i).range.mkQ_surjective y
  simpa only [tensorImageSemilinearCokernelMap_mkQ, annihilatorSemilinearImage_scalar,
    LinearMap.smul_apply, LinearMap.id_apply] using
      map_smul (tensorImageSourceMap f i).range.mkQ s z

/-- The actual original connecting-cokernel map for scalar coefficients
is s•id on T/range(D). All three scalar input squares are earned;
no scalar surjectivity, flatness or faithful-reader condition is used.

\(\Psi_{A,s}=s\,\mathrm{id}_A\).

Source: native further quotient values and the original scalar image-quotient law. -/
theorem annihilatorSemilinearConnectingQuotient_scalar
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N) (s : R) :
    tensorImageSemilinearConnectingCokernelMap.{uR, uR, uM, uN, uM, uN,
      u0, u1, u2, uH, u0, u1, u2, uH} (RingHom.id R) f g hfg hg f g hfg hg
        i i LinearMap.id LinearMap.id (s • LinearMap.id) (s • LinearMap.id) (s • LinearMap.id)
          (annihilatorScalarCoefficient_square f s)
          (annihilatorScalarCoefficient_square g s) (by simp) = s • LinearMap.id := by
  apply LinearMap.ext
  intro y
  obtain ⟨z, rfl⟩ := (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i).range.mkQ_surjective y
  simpa only [tensorImageSemilinearConnectingCokernelMap_mkQ,
    annihilatorSemilinearImageQuotient_scalar, LinearMap.smul_apply, LinearMap.id_apply] using
      map_smul (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i).range.mkQ s z

end MathlibExt.TensorAnnihilatorScalarCoefficientLaws
