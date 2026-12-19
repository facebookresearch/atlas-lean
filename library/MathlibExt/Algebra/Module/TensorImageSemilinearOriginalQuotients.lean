/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageSemilinearOriginalSquares
public import MathlibExt.Algebra.Module.TensorCoefficientImageSourceMaps
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Actual semilinear maps of original tensor-image quotients

Fix σ:R→S between arbitrary commutative rings. Original i:M→N and
i':M'→N' are linear over their respective rings. Raw σ-semilinear
source maps β_M,β_N satisfy β_N i=i'β_M; coefficient maps a₀,a₁ satisfy
a₁f=f'a₀. Every source/target module world remains independent.

The earned original tensor image maps commute with the original image
source maps. Thus the native semilinear quotient constructor gives the
actual map between their specified image quotients. The containment is
proved from the two input squares, rather than a desired quotient map,
flatness, faithful-reader or ring-map-surjectivity hypothesis.

Source: actual semilinear tensor squares, original image-source values
and native Submodule.mapQ across σ.
-/

public section

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExt.TensorImageSemilinearOriginalQuotients

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorImageSemilinearOriginalSquares

universe uR uS uM uN vM vN u0 u1 v0 v1

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]
variable (σ : R →+* S)
variable {M : Type uM} {N : Type uN} {M' : Type vM} {N' : Type vN}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
variable {C₀ : Type u0} {C₁ : Type u1} {D₀ : Type v0} {D₁ : Type v1}
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup D₀] [Module S D₀] [AddCommGroup D₁] [Module S D₁]

/-- The two original input squares earn the semilinear image-source
square \(\Psi_N\operatorname{imageMap}_i=
\operatorname{imageMap}_{i'}\Psi_M\). Both rings and all original
source/image representatives remain specified.

Source: actual semilinear source tensor square and original image-map values. -/
theorem tensorImageSemilinearSourceMap_square
    (f : C₀ →ₗ[R] C₁) (f' : D₀ →ₗ[S] D₁)
    (i : M →ₗ[R] N) (i' : M' →ₗ[S] N')
    (βM : M →ₛₗ[σ] M') (βN : N →ₛₗ[σ] N')
    (a₀ : C₀ →ₛₗ[σ] D₀) (a₁ : C₁ →ₛₗ[σ] D₁)
    (hf : a₁.comp f = f'.comp a₀) (hi : βN.comp i = i'.comp βM) :
    (tensorImageSemilinearCoefficientMap σ f f' βN a₀ a₁ hf).comp
      (tensorImageSourceMap f i) =
    (tensorImageSourceMap f' i').comp
      (tensorImageSemilinearCoefficientMap σ f f' βM a₀ a₁ hf) := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  simp only [LinearMap.comp_apply, tensorImageSemilinearCoefficientMap_value,
    tensorImageSourceMap_value]
  exact LinearMap.congr_fun (tensorSemilinearSourceSquare σ i i' βM βN a₁ hi) z.val

/-- The same two original squares earn containment of the original
source-map range in the target source-map range under Ψ_N. This is
precisely the native semilinear quotient-map condition.

Source: the proved original image-source square and actual range representatives. -/
theorem tensorImageSemilinearSourceMap_range
    (f : C₀ →ₗ[R] C₁) (f' : D₀ →ₗ[S] D₁)
    (i : M →ₗ[R] N) (i' : M' →ₗ[S] N')
    (βM : M →ₛₗ[σ] M') (βN : N →ₛₗ[σ] N')
    (a₀ : C₀ →ₛₗ[σ] D₀) (a₁ : C₁ →ₛₗ[σ] D₁)
    (hf : a₁.comp f = f'.comp a₀) (hi : βN.comp i = i'.comp βM) :
    (tensorImageSourceMap f i).range ≤
      (tensorImageSourceMap f' i').range.comap
        (tensorImageSemilinearCoefficientMap σ f f' βN a₀ a₁ hf) := by
  rintro z ⟨x, rfl⟩
  refine ⟨tensorImageSemilinearCoefficientMap σ f f' βM a₀ a₁ hf x, ?_⟩
  exact (LinearMap.congr_fun
    (tensorImageSemilinearSourceMap_square σ f f' i i' βM βN a₀ a₁ hf hi) x).symm

/-- Native quotient mapping across σ gives the actual original target
map \(T_R\to_\sigma T_S\), where each target is the specified original
image quotient. Only the original input squares earn its containment.

Source: actual image-source range containment and native Submodule.mapQ. -/
def tensorImageSemilinearCokernelMap
    (f : C₀ →ₗ[R] C₁) (f' : D₀ →ₗ[S] D₁)
    (i : M →ₗ[R] N) (i' : M' →ₗ[S] N')
    (βM : M →ₛₗ[σ] M') (βN : N →ₛₗ[σ] N')
    (a₀ : C₀ →ₛₗ[σ] D₀) (a₁ : C₁ →ₛₗ[σ] D₁)
    (hf : a₁.comp f = f'.comp a₀) (hi : βN.comp i = i'.comp βM) :
    (f.lTensor N).range ⧸ (tensorImageSourceMap f i).range →ₛₗ[σ]
      (f'.lTensor N').range ⧸ (tensorImageSourceMap f' i').range :=
  (tensorImageSourceMap f i).range.mapQ (tensorImageSourceMap f' i').range
    (tensorImageSemilinearCoefficientMap σ f f' βN a₀ a₁ hf)
    (tensorImageSemilinearSourceMap_range σ f f' i i' βM βN a₀ a₁ hf hi)

/-- The actual semilinear quotient map retains the value
\(\Psi_T(q_Rz)=q_S\Psi_N(z)\). Both original image quotients and
the raw ring map σ remain unchanged.

Source: native semilinear quotient-map value at the specified original representative. -/
theorem tensorImageSemilinearCokernelMap_mkQ
    (f : C₀ →ₗ[R] C₁) (f' : D₀ →ₗ[S] D₁)
    (i : M →ₗ[R] N) (i' : M' →ₗ[S] N')
    (βM : M →ₛₗ[σ] M') (βN : N →ₛₗ[σ] N')
    (a₀ : C₀ →ₛₗ[σ] D₀) (a₁ : C₁ →ₛₗ[σ] D₁)
    (hf : a₁.comp f = f'.comp a₀) (hi : βN.comp i = i'.comp βM)
    (z : (f.lTensor N).range) :
    tensorImageSemilinearCokernelMap σ f f' i i' βM βN a₀ a₁ hf hi
      ((tensorImageSourceMap f i).range.mkQ z) =
    (tensorImageSourceMap f' i').range.mkQ
      (tensorImageSemilinearCoefficientMap σ f f' βN a₀ a₁ hf z) := rfl

end MathlibExt.TensorImageSemilinearOriginalQuotients
