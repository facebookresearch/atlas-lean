import MathlibExt.Algebra.Module.CoefficientComparisonShortExact
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# The actual coefficient quotient sequence under restriction of scalars

Let \(\varphi:R\to S\) be any homomorphism of independently sized rings. The original
coefficient observations are `S`-linear and have independently sized carrier modules.
Native restriction of scalars retains their underlying functions. It therefore retains
the actual original quotient sequence's exactness, injectivity and surjectivity.

The mapped original lost-class object and second quotient satisfy the native categorical
kernel and cokernel universal properties. This positive transport uses no flatness or
injectivity/surjectivity condition on the ring map; it differs from extension by a nonflat
tensor coefficient module in the polynomial client.

Source: native `ModuleCat.restrictScalars.map_apply` and concrete `ModuleCat` short exactness.
-/

noncomputable section

namespace LinearMap

open CategoryTheory CategoryTheory.Limits

universe uR uS uA uB uC

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S] (φ : R →+* S)
  {A : Type uA} [AddCommGroup A] [Module S A]
  {B : Type uB} [AddCommGroup B] [Module S B]
  {C : Type uC} [AddCommGroup C] [Module S C]
  (f₀ : A →ₗ[S] B) (f₁ : A →ₗ[S] C) (r : B →ₗ[S] C) (h : r.comp f₀ = f₁)

/-- Restricting scalars retains the actual original coefficient quotient sequence's
short exactness because its original element maps are unchanged. -/
theorem coefficientComparisonRestrictScalars_shortExact :
    ((coefficientComparisonShortComplex f₀ f₁ r h).map
      (ModuleCat.restrictScalars.{uA} φ)).ShortExact := by
  let Q := coefficientComparisonShortComplex f₀ f₁ r h
  have hQ := coefficientComparisonShortComplex_shortExact f₀ f₁ r h
  apply ModuleCat.shortComplex_shortExact
  · change Function.Exact Q.f Q.g
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact Q).1 hQ.exact
  · change Function.Injective Q.f
    exact hQ.moduleCat_injective_f
  · change Function.Surjective Q.g
    exact hQ.moduleCat_surjective_g

/-- The restricted original lost-class inclusion is the actual native kernel of the
restricted projection, earned from the restricted short exact sequence. -/
def coefficientComparisonRestrictScalars_kernelLimit :
    IsLimit (KernelFork.ofι
      ((coefficientComparisonShortComplex f₀ f₁ r h).map (ModuleCat.restrictScalars.{uA} φ)).f
      ((coefficientComparisonShortComplex f₀ f₁ r h).map
        (ModuleCat.restrictScalars.{uA} φ)).zero) :=
  (coefficientComparisonRestrictScalars_shortExact φ f₀ f₁ r h).fIsKernel

/-- The restricted original second quotient is the actual native cokernel of the
restricted lost-class inclusion, without an assumed quotient comparison. -/
def coefficientComparisonRestrictScalars_cokernelColimit :
    IsColimit (CokernelCofork.ofπ
      ((coefficientComparisonShortComplex f₀ f₁ r h).map (ModuleCat.restrictScalars.{uA} φ)).g
      ((coefficientComparisonShortComplex f₀ f₁ r h).map
        (ModuleCat.restrictScalars.{uA} φ)).zero) :=
  (coefficientComparisonRestrictScalars_shortExact φ f₀ f₁ r h).gIsCokernel

end LinearMap
