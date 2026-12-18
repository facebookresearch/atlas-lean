import MathlibExt.Algebra.Module.CoefficientComparisonQuotients
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The original coefficient quotient short exact sequence

Use the original linear square and the notation from `CoefficientComparisonQuotients`.
All three sequence objects have the carrier universe of `A`; the two observation targets
still have independent universes. The native kernel of the earned surjective projection
gives the actual short exact sequence
\[
 0\longrightarrow\ker\pi\longrightarrow A/\ker f_0
   \xrightarrow{\pi} A/\ker f_1\longrightarrow0.
\]
The left map is the literal kernel-subtype inclusion. The exactness, monomorphism and
epimorphism are earned from original elements and quotient representatives.

Source: native `ModuleCat` short-complex exactness and short-exact universal properties
in `Mathlib/Algebra/Homology/ShortComplex/ModuleCat.lean` and `ShortExact.lean`.
-/

noncomputable section

namespace LinearMap

open CategoryTheory

universe uR uA uB uC

variable {R : Type uR} [Ring R]
  {A : Type uA} [AddCommGroup A] [Module R A]
  {B : Type uB} [AddCommGroup B] [Module R B]
  {C : Type uC} [AddCommGroup C] [Module R C]
  (f₀ : A →ₗ[R] B) (f₁ : A →ₗ[R] C) (r : B →ₗ[R] C) (h : r.comp f₀ = f₁)

/-- The actual native short complex of the original projection and its concrete kernel:
\(\ker\pi\hookrightarrow A/\ker f_0\to A/\ker f_1\). Source: native `ShortComplex.mk`. -/
def coefficientComparisonShortComplex : ShortComplex (ModuleCat.{uA} R) :=
  ShortComplex.mk
    (ModuleCat.ofHom (coefficientComparisonProjection f₀ f₁ r h).ker.subtype)
    (ModuleCat.ofHom (coefficientComparisonProjection f₀ f₁ r h)) (by
      ext a
      exact a.property)

/-- Exactness at the original middle quotient is the literal kernel element condition.
Source: native `ShortComplex.moduleCat_exact_iff`. -/
theorem coefficientComparisonShortComplex_exact :
    (coefficientComparisonShortComplex f₀ f₁ r h).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro a ha
  exact ⟨⟨a, ha⟩, rfl⟩

/-- The original kernel-subtype map is injective and the quotient projection is
surjective, so the native short complex is short exact. -/
theorem coefficientComparisonShortComplex_shortExact :
    (coefficientComparisonShortComplex f₀ f₁ r h).ShortExact := by
  let S := coefficientComparisonShortComplex f₀ f₁ r h
  haveI : Mono S.f := (ModuleCat.mono_iff_injective S.f).2 (fun a b hab => Subtype.ext hab)
  haveI : Epi S.g := (ModuleCat.epi_iff_surjective S.g).2
    (coefficientComparisonProjection_surjective f₀ f₁ r h)
  exact ShortComplex.ShortExact.mk'
    (coefficientComparisonShortComplex_exact f₀ f₁ r h) (inferInstance) (inferInstance)

/-- The original left term is the categorical kernel of the projection, earned from the
actual short exact sequence. Source: native `ShortExact.fIsKernel`. -/
def coefficientComparisonKernelIsLimit :
    Limits.IsLimit (Limits.KernelFork.ofι
      (coefficientComparisonShortComplex f₀ f₁ r h).f
      (coefficientComparisonShortComplex f₀ f₁ r h).zero) :=
  (coefficientComparisonShortComplex_shortExact f₀ f₁ r h).fIsKernel

/-- The original second quotient is the categorical cokernel of the lost-class inclusion.
Source: native `ShortExact.gIsCokernel`, with no additional cokernel premise. -/
def coefficientComparisonCokernelIsColimit :
    Limits.IsColimit (Limits.CokernelCofork.ofπ
      (coefficientComparisonShortComplex f₀ f₁ r h).g
      (coefficientComparisonShortComplex f₀ f₁ r h).zero) :=
  (coefficientComparisonShortComplex_shortExact f₀ f₁ r h).gIsCokernel

end LinearMap
