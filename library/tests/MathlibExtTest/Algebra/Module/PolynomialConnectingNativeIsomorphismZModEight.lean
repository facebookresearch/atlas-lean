import MathlibExt.Algebra.Module.CoefficientConnectingNativeIsomorphismCriterion
import MathlibExtTest.Algebra.Module.PolynomialConnectingNativeZModEight

/-!
# An earned native polynomial connecting isomorphism with a nonflat tensor reader

The original diagram uses integer polynomial coefficients: identity source observations,
identity and quotient-by-eight target observations, and multiplication-by-two coefficients.
The source identity section and original coefficient squares determine all maps.

Multiplication by two on \(\mathbb Z[X]\) is injective. Every actual target lost-kernel
class comes from a multiple of eight, so multiplication by two has an original preimage
on precisely those classes. The original kernel conditions therefore earn an isomorphism
of the chosen native connecting map. The same published tensor-with-ZMod-eight reader
still destroys the original polynomial eight-map short exact sequence.

Source: original quotient representatives, integer polynomial coefficient cancellation,
the earned original kernel criterion, and the actual published nonflat polynomial control.
-/

noncomputable section

namespace MathlibExtTest.PolynomialConnectingNativeIsomorphismZModEight

open CategoryTheory
open PolynomialConnectingNativeZModEight

/-- Multiplication by two is injective on the actual original integer polynomial module.
Source: every integer coefficient equation \(2x_i=2y_i\) cancels the nonzero integer two. -/
theorem polynomial_coefficientTwo_injective : Function.Injective coefficientTwo := by
  intro x y h
  apply Polynomial.ext
  intro i
  have he : (2 : ℤ) • x = (2 : ℤ) • y := h
  have hc := congrArg (Polynomial.lcoeff ℤ i) he
  simp only [map_zsmul, Polynomial.lcoeff_apply, zsmul_eq_mul] at hc
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hc

/-- Every original first-kernel class projects to zero: its coefficient-two image
vanishes, and the actual coefficient map is injective. Source: original quotient
representatives, the identity source projection, and polynomial coefficient cancellation. -/
theorem originalPolynomialFirstKernel_projects_zero :
    ∀ a : (LinearMap.coefficientObservationQuotientMap sourceObservation targetFirstObservation
      coefficientTwo coefficientTwo coefficientFirstSquare).ker,
      (LinearMap.coefficientComparisonProjection sourceObservation sourceObservation
        sourceObservation sourceReadoutSquare) a.val = 0 := by
  intro a
  rw [sourceProjection_eq_identity]
  change a.val = 0
  obtain ⟨p, hp⟩ := Submodule.mkQ_surjective sourceObservation.ker a.val
  have ha := a.property
  rw [← hp] at ha
  change targetFirstObservation.ker.mkQ ((2 : ℤ) • p) = 0 at ha
  have hz := Submodule.Quotient.mk_eq_zero.mp ha
  change (2 : ℤ) • p = 0 at hz
  have hp₀ : p = 0 := polynomial_coefficientTwo_injective
    (hz.trans (map_zero coefficientTwo).symm)
  rw [← hp, hp₀, map_zero]

/-- Every actual target projection-kernel element has an original coefficient-two
preimage. Its polynomial representative is \(8b\), and the original preimage is \(4b\).
Source: the quotient-by-eight kernel equation and native quotient representatives;
global surjectivity of multiplication by two is unnecessary. -/
theorem originalPolynomialTargetKernel_has_first_coefficient_lift :
    ∀ y : (LinearMap.coefficientComparisonProjection targetFirstObservation targetSecondObservation
        targetSecondObservation targetReadoutSquare).ker,
      ∃ a : coefficients ⧸ sourceObservation.ker,
        LinearMap.coefficientObservationQuotientMap sourceObservation targetFirstObservation
          coefficientTwo coefficientTwo coefficientFirstSquare a = y.val := by
  intro y
  obtain ⟨p, hp⟩ := Submodule.mkQ_surjective targetFirstObservation.ker y.val
  have hy := y.property
  rw [← hp] at hy
  change targetSecondObservation.ker.mkQ p = 0 at hy
  have hk := Submodule.Quotient.mk_eq_zero.mp hy
  change PolynomialCoefficientNonflatZModEight.multiplyEight.hom.range.mkQ p = 0 at hk
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_eq_zero.mp hk
  refine ⟨sourceObservation.ker.mkQ ((4 : ℤ) • b), ?_⟩
  rw [← hp]
  change targetFirstObservation.ker.mkQ ((2 : ℤ) • ((4 : ℤ) • b)) =
    targetFirstObservation.ker.mkQ p
  rw [smul_smul]
  change (8 : ℤ) • b = p at hb
  exact congrArg targetFirstObservation.ker.mkQ hb

/-- The actual chosen native polynomial connecting map is an isomorphism, earned
from the two original kernel conditions. Source: native balancedness and the original
kernel criterion; no native connecting isomorphism is supplied as a hypothesis. -/
theorem originalPolynomialSnakeInput_delta_isIso : IsIso originalPolynomialSnakeInput.δ := by
  exact (LinearMap.coefficientConnectingNativeδ_isIso_iff_original_kernel_conditions
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    coefficientTwo coefficientTwo residueCoefficientTwo
    coefficientFirstSquare coefficientSecondSquare sourceSection sourceSection_comp).2
      ⟨originalPolynomialFirstKernel_projects_zero,
        originalPolynomialTargetKernel_has_first_coefficient_lift⟩

/-- The original native connecting map is an earned isomorphism and has a genuine
nonzero primitive image, while the same tensor-with-ZMod-eight reader destroys the
original polynomial short exact sequence. Source: the original kernel criterion,
primitive native value, and the actual published polynomial nonflat control. -/
theorem polynomial_native_connecting_iso_and_nonflat_reader_control :
    IsIso originalPolynomialSnakeInput.δ ∧
      originalPolynomialConnectingClass polynomialFourKernelClass ≠ 0 ∧
      ¬ (PolynomialCoefficientNonflatZModEight.originalShortComplex.map
        RelativeTensorAcyclicZModEight.tensorEight).ShortExact :=
  ⟨originalPolynomialSnakeInput_delta_isIso, originalPolynomialConnectingClass_four_ne_zero,
    PolynomialCoefficientNonflatZModEight.tensor_originalShortComplex_not_shortExact⟩

end MathlibExtTest.PolynomialConnectingNativeIsomorphismZModEight
