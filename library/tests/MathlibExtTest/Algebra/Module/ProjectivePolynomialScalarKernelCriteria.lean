import MathlibExtTest.Algebra.Module.ProjectivePolynomialScalarConnecting

/-!
# Sharp original target-kernel lifting for polynomial scalar coefficients

For an integer scalar \(s\), retain the original polynomial identity source
observations and identity/quotient-by-eight target observations. Original target
lost-kernel classes have representatives \(8b\). They lift through the original
first scalar coefficient precisely when \(s\mid8\).

Nonzero scalar coefficients are injective on the integer polynomial module, so
all original first-kernel classes then project to zero. These are original
coefficient facts, with no supplied native connecting isomorphism or flatness.

Source: integer coefficient cancellation, actual quotient representatives and the
original polynomial scalar coefficient squares.
-/

noncomputable section

namespace MathlibExtTest.ProjectivePolynomialScalarConnecting

open CategoryTheory
open PolynomialConnectingNativeZModEight

/-- A nonzero integer scalar is injective on the original integer polynomial module.
Source: cancellation of that scalar in every original integer coefficient. -/
theorem scalarCoefficient_injective (s : ℤ) (hs : s ≠ 0) :
    Function.Injective (scalarCoefficient s) := by
  intro x y h
  apply Polynomial.ext
  intro i
  have he : s • x = s • y := h
  have hc := congrArg (Polynomial.lcoeff ℤ i) he
  simp only [map_zsmul, Polynomial.lcoeff_apply, zsmul_eq_mul] at hc
  exact mul_left_cancel₀ hs hc

/-- A nonzero original scalar has zero projected first-kernel classes.
Source: actual identity-kernel quotient representatives and scalar injectivity. -/
theorem scalarFirstKernel_projects_zero (s : ℤ) (hs : s ≠ 0) :
    ∀ a : (scalarFirstQuotientMap s).ker,
      LinearMap.coefficientComparisonProjection sourceObservation sourceObservation
        sourceObservation sourceReadoutSquare a.val = 0 := by
  intro a
  rw [sourceProjection_eq_identity]
  change a.val = 0
  obtain ⟨p, hp⟩ := Submodule.mkQ_surjective sourceObservation.ker a.val
  have ha := a.property
  rw [← hp] at ha
  change targetFirstObservation.ker.mkQ (s • p) = 0 at ha
  have hz := Submodule.Quotient.mk_eq_zero.mp ha
  change s • p = 0 at hz
  have hp₀ : p = 0 := scalarCoefficient_injective s hs
    (hz.trans (map_zero (scalarCoefficient s)).symm)
  rw [← hp, hp₀, map_zero]

/-- If \(s\mid8\), every actual target lost-kernel element has an original scalar
coefficient preimage: \(8b=s(cb)\) when \(8=sc\).
Source: original quotient kernel representatives and the literal divisibility witness. -/
theorem scalarTargetKernel_lifts_of_dvd (s : ℤ) (hs : s ∣ 8) :
    ∀ y : (LinearMap.coefficientComparisonProjection targetFirstObservation targetSecondObservation
        targetSecondObservation targetReadoutSquare).ker,
      ∃ a : coefficients ⧸ sourceObservation.ker, scalarFirstQuotientMap s a = y.val := by
  rcases hs with ⟨c, hc⟩
  intro y
  obtain ⟨p, hp⟩ := Submodule.mkQ_surjective targetFirstObservation.ker y.val
  have hy := y.property
  rw [← hp] at hy
  change targetSecondObservation.ker.mkQ p = 0 at hy
  have hk := Submodule.Quotient.mk_eq_zero.mp hy
  change PolynomialCoefficientNonflatZModEight.multiplyEight.hom.range.mkQ p = 0 at hk
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_eq_zero.mp hk
  change (8 : ℤ) • b = p at hb
  refine ⟨sourceObservation.ker.mkQ (c • b), ?_⟩
  rw [← hp]
  change targetFirstObservation.ker.mkQ (s • (c • b)) = targetFirstObservation.ker.mkQ p
  rw [smul_smul, ← hc]
  exact congrArg targetFirstObservation.ker.mkQ hb

/-- An original scalar preimage of the single eight-polynomial target class
forces \(s\mid8\). Source: its original identity-quotient representative and
integer coefficient-zero cancellation, with no global coefficient surjectivity. -/
theorem scalar_dvd_eight_of_eightClass_preimage (s : ℤ)
    (h : ∃ a : coefficients ⧸ sourceObservation.ker,
      scalarFirstQuotientMap s a = polynomialEightTargetKernelClass.val) : s ∣ 8 := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨p, hp⟩ := Submodule.mkQ_surjective sourceObservation.ker a
  rw [← hp] at ha
  change targetFirstObservation.ker.mkQ (s • p) =
    targetFirstObservation.ker.mkQ ((8 : ℤ) • (1 : coefficients)) at ha
  have he := (Submodule.Quotient.eq targetFirstObservation.ker).1 ha
  change s • p - (8 : ℤ) • (1 : coefficients) = 0 at he
  have he' := sub_eq_zero.mp he
  have hc := congrArg (Polynomial.lcoeff ℤ 0) he'
  norm_num [map_zsmul, Polynomial.lcoeff_apply, zsmul_eq_mul] at hc
  exact ⟨Polynomial.coeff p 0, hc.symm⟩

/-- Conversely, lifting all actual target lost-kernel elements forces \(s\mid8\).
The original eight-polynomial class suffices, by its coefficient at zero.
Source: the actual target lost-kernel class and identity-quotient representative equality. -/
theorem scalar_dvd_eight_of_targetKernel_lifts (s : ℤ)
    (h : ∀ y : (LinearMap.coefficientComparisonProjection targetFirstObservation
        targetSecondObservation targetSecondObservation targetReadoutSquare).ker,
      ∃ a : coefficients ⧸ sourceObservation.ker, scalarFirstQuotientMap s a = y.val) :
    s ∣ 8 := by
  exact scalar_dvd_eight_of_eightClass_preimage s (h polynomialEightTargetKernelClass)

/-- Original target-kernel lifting is exactly integer divisibility by the scalar:
\(\ker\pi_1\subseteq\operatorname{im}q_{0,s}\iff s\mid8\).
Source: the original scalar preimage construction and the original eight-class coefficient test. -/
theorem scalarTargetKernel_lifts_iff_dvd (s : ℤ) :
    (∀ y : (LinearMap.coefficientComparisonProjection targetFirstObservation targetSecondObservation
        targetSecondObservation targetReadoutSquare).ker,
      ∃ a : coefficients ⧸ sourceObservation.ker, scalarFirstQuotientMap s a = y.val) ↔ s ∣ 8 :=
  ⟨scalar_dvd_eight_of_targetKernel_lifts s, scalarTargetKernel_lifts_of_dvd s⟩

end MathlibExtTest.ProjectivePolynomialScalarConnecting
