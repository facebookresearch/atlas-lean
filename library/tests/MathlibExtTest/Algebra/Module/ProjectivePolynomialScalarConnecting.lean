import MathlibExt.Algebra.Module.CoefficientNativeProjectiveChosenKernelCokernel
import MathlibExtTest.Algebra.Module.PolynomialConnectingNativeIsomorphismZModEight
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Polynomial.Basis

/-!
# Original projective polynomial scalar connecting diagrams

Use the actual integer polynomial source observations \(\mathrm{id},\mathrm{id}\)
and target observations \(\mathrm{id},\mathbb Z[X]\to\mathbb Z[X]/8\mathbb Z[X]\).
For every integer scalar \(s\), the original coefficient map is multiplication by \(s\).
Its two observation squares construct the actual chosen native snake input.

The original source quotient is projective by its transported monomial basis. Its
actual projective section equals the identity section because the source quotient
projection is identity. Canonical projective classes therefore retain the original
literal scalar representatives, without a supplied section or connecting isomorphism.

Source: the original polynomial coefficient diagrams, native polynomial monomial basis,
module-category projectivity from a basis, and original projective section uniqueness.
-/

noncomputable section

namespace MathlibExtTest.ProjectivePolynomialScalarConnecting

open CategoryTheory
open PolynomialConnectingNativeZModEight

/-- The original polynomial source quotient is projective in its original module
category. Source: the actual identity-kernel quotient equivalence, the polynomial
monomial basis, and native `ModuleCat.projective_of_free`. -/
instance originalSourceQuotient_projective :
    Projective (ModuleCat.of ℤ (coefficients ⧸ sourceObservation.ker)) := by
  let e : coefficients ⧸ sourceObservation.ker ≃ₗ[ℤ] coefficients :=
    sourceObservation.ker.quotEquivOfEqBot (by simp [sourceObservation])
  exact ModuleCat.projective_of_free ((Polynomial.basisMonomials ℤ).map e.symm)

/-- The original scalar coefficient map is multiplication by the integer \(s\).
Source: the native scalar multiple of the original polynomial identity map. -/
def scalarCoefficient (s : ℤ) : coefficients →ₗ[ℤ] coefficients := s • LinearMap.id

/-- The target residue coefficient is the literal quotient after multiplication by \(s\).
Source: the original residue observation and coefficient map. -/
def scalarResidueCoefficient (s : ℤ) : coefficients →ₗ[ℤ] residueCoefficients :=
  targetSecondObservation.comp (scalarCoefficient s)

/-- The first original scalar coefficient square holds for every integer \(s\).
Source: the two actual identity observations. -/
theorem scalarFirstSquare (s : ℤ) :
    targetFirstObservation.comp (scalarCoefficient s) =
      (scalarCoefficient s).comp sourceObservation := by
  simp [targetFirstObservation, sourceObservation]

/-- The second original scalar coefficient square holds for every integer \(s\).
Source: the actual polynomial residue observation after multiplication by \(s\). -/
theorem scalarSecondSquare (s : ℤ) :
    targetSecondObservation.comp (scalarCoefficient s) =
      (scalarResidueCoefficient s).comp sourceObservation := by
  simp [scalarResidueCoefficient, sourceObservation]

/-- The original first quotient coefficient map is the actual map induced by scalar \(s\).
Source: the original first observation square and native quotient universality. -/
abbrev scalarFirstQuotientMap (s : ℤ) :=
  LinearMap.coefficientObservationQuotientMap sourceObservation targetFirstObservation
    (scalarCoefficient s) (scalarCoefficient s) (scalarFirstSquare s)

/-- The original second quotient coefficient map is induced by the same scalar \(s\)
and its actual residue coefficient. Source: the original second observation square. -/
abbrev scalarSecondQuotientMap (s : ℤ) :=
  LinearMap.coefficientObservationQuotientMap sourceObservation targetSecondObservation
    (scalarCoefficient s) (scalarResidueCoefficient s) (scalarSecondSquare s)

/-- The original comparison-kernel coefficient map uses the two actual scalar squares.
Source: the original kernel comparison construction, without an expected naturality premise. -/
abbrev scalarComparisonKernelMap (s : ℤ) :=
  LinearMap.coefficientComparisonKernelMap
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    (scalarCoefficient s) (scalarCoefficient s) (scalarResidueCoefficient s)
    (scalarFirstSquare s) (scalarSecondSquare s)

/-- The actual native scalar snake input uses the original polynomial diagrams and
both earned scalar observation squares. Source: the native original comparison snake input. -/
def scalarSnakeInput (s : ℤ) : ShortComplex.SnakeInput (ModuleCat.{0} ℤ) :=
  LinearMap.coefficientComparisonSnakeInput.{0, 0, 0, 0, 0, 0, 0, 0}
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    (scalarCoefficient s) (scalarCoefficient s) (scalarResidueCoefficient s)
    (scalarFirstSquare s) (scalarSecondSquare s)

/-- The canonical projective scalar class is the actual original connecting class.
Source: projectivity of the original source quotient, not a supplied section or outcome. -/
def scalarProjectiveClass (s : ℤ) : (scalarSecondQuotientMap s).ker →ₗ[ℤ]
    (LinearMap.coefficientComparisonProjection targetFirstObservation targetSecondObservation
      targetSecondObservation targetReadoutSquare).ker ⧸ (scalarComparisonKernelMap s).range :=
  LinearMap.coefficientComparisonProjectiveConnectingClass
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    (scalarCoefficient s) (scalarCoefficient s) (scalarResidueCoefficient s)
    (scalarFirstSquare s) (scalarSecondSquare s)

/-- The actual projective section of the original source quotient is identity.
Source: its earned projection equation and the literal identity source projection. -/
theorem originalProjectiveSection_identity :
    LinearMap.coefficientComparisonProjectiveSection sourceObservation sourceObservation
      sourceObservation sourceReadoutSquare = sourceSection := by
  have h := LinearMap.coefficientComparisonProjectiveSection_comp
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
  rw [sourceProjection_eq_identity] at h
  simpa only [LinearMap.id_comp, sourceSection] using h

/-- Every canonical projective scalar class agrees with the original identity-section
class. Source: original section-independence and the actual identity source section. -/
theorem scalarProjectiveClass_identitySection (s : ℤ) :
    scalarProjectiveClass s = LinearMap.coefficientComparisonConnectingClass
      sourceObservation sourceObservation sourceObservation sourceReadoutSquare
      targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
      (scalarCoefficient s) (scalarCoefficient s) (scalarResidueCoefficient s)
      (scalarFirstSquare s) (scalarSecondSquare s) sourceSection sourceSection_comp :=
  LinearMap.coefficientComparisonProjectiveConnectingClass_eq_section
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    (scalarCoefficient s) (scalarCoefficient s) (scalarResidueCoefficient s)
    (scalarFirstSquare s) (scalarSecondSquare s) sourceSection sourceSection_comp

/-- The chosen native scalar connecting map reads as the canonical projective
class, on actual native elements and without a manual chart or section argument.
Source: the earned projective native class reader and its original scalar model. -/
def scalarNativeClassReader (s : ℤ) : (scalarSnakeInput s).L₀.X₃ →ₗ[ℤ]
    (LinearMap.coefficientComparisonProjection targetFirstObservation targetSecondObservation
      targetSecondObservation targetReadoutSquare).ker ⧸ (scalarComparisonKernelMap s).range :=
  LinearMap.coefficientNativeProjectiveConnectingReader
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    (scalarCoefficient s) (scalarCoefficient s) (scalarResidueCoefficient s)
    (scalarFirstSquare s) (scalarSecondSquare s)

end MathlibExtTest.ProjectivePolynomialScalarConnecting
