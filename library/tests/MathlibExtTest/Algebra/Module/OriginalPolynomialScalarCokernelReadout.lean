/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorCoefficientImageScalarObstructions
public import MathlibExtTest.Algebra.Module.OriginalPolynomialImageBoundaryValues

/-!
# A nonzero scalar readout of the original polynomial boundary cokernel

The original eight-to-four polynomial source and coefficient pair
ℤ --2→ ℤ → ℤ/2 give the actual connecting map D. Its first target quotient T
contains q(q₈(2p)⊗1). The native scalar readout on the further quotient
T/range(D) sends this class to q(q₈(4p)⊗1).

At p=1 the readout and the further cokernel class are both nonzero. These
are original representatives in a genuine nonflat model, with no faithful
tensor reader, source section, or desired comparison supplied.

Common notation: \(D\) is the original boundary, \(T\) its target, and
\(A=T/\operatorname{range}D\), \(q_D:T\to A\), \(\ell(q_Dy)=ry\).
Here \(r=2\), and \(q\) denotes the specified first image projection to \(T\).
For the original polynomial values, \(\xi_p=q(z_{2,p})\) and \(\zeta_p=q(z_{4,p})\).
\(q_8\) is the original eight-observation projection, and \(k_p\) its four-polynomial kernel generator.
\(g_{\ker}\) is the actual last coefficient tensor map on the original source kernel.

Source: the original polynomial doubling/boundary controls and the native
scalar readout earned from actual coefficient annihilation.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.OriginalPolynomialScalarCokernelReadout

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorCoefficientImageScalarObstructions
open MathlibExtTest.OriginalPolynomialImageRowBoundary
open MathlibExtTest.OriginalPolynomialImageBoundaryValues
open MathlibExtTest.OriginalNonsplitSourceRowTensorDetection
open MathlibExtTest.UnrestrictedPolynomialEightFourTwo

/-- Every actual coefficient c∈ℤ/2 is killed by the integer scalar2. This is
the earned coefficient witness used by the original boundary scalar readout.

\(2c=0\) for each actual \(c\in\mathbb Z/2\mathbb Z\).

Source: native integer scalar multiplication and arithmetic in ℤ/2. -/
theorem originalResidueTwo_scalar_two_zero (c : ZMod 2) : (2 : ℤ) • c = 0 := by
  rw [zsmul_eq_mul]
  norm_num

/-- For any original polynomial p, the actual scalar readout sends the further
class of q(q₈(2p)⊗1) to q(q₈(4p)⊗1). Both quotients and the positive original
native boundary representative remain unchanged.

\(\ell(q_D\xi_p)=\zeta_p\).

Source: native scalar-readout value and the original quotient doubling equation. -/
theorem originalPolynomial_scalar_readout_two_value (p : coefficients) :
    tensorImageConnectingScalarReadout.{0, 0, 0, 0, 0, 0, 0}
      integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
        sourceProjection.ker.subtype (2 : ℤ) originalResidueTwo_scalar_two_zero
          ((tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
            integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
              sourceProjection.ker.subtype).range.mkQ
                ((tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
                  (originalPolynomialTwoImage p))) =
      (tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
        (originalPolynomialFourImage p) := by
  rw [tensorImageConnectingScalarReadout_mkQ, originalPolynomialTwoImage_quotient_double]

/-- At the original primitive p=1, the actual further quotient class has a
nonzero scalar readout. The value is the nonzero four-polynomial native
boundary class, rather than a hypothetical faithful-reader image.

\(\ell(q_D\xi_1)=\zeta_1\ne0\).

Source: the original scalar-readout formula and primitive boundary nonvanishing. -/
theorem originalPolynomial_scalar_readout_one_nonzero :
    tensorImageConnectingScalarReadout.{0, 0, 0, 0, 0, 0, 0}
      integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
        sourceProjection.ker.subtype (2 : ℤ) originalResidueTwo_scalar_two_zero
          ((tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
            integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
              sourceProjection.ker.subtype).range.mkQ
                ((tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
                  (originalPolynomialTwoImage (1 : coefficients)))) ≠ 0 := by
  rw [originalPolynomial_scalar_readout_two_value]
  exact originalPolynomialFourImage_one_quotient_nonzero

/-- The original primitive two-polynomial target has a nonzero class in the
actual cokernel quotient T/range(D). Its nonzero double gives a concrete
obstruction to native connecting surjectivity in the original nonflat model.

\(q_D\xi_1\ne0\) in the actual first connecting cokernel.

Source: the earned scalar obstruction criterion and the primitive target double. -/
theorem originalPolynomial_further_connecting_cokernel_class_nonzero :
    (tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
      integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
        sourceProjection.ker.subtype).range.mkQ
          ((tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
            (originalPolynomialTwoImage (1 : coefficients))) ≠ 0 :=
  tensorImageOriginalConnecting_scalar_nonzero_cokernel_class
    integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
      sourceProjection.ker.subtype (2 : ℤ) originalResidueTwo_scalar_two_zero
        ((tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
          (originalPolynomialTwoImage (1 : coefficients)))
        originalPolynomialTwoImage_one_twice_nonzero

end MathlibExtTest.OriginalPolynomialScalarCokernelReadout
