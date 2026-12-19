/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageScalarCoefficientAnnihilators
public import MathlibExt.Algebra.Module.TensorCoefficientImageScalarReadoutObstructions
public import MathlibExtTest.Algebra.Module.OriginalPolynomialScalarCokernelReadout

/-!
# A further nonzero cokernel of the original polynomial scalar readout

Keep the original polynomial eight-to-four source and coefficient pair
ℤ --2→ ℤ → ℤ/2. Its target T is the specified image quotient, D is the
original connecting map, and ℓ:T/range(D)→T sends [y] to 2y.

The original source target is annihilated by8, which earns annihilation of
T by4 through the actual scalar coefficient tensor image. Hence every
ℓ-value is killed by2. The original primitive two-polynomial class has
nonzero double, so it has no ℓ-preimage and is nonzero in T/range(ℓ).
The two successive cokernel obstructions use the same original nonflat
model; no faithful tensor action, source section or expected comparison
is assumed.

Common notation: \(D\) is the original boundary, \(T\) its target, and
\(A=T/\operatorname{range}D\), \(q_D:T\to A\), \(\ell(q_Dy)=ry\).
Here \(r=2\), and \(q\) denotes the specified first image projection to \(T\).
For the original polynomial values, \(\xi_p=q(z_{2,p})\) and \(\zeta_p=q(z_{4,p})\).
\(q_8\) is the original eight-observation projection, and \(k_p\) its four-polynomial kernel generator.
\(g_{\ker}\) is the actual last coefficient tensor map on the original source kernel.
\(q_{\operatorname{range}\ell}:T\to T/\operatorname{range}\ell\) is the further cokernel projection.

Source: original quotient projections, scalar tensor-image annihilators,
the earned scalar readout and primitive polynomial boundary values.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.OriginalPolynomialScalarReadoutCokernel

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorCoefficientImageScalarObstructions
open MathlibExt.TensorCoefficientImageScalarReadoutObstructions
open MathlibExt.TensorImageScalarCoefficientAnnihilators
open MathlibExtTest.OriginalPolynomialImageRowBoundary
open MathlibExtTest.OriginalPolynomialImageBoundaryValues
open MathlibExtTest.OriginalPolynomialScalarCokernelReadout
open MathlibExtTest.UnrestrictedPolynomialEightFourTwo

/-- Every actual element of the original eight-polynomial observation
quotient is killed by8. This is the original quotient by ker(observeEight),
not a substituted polynomial ring over a residue field.

\(8n=0\) in the original quotient by \(\ker(\operatorname{observeEight})\).

Source: native quotient-zero membership and the original eight-image observation. -/
theorem originalPolynomialSourceTarget_eight_zero
    (n : coefficients ⧸ observeEight.ker) : (8 : ℤ) • n = 0 := by
  obtain ⟨p, rfl⟩ := observeEight.ker.mkQ_surjective n
  rw [← map_smul]
  apply Submodule.Quotient.mk_eq_zero.mpr
  change observeEight ((8 : ℤ) • p) = 0
  apply Submodule.Quotient.mk_eq_zero.mpr
  exact ⟨p, rfl⟩

/-- Every original target class in T is killed by4. The actual coefficient
map is 2•id_ℤ and the original source target is killed by8, so this follows
on its tensor image before taking the specified image quotient.

\(4y=0\) for every original \(y\in T\).

Source: earned source annihilation and native scalar coefficient image quotients. -/
theorem originalPolynomialImageTarget_four_zero
    (y : (integerTwo.lTensor (coefficients ⧸ observeEight.ker)).range ⧸
      (tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range) :
    (4 : ℤ) • y = 0 := by
  have hN : ∀ n : coefficients ⧸ observeEight.ker, (4 * 2 : ℤ) • n = 0 := by
    intro n
    simpa using originalPolynomialSourceTarget_eight_zero n
  exact scalar_coefficient_image_quotient_annihilator (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
    (4 : ℤ) (2 : ℤ) hN (tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range y

/-- The actual scalar readout ℓ:T/range(D)→T has only two-annihilated
values. This strengthens a pointwise original boundary obstruction to an
obstruction for the further native scalar-readout map itself.

\(2\ell(z)=0\) for every original \(z\in A\).

Source: original target four-annihilation and the earned readout-value annihilator. -/
theorem originalPolynomialScalarReadout_two_zero
    (z : ((integerTwo.lTensor (coefficients ⧸ observeEight.ker)).range ⧸
      (tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range) ⧸
      (tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
        integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
          sourceProjection.ker.subtype).range) :
    (2 : ℤ) • tensorImageConnectingScalarReadout.{0, 0, 0, 0, 0, 0, 0}
      integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
        sourceProjection.ker.subtype (2 : ℤ) originalResidueTwo_scalar_two_zero z = 0 := by
  apply tensorImageConnectingScalarReadout_value_annihilator
  intro y
  simpa using originalPolynomialImageTarget_four_zero y

/-- The original primitive two-polynomial target class has no preimage
under ℓ. Its double is the same nonzero original four-polynomial boundary
class, whereas every actual ℓ-value is killed by2.

\(\xi_1\notin\operatorname{range}\ell\), since \(2\xi_1=\zeta_1\ne0\).

Source: the earned scalar-readout obstruction and primitive target nonvanishing. -/
theorem originalPolynomialScalarReadout_one_no_preimage :
    ¬ ∃ z : ((integerTwo.lTensor (coefficients ⧸ observeEight.ker)).range ⧸
      (tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range) ⧸
      (tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
        integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
          sourceProjection.ker.subtype).range,
      tensorImageConnectingScalarReadout.{0, 0, 0, 0, 0, 0, 0}
        integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
          sourceProjection.ker.subtype (2 : ℤ) originalResidueTwo_scalar_two_zero z =
        (tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
          (originalPolynomialTwoImage (1 : coefficients)) := by
  rintro ⟨z, hz⟩
  have he := originalPolynomialScalarReadout_two_zero z
  rw [hz] at he
  exact originalPolynomialTwoImage_one_twice_nonzero he

/-- The same primitive original target is nonzero in the actual further
cokernel T/range(ℓ). This second cokernel is distinguished from T/range(D)
and retains the original primitive polynomial value.

\(q_{\operatorname{range}\ell}(\xi_1)\ne0\).

Source: native quotient-zero membership and absence of a scalar-readout preimage. -/
theorem originalPolynomialScalarReadout_cokernel_class_nonzero :
    (tensorImageConnectingScalarReadout.{0, 0, 0, 0, 0, 0, 0}
      integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
        sourceProjection.ker.subtype (2 : ℤ) originalResidueTwo_scalar_two_zero).range.mkQ
          ((tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
            (originalPolynomialTwoImage (1 : coefficients))) ≠ 0 := by
  intro he
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_eq_zero.mp he
  exact originalPolynomialScalarReadout_one_no_preimage ⟨z, hz⟩

end MathlibExtTest.OriginalPolynomialScalarReadoutCokernel
