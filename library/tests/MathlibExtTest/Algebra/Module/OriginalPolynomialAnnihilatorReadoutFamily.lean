/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageAnnihilatorReadoutLinearFamily
public import MathlibExtTest.Algebra.Module.OriginalPolynomialScalarReadoutCokernel

/-!
# A nonzero, noninjective original polynomial annihilator readout family

Keep the original polynomial eight-to-four source and coefficient pair
ℤ --2→ ℤ → ℤ/2. The native coefficient annihilator I contains the actual
integer scalars2 and4. The original scalar readout family
\(\Lambda:I\to\operatorname{Hom}_{\mathbb Z}(A,T)\) satisfies
\(\Lambda(2)(q_D\xi_1)=\zeta_1\ne0\), while \(\Lambda(4)=0\).

The scalar4 is nonzero in I. Thus Λ is a genuine nonzero and noninjective
reader family over the same original nonflat polynomial model, with no
faithfulness or expected kernel supplied.

Source: original primitive boundary values, target four-annihilation,
native coefficient annihilators and the actual linear readout family.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.OriginalPolynomialAnnihilatorReadoutFamily

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorImageAnnihilatorReadoutLinearFamily
open MathlibExtTest.OriginalPolynomialImageRowBoundary
open MathlibExtTest.OriginalPolynomialImageBoundaryValues
open MathlibExtTest.OriginalPolynomialScalarCokernelReadout
open MathlibExtTest.OriginalPolynomialScalarReadoutCokernel
open MathlibExtTest.UnrestrictedPolynomialEightFourTwo

/-- The actual integer scalar2 lies in the native coefficient annihilator
of ℤ/2. This is a specified original scalar, not a chosen quotient value.

Source: native annihilator membership and actual residue-two scalar annihilation. -/
def originalPolynomialAnnihilatorTwo : Module.annihilator ℤ (ZMod 2) :=
  ⟨2, Module.mem_annihilator.mpr originalResidueTwo_scalar_two_zero⟩

/-- The actual integer scalar4 also lies in the same coefficient ideal.
Its scalar witness is earned from two-annihilation of the original last
coefficient module.

Source: native annihilator membership and original scalar associativity. -/
def originalPolynomialAnnihilatorFour : Module.annihilator ℤ (ZMod 2) :=
  ⟨4, Module.mem_annihilator.mpr (by
    intro c
    have h : (4 : ℤ) = 2 * 2 := by norm_num
    rw [h, ← smul_smul, originalResidueTwo_scalar_two_zero, smul_zero])⟩

/-- At the original primitive target class ξ₁, the family value of the
specified scalar2 is the nonzero four-polynomial native boundary value
ζ₁. Both original quotient projections remain unchanged.

Source: actual family values and original primitive quotient doubling. -/
theorem originalPolynomialAnnihilatorTwo_value_nonzero :
    tensorImageAnnihilatorReadoutFamily.{0, 0, 0, 0, 0, 0, 0}
      integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
        sourceProjection.ker.subtype originalPolynomialAnnihilatorTwo
          ((tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
            integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
              sourceProjection.ker.subtype).range.mkQ
                ((tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
                  (originalPolynomialTwoImage (1 : coefficients)))) ≠ 0 := by
  rw [tensorImageAnnihilatorReadoutFamily_value]
  exact originalPolynomialTwoImage_one_twice_nonzero

/-- The family value of the actual nonzero coefficient scalar4 is the
zero linear map A→T, since every original target class is killed by4.
No faithful-reader or expected family-kernel hypothesis is used.

Source: actual family values and the earned original target four-annihilator. -/
theorem originalPolynomialAnnihilatorFour_family_zero :
    tensorImageAnnihilatorReadoutFamily.{0, 0, 0, 0, 0, 0, 0}
      integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
        sourceProjection.ker.subtype originalPolynomialAnnihilatorFour = 0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨y, rfl⟩ := (tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
    integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
      sourceProjection.ker.subtype).range.mkQ_surjective z
  rw [tensorImageAnnihilatorReadoutFamily_value]
  exact originalPolynomialImageTarget_four_zero y

/-- The specified scalar4 is nonzero in the native coefficient ideal I.
The assertion uses its original integer value and no ideal quotient model.

Source: the literal ideal subtype value and integer arithmetic. -/
theorem originalPolynomialAnnihilatorFour_nonzero : originalPolynomialAnnihilatorFour ≠ 0 := by
  intro h
  have hv := congrArg Subtype.val h
  change (4 : ℤ) = 0 at hv
  norm_num at hv

/-- The actual original polynomial family Λ is noninjective: its
nonzero scalar4 has the same zero value as the ideal's zero element.
The separately nonzero scalar2 value gives a genuine nonfaithful family.

Source: the original nonzero scalar and earned zero family value. -/
theorem originalPolynomialAnnihilatorFamily_not_injective :
    ¬ Function.Injective (tensorImageAnnihilatorReadoutFamily.{0, 0, 0, 0, 0, 0, 0}
      integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
        sourceProjection.ker.subtype) := by
  intro h
  have he := originalPolynomialAnnihilatorFour_family_zero
  have hz : tensorImageAnnihilatorReadoutFamily.{0, 0, 0, 0, 0, 0, 0}
      integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
        sourceProjection.ker.subtype originalPolynomialAnnihilatorFour =
    tensorImageAnnihilatorReadoutFamily.{0, 0, 0, 0, 0, 0, 0}
      integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
        sourceProjection.ker.subtype 0 := by simpa only [map_zero] using he
  exact originalPolynomialAnnihilatorFour_nonzero (h hz)

end MathlibExtTest.OriginalPolynomialAnnihilatorReadoutFamily
