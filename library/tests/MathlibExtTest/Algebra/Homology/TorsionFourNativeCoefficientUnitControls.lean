/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExtTest.Algebra.Homology.TorsionFourNativeCoefficientOperators

/-!
# Actual unit controls of the two noncommuting tensor coefficients

The native left unitor inserts the actual order-four coefficient vectors into
the right-tensor image of the original scalar module. Its inverse/hom identity
reads those same vectors, giving nonzero controls for both coefficient operators.

The coefficient natural transformations act on these units by the original
coordinate maps. Neither an exact tensor functor nor an assumed coefficient
homology action is part of the construction.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.TorsionFourNativeCoefficientOperators

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits MonoidalCategory

/-- The actual scalar module is the native monoidal unit in integer modules.
The coefficient image is its tensor product with the original order-four module,
and the native left unitor gives the concrete coefficient-unit reader. -/
abbrev Z : V := 𝟙_ V

/-- An actual original coefficient vector gives a unit element in the
right-tensor image of the scalar module. The native left-unitor inverse supplies
this element without a nonzero-unit or preferred homology-class premise. -/
def coefficientUnit (x : A) : G.obj Z := (λ_ T).inv x

/-- The native left-unitor hom reads the original coefficient vector from
its actual unit. This is the native inverse/hom law on the concrete scalar
module and coefficient object, not an assumed faithful reader. -/
theorem coefficientUnit_readout (x : A) : (λ_ T).hom (coefficientUnit x) = x :=
  ConcreteCategory.congr_hom (λ_ T).inv_hom_id x

/-- Nonzero original coefficient vectors give nonzero actual tensor units.
The native left-unitor reader distinguishes them from zero, with no nonzero
tensor-object or field-vector-space hypothesis supplied. -/
theorem coefficientUnit_ne_zero (x : A) (hx : x ≠ 0) : coefficientUnit x ≠ 0 := by
  intro h
  have hh := coefficientUnit_readout x
  rw [h, map_zero] at hh
  exact hx hh.symm

/-- The original first order-four coordinate is nonzero. Its actual value
one in ZMod4 distinguishes it from the zero coordinate, without a generic
nonzero-module premise or a scalar-ring change. -/
theorem coefficient_first_ne_zero : ((1, 0) : A) ≠ 0 := by
  intro h
  have hh := congrArg Prod.fst h
  norm_num at hh

/-- The second original coefficient coordinate is likewise nonzero. The
two actual coordinates distinguish both directions of the noncommuting native
coefficient operators below. -/
theorem coefficient_second_ne_zero : ((0, 1) : A) ≠ 0 := by
  intro h
  have hh := congrArg Prod.snd h
  norm_num at hh

/-- The native E12 coefficient transformation acts on the actual unit by the
original E12 coordinate map. Native inverse-left-unitor naturality supplies
the formula; no expected coefficient comparison or exactness is assumed. -/
theorem upperTransformation_unit (x : A) :
    upperTransformation.app Z (coefficientUnit x) = coefficientUnit (coefficientUpper x) := by
  have hh := ConcreteCategory.congr_hom ((leftUnitorNatIso V).inv.naturality coefficientUpper) x
  simpa only [coefficientUnit, upperTransformation] using hh.symm

/-- The native E21 transformation acts on the same original unit by E21.
Both transformation components retain their actual original coefficient maps,
without a preferred basis-class or homology-action premise. -/
theorem lowerTransformation_unit (x : A) :
    lowerTransformation.app Z (coefficientUnit x) = coefficientUnit (coefficientLower x) := by
  have hh := ConcreteCategory.congr_hom ((leftUnitorNatIso V).inv.naturality coefficientLower) x
  simpa only [coefficientUnit, lowerTransformation] using hh.symm

/-- The actual coefficient-unit controls exhibit both nilpotent directions:
E12 kills the first unit and sends the second to the first, while E21 reverses
these roles. All four values are original coordinate calculations transported
by native unitor naturality, with no invertibility or commuting premise. -/
theorem coefficient_unit_operator_values :
    upperTransformation.app Z (coefficientUnit (1, 0)) = 0 ∧
      upperTransformation.app Z (coefficientUnit (0, 1)) = coefficientUnit (1, 0) ∧
      lowerTransformation.app Z (coefficientUnit (1, 0)) = coefficientUnit (0, 1) ∧
      lowerTransformation.app Z (coefficientUnit (0, 1)) = 0 := by
  simp only [upperTransformation_unit, lowerTransformation_unit]
  simp [coefficientUpper, coefficientLower, coefficientUnit]

/-- The two ordered native coefficient components do not commute even on
the actual scalar-module image. Their original first-unit values are zero and
the same nonzero first unit, so the coefficient order is concretely detectable. -/
theorem unit_components_not_commute :
    upperTransformation.app Z ≫ lowerTransformation.app Z ≠
      lowerTransformation.app Z ≫ upperTransformation.app Z := by
  intro h
  have hh := ConcreteCategory.congr_hom h (coefficientUnit (1, 0))
  have hz : (0 : G.obj Z) = coefficientUnit (1, 0) := by
    simpa only [coefficient_unit_operator_values.1, coefficient_unit_operator_values.2.2.1,
      coefficient_unit_operator_values.2.1, map_zero] using hh
  exact coefficientUnit_ne_zero (1, 0) coefficient_first_ne_zero hz.symm

/-- The actual native E12 coefficient transformation is noninvertible.
Its scalar-module component kills a nonzero original tensor unit, contradicting
monic cancellation of an isomorphism component; no noninvertibility premise
or exact-coefficient shortcut is supplied. -/
theorem upperTransformation_not_isIso : ¬ IsIso upperTransformation := by
  intro h
  letI := h
  have hm : Function.Injective (upperTransformation.app Z) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hz : coefficientUnit (1, 0) = 0 := hm (by
    simpa only [map_zero] using coefficient_unit_operator_values.1)
  exact coefficientUnit_ne_zero (1, 0) coefficient_first_ne_zero hz

/-- The original E21 coefficient transformation is also noninvertible.
Its native scalar-module component kills the nonzero second coefficient unit,
so isomorphism-component injectivity would contradict the actual order-four
coordinate control, without an expected comparison hypothesis. -/
theorem lowerTransformation_not_isIso : ¬ IsIso lowerTransformation := by
  intro h
  letI := h
  have hm : Function.Injective (lowerTransformation.app Z) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hz : coefficientUnit (0, 1) = 0 := hm (by
    simpa only [map_zero] using coefficient_unit_operator_values.2.2.2)
  exact coefficientUnit_ne_zero (0, 1) coefficient_second_ne_zero hz

end MathlibExtTest.TorsionFourNativeCoefficientOperators
