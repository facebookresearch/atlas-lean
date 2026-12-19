/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Tactic

/-!
# Genuine nonflat native tensor coefficients and noncommuting transformations

The actual coefficient module is ZMod4 × ZMod4 over the integer ring. Native
tensoringRight gives its right-tensor coefficient functor and maps the two
original coordinate operators to coefficient natural transformations.

Both transformations are nonzero, square-zero and noninvertible, and they do
not commute. Native faithfulness of tensoringRight retains the original matrix
controls. The coefficient module is genuinely nonflat, without an exactness or
expected comparison hypothesis.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.TorsionFourNativeCoefficientOperators

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits MonoidalCategory

/-- The source and target category is the native category of small integer
modules. Both the coefficient module and original scalar module use the same
integer ring, without a field or flat-module reduction. -/
abbrev V := ModuleCat.{0} ℤ

/-- The original coefficient carrier consists of two actual order-four
coordinates. Its standard first coordinate is nonzero and is killed by four,
which gives the genuine nonflatness obstruction below. -/
abbrev A := ZMod 4 × ZMod 4

/-- The native coefficient module carries those two original order-four
coordinates with their canonical integer-module action. No homology object or
projective coefficient image is chosen as part of the data. -/
abbrev T : V := ModuleCat.of ℤ A

/-- The native right-tensor functor is obtained from tensoringRight on the
actual coefficient module. Its original module maps are retained, and native
monoidal additivity supplies the additive coefficient structure. -/
abbrev G : V ⥤ V := (tensoringRight V).obj T

/-- The first original coefficient operator is E12 on the two order-four
coordinates. It is an actual integer-linear module map and is not introduced
as an assumed natural transformation or invertible coefficient comparison. -/
def coefficientUpper : T ⟶ T := ModuleCat.ofHom
  { toFun := fun x => (x.2, 0)
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; simp }

/-- The second original coefficient operator is E21. Its ordered composition
with E12 distinguishes the first original order-four coordinate, providing a
noncommuting coefficient control before any homology or source transport. -/
def coefficientLower : T ⟶ T := ModuleCat.ofHom
  { toFun := fun x => (0, x.1)
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; simp }

/-- Both actual coordinate operators are square-zero. The two integer-linear
map identities are proved on the original coefficient carrier, without a
nilpotence or zero-object assumption. -/
theorem coefficient_coordinate_squared :
    coefficientUpper ≫ coefficientUpper = 0 ∧ coefficientLower ≫ coefficientLower = 0 := by
  constructor <;> ext x <;> rfl

/-- The original coefficient operators do not commute. Their ordered values
on the actual first coordinate are zero and one respectively, so the control
is not a formal distinction between named but equal transformations. -/
theorem coefficient_coordinates_not_commute :
    coefficientUpper ≫ coefficientLower ≠ coefficientLower ≫ coefficientUpper := by
  intro h
  have hh := ConcreteCategory.congr_hom h (1, 0)
  simpa [coefficientUpper, coefficientLower] using congrArg Prod.fst hh

/-- The original E12 coefficient operator is nonzero on the second actual
coordinate. This proves a genuine nonzero tensor transformation control when
native tensoringRight is applied, rather than assuming it as a premise. -/
theorem coefficient_upper_ne_zero : coefficientUpper ≠ 0 := by
  intro h
  have hh := ConcreteCategory.congr_hom h (0, 1)
  simpa [coefficientUpper] using congrArg Prod.fst hh

/-- Native tensoringRight sends the original E12 map to the actual additive
coefficient natural transformation. The component at a module is its left
whiskering of the original coefficient map, with no comparison Iso involved. -/
def upperTransformation : G ⟶ G := (tensoringRight V).map coefficientUpper

/-- The original E21 map gives the second native tensor coefficient
transformation. Both transformations act on the same actual nonflat module,
and their order is inherited from native tensoringRight. -/
def lowerTransformation : G ⟶ G := (tensoringRight V).map coefficientLower

/-- Native functoriality preserves the two original square-zero identities.
These are actual natural-transformation composites, without an asserted
nilpotent homology action or a coefficient-exactness hypothesis. -/
theorem transformations_squared :
    upperTransformation ≫ upperTransformation = 0 ∧ lowerTransformation ≫ lowerTransformation = 0 := by
  constructor
  · rw [upperTransformation, ← Functor.map_comp, coefficient_coordinate_squared.1, Functor.map_zero]
  · rw [lowerTransformation, ← Functor.map_comp, coefficient_coordinate_squared.2, Functor.map_zero]

/-- The two native coefficient transformations do not commute. Faithfulness
of the existing tensoringRight functor reflects their actual original ordered
matrix maps, without requiring fullness or an exact tensor coefficient. -/
theorem transformations_not_commute :
    upperTransformation ≫ lowerTransformation ≠ lowerTransformation ≫ upperTransformation := by
  intro h
  apply coefficient_coordinates_not_commute
  apply (tensoringRight V).map_injective
  simpa only [Functor.map_comp, upperTransformation, lowerTransformation] using h

/-- The actual E12 tensor coefficient transformation is nonzero. Native
tensoringRight faithfulness and its additive zero law retain the original
nonzero coefficient operator, without a faithful-homology assumption. -/
theorem upperTransformation_ne_zero : upperTransformation ≠ 0 := by
  intro h
  apply coefficient_upper_ne_zero
  apply (tensoringRight V).map_injective
  simpa only [Functor.map_zero, upperTransformation] using h

/-- Four annihilates every actual coefficient coordinate over the original
integer ring. This is the finite torsion equation of the concrete module,
independent of tensor functor exactness or homology. -/
theorem four_smul_coefficient_zero (x : A) : (4 : ℤ) • x = 0 := by
  apply Prod.ext <;> norm_num [zsmul_eq_mul]

/-- The coefficient module is not flat over the integer ring. Native flat
regular-scalar injectivity would cancel four on the nonzero first coordinate,
contradicting the original order-four torsion calculation. -/
theorem coefficient_module_not_flat : ¬ Module.Flat ℤ A := by
  intro h
  letI := h
  have hr : IsRegular (4 : ℤ) := by
    constructor <;> intro x y hx <;> omega
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := A) hr
  have hx : (4 : ℤ) • ((1, 0) : A) = (4 : ℤ) • (0 : A) := by
    rw [four_smul_coefficient_zero, smul_zero]
  have e := hi hx
  have ef := congrArg Prod.fst e
  norm_num at ef

end MathlibExtTest.TorsionFourNativeCoefficientOperators
