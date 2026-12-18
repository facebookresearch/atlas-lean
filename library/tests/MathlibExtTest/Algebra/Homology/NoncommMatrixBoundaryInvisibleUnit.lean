/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductActionBoundaryObservationRing
public import MathlibExtTest.Algebra.Homology.NoncommMatrixInvisibleMiddle
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# The noncommutative two-action unit has identity boundary observations and a detected difference

The original matrix coefficient2E12 is square-zero and invisible
at its selected first-loop boundaries. The native unit1+2E12 retains
both monoid actions while its invisible middle difference remains nonzero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NoncommMatrixBoundaryUnit

open CategoryTheory CategoryTheory.Limits MathlibExt.BoundaryObservation
open MathlibExt.ProductActionScalar MathlibExtTest.RegularMatrixTwoAction
open MathlibExtTest.NoncommMatrixInvisible

local notation "g" => (Multiplicative.ofAdd 1 : Multiplicative ℕ)
local notation "D" => firstLoopActionDefectFamily (R := S) g (fun m => mul_comm _ _)

/-- **The original noncommutative coefficient is its actual action-endomorphism element.**
Use the published original ring \(S=M_2(\mathbb Z/4)\), its two-action
right-regular module \(X\), selected first-loop defect family \(D\),
and original coefficient \(f=2E_{12}\). All native objects and two monoid actions are retained.

Let \(a=\mathrm{End.of}(f)\), for the original two-action coefficient
\(f(x)=x(2E_{12})\). Both original monoid actions and the noncommutative ring are retained.

Source: derived here.
-/
def alpha : End X := End.of coefficient

/-- **The actual original matrix coefficient belongs to the native invisible ideal.**
Use the published original ring \(S=M_2(\mathbb Z/4)\), its two-action
right-regular module \(X\), selected first-loop defect family \(D\),
and original coefficient \(f=2E_{12}\). All native objects and two monoid actions are retained.

The original \(f\) has zero native kernel and quotient coefficients,
so \(a\in I_D\), retaining its original two-action endomorphism and native boundary objects.

Source: derived here.
-/
theorem alpha_invisible : alpha ∈ boundaryInvisibleIdeal D X := by
  apply (boundaryInvisibleIdeal_original_iff D X alpha).mpr
  exact invisibleMatrixCoefficient.property

/-- **The original invisible matrix endomorphism is nonzero.**
Use the published original ring \(S=M_2(\mathbb Z/4)\), its two-action
right-regular module \(X\), selected first-loop defect family \(D\),
and original coefficient \(f=2E_{12}\). All native objects and two monoid actions are retained.

Its actual original underlying coefficient is the published \(f\ne0\),
so \(a\ne0\) in the native action endomorphism ring.

Source: derived here.
-/
theorem alpha_nonzero : alpha ≠ 0 := by
  intro h
  have hs := congrArg End.asHom h
  change coefficient = End.addEquiv (X := X) 0 at hs
  exact coefficient_nonzero (by simpa only [map_zero] using hs)

/-- **The original noncommutative invisible coefficient is square-zero.**
Use the published original ring \(S=M_2(\mathbb Z/4)\), its two-action
right-regular module \(X\), selected first-loop defect family \(D\),
and original coefficient \(f=2E_{12}\). All native objects and two monoid actions are retained.

For the actual \(p=2E_{12}\), \(p^2=0\) follows from \(E_{12}^2=0\).
The actual original action endomorphism satisfies \(a^2=0\),
with noncommutative factor order retained.

Source: derived here.
-/
theorem alpha_square_zero : alpha ^ 2 = 0 := by
  have hp : p * p = 0 := by
    simp only [p, two_mul, mul_add, add_mul, e_values.2, zero_add]
  rw [pow_two]
  apply (End.homEquiv).injective
  change coefficient ≫ coefficient = 0
  apply Action.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x * p) * p = 0
  rw [mul_assoc, hp, mul_zero]

/-- **The original invisible matrix perturbation is an actual native action unit.**
Use the published original ring \(S=M_2(\mathbb Z/4)\), its two-action
right-regular module \(X\), selected first-loop defect family \(D\),
and original coefficient \(f=2E_{12}\). All native objects and two monoid actions are retained.

Let \(u=1+a\), retaining the original action object \(X\) and both monoid
loops. The actual square-zero coefficient earns its unit property.

Source: derived here.
-/
def originalUnit : End X := 1 + alpha

/-- **The original noncommutative two-action perturbation is a unit.**
Use the published original ring \(S=M_2(\mathbb Z/4)\), its two-action
right-regular module \(X\), selected first-loop defect family \(D\),
and original coefficient \(f=2E_{12}\). All native objects and two monoid actions are retained.

The proven actual \(a^2=0\) gives \(\mathrm{IsUnit}(u)\), by the existing
native nilpotent-unit theorem on the actual noncommutative endomorphism ring.

Source: derived here.
-/
theorem originalUnit_isUnit : IsUnit originalUnit :=
  (show IsNilpotent alpha from ⟨2, alpha_square_zero⟩).isUnit_one_add

/-- **The actual original unit is a native action isomorphism.**
Use the published original ring \(S=M_2(\mathbb Z/4)\), its two-action
right-regular module \(X\), selected first-loop defect family \(D\),
and original coefficient \(f=2E_{12}\). All native objects and two monoid actions are retained.

The native theorem for original End elements turns the earned unit
into \(\mathrm{IsIso}(u.\mathrm{asHom})\), retaining both original monoid actions.

Source: derived here.
-/
theorem originalUnit_isIso : IsIso originalUnit.asHom :=
  (CategoryTheory.isUnit_iff_isIso originalUnit).mp originalUnit_isUnit

/-- **The original native unit is not the identity.**
Use the published original ring \(S=M_2(\mathbb Z/4)\), its two-action
right-regular module \(X\), selected first-loop defect family \(D\),
and original coefficient \(f=2E_{12}\). All native objects and two monoid actions are retained.

Since its original invisible coefficient \(a\ne0\), the actual
\(u=1+a\) differs from identity on the original product-action object.

Source: derived here.
-/
theorem originalUnit_ne_one : originalUnit ≠ 1 := by
  intro h
  apply alpha_nonzero
  apply add_left_cancel (a := (1 : End X))
  simpa only [originalUnit, add_zero] using h

/-- **The actual boundary pair sees the original nontrivial action unit as identity.**
Use the published original ring \(S=M_2(\mathbb Z/4)\), its two-action
right-regular module \(X\), selected first-loop defect family \(D\),
and original coefficient \(f=2E_{12}\). All native objects and two monoid actions are retained.

The original \(a\in I_D\) gives \(\Omega_D(u)=1\), despite the actual
nontrivial action isomorphism \(u\ne1\).

Source: derived here.
-/
theorem originalUnit_boundary_identity : boundaryEndRepresentation D X originalUnit = 1 := by
  have ha : boundaryEndRepresentation D X alpha = 0 := RingHom.mem_ker.mp alpha_invisible
  rw [originalUnit, map_add, map_one, ha, add_zero]

/-- **The actual original unit keeps its noncommutative matrix value.**
Use the published original ring \(S=M_2(\mathbb Z/4)\), its two-action
right-regular module \(X\), selected first-loop defect family \(D\),
and original coefficient \(f=2E_{12}\). All native objects and two monoid actions are retained.

At the original matrix unit \(1\in S\), the actual action morphism
satisfies \(u(1)=1+p\), where \(p=2E_{12}\ne0\).

Source: derived here.
-/
theorem originalUnit_unit_value : originalUnit.asHom.hom (1 : S) = 1 + p := by
  change (1 : S) + (1 : S) * p = 1 + p
  rw [one_mul]

/-- **The invisible unit difference has a detected original middle coefficient.**
Use the published original ring \(S=M_2(\mathbb Z/4)\), its two-action
right-regular module \(X\), selected first-loop defect family \(D\),
and original coefficient \(f=2E_{12}\). All native objects and two monoid actions are retained.

The actual original \(a=u-1\) has \(\Phi_I(a)\ne0\), retaining the
native coimage/image action structures and original noncommutative coefficient.

Source: derived here.
-/
theorem originalUnit_middle_difference_nonzero :
    invisibleIdealMiddleProbe D X ⟨alpha, alpha_invisible⟩ ≠ 0 := by
  intro h
  have hz := (invisibleIdealMiddleProbe_zero_iff D X ⟨alpha, alpha_invisible⟩).mp h
  exact alpha_nonzero (congrArg Subtype.val hz)

end MathlibExtTest.NoncommMatrixBoundaryUnit
