/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NaturalBoundaryDifferenceCoefficientDetection
public import MathlibExtTest.Algebra.Homology.ModEightNativeInvisibleClassification
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# An actual nonflat integral unit is invisible to both original boundary rings

The original scalar-four coefficient on ZMod8 is square-zero and
invisible on scalar-two boundary objects. Native nilpotence gives
a nontrivial scalar-five unit, whose actual boundary observation is the identity.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.ModEightBoundaryUnit

open CategoryTheory CategoryTheory.Limits MathlibExt.BoundaryObservation
open MathlibExtTest.ModEightInvisible

/-- **The original scalar-two family is an actual natural identity coefficient.**
Use the original integral module \(X=\mathbb Z/8\), its scalar-two
operator \(D\), and original scalar-four coefficient \(F\). All native
endomorphisms, boundary rings and coimage/image factors retain this original carrier.

On \(\mathrm{ModuleCat}\,\mathbb Z\), the original natural family is
\(D_2=2\,\mathrm{id}\), using native natural-transformation addition.
Its structural naturality earns every original endomorphism square.

Source: derived here.
-/
def scalarTwoFamily : 𝟭 (ModuleCat.{0} ℤ) ⟶ 𝟭 (ModuleCat.{0} ℤ) :=
  (2 : ℕ) • 𝟙 (𝟭 (ModuleCat.{0} ℤ))

/-- **The natural scalar family retains the original selected scalar-two operator.**
Use the original integral module \(X=\mathbb Z/8\), its scalar-two
operator \(D\), and original scalar-four coefficient \(F\). All native
endomorphisms, boundary rings and coimage/image factors retain this original carrier.

At the original \(X=\mathbb Z/8\), the actual family component is
\(D_2(X)=D\), with original residue value \(2x\).

Source: derived here.
-/
theorem scalarTwoFamily_original : scalarTwoFamily.app X = D := by
  rw [scalarTwoFamily, two_nsmul]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x + x = d x
  rw [d_value]
  fin_cases x <;> decide

/-- **The original scalar-four coefficient is an actual native endomorphism-ring element.**
Use the original integral module \(X=\mathbb Z/8\), its scalar-two
operator \(D\), and original scalar-four coefficient \(F\). All native
endomorphisms, boundary rings and coimage/image factors retain this original carrier.

Let \(a=\mathrm{End.of}(F)\), where the original \(F(x)=4x\).
The original native ModuleCat map, carrier and scalar action are retained.

Source: derived here.
-/
def alpha : End X := End.of F

/-- **The original scalar-four endomorphism belongs to the actual invisible ideal.**
Use the original integral module \(X=\mathbb Z/8\), its scalar-two
operator \(D\), and original scalar-four coefficient \(F\). All native
endomorphisms, boundary rings and coimage/image factors retain this original carrier.

The original \(F\) is invisible at both scalar-two boundaries, so
\(a\in I_{D_2}\), with its actual original coefficient and naturality unchanged.

Source: derived here.
-/
theorem alpha_invisible : alpha ∈ boundaryInvisibleIdeal scalarTwoFamily X := by
  apply (boundaryInvisibleIdeal_original_iff scalarTwoFamily X alpha).mpr
  simpa only [scalarTwoFamily_original] using nativeCoefficient.property

/-- **The original invisible endomorphism is nonzero.**
Use the original integral module \(X=\mathbb Z/8\), its scalar-two
operator \(D\), and original scalar-four coefficient \(F\). All native
endomorphisms, boundary rings and coimage/image factors retain this original carrier.

Its original native underlying map is \(F\ne0\), detected at the
original unit residue. Thus \(a\ne0\) in the actual endomorphism ring.

Source: derived here.
-/
theorem alpha_nonzero : alpha ≠ 0 := by
  intro h
  have hs := congrArg End.asHom h
  change F = End.addEquiv (X := X) 0 at hs
  exact native_F_nonzero (by simpa only [map_zero] using hs)

/-- **The original invisible scalar-four endomorphism is square-zero.**
Use the original integral module \(X=\mathbb Z/8\), its scalar-two
operator \(D\), and original scalar-four coefficient \(F\). All native
endomorphisms, boundary rings and coimage/image factors retain this original carrier.

On the original \(\mathbb Z/8\) module, \(a^2=0\), since
\(4(4x)=16x=0\). Actual End multiplication and native coefficient values are retained.

Source: derived here.
-/
theorem alpha_square_zero : alpha ^ 2 = 0 := by
  rw [pow_two]
  apply (End.homEquiv).injective
  change F ≫ F = 0
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change f (f x) = 0
  rw [f_value, f_value]
  fin_cases x <;> decide

/-- **The original invisible perturbation gives an actual native unit.**
Use the original integral module \(X=\mathbb Z/8\), its scalar-two
operator \(D\), and original scalar-four coefficient \(F\). All native
endomorphisms, boundary rings and coimage/image factors retain this original carrier.

Let \(u=1+a\), the original scalar-five endomorphism of \(\mathbb Z/8\).
Its actual native unit proof follows from the proven square-zero coefficient.

Source: derived here.
-/
def originalUnit : End X := 1 + alpha

/-- **The original scalar-five perturbation is a native unit.**
Use the original integral module \(X=\mathbb Z/8\), its scalar-two
operator \(D\), and original scalar-four coefficient \(F\). All native
endomorphisms, boundary rings and coimage/image factors retain this original carrier.

The actual original \(a^2=0\) gives \(\mathrm{IsUnit}(1+a)\) by the
existing native nilpotent-unit theorem, without a desired-isomorphism premise.

Source: derived here.
-/
theorem originalUnit_isUnit : IsUnit originalUnit :=
  (show IsNilpotent alpha from ⟨2, alpha_square_zero⟩).isUnit_one_add

/-- **The actual original unit is not the identity.**
Use the original integral module \(X=\mathbb Z/8\), its scalar-two
operator \(D\), and original scalar-four coefficient \(F\). All native
endomorphisms, boundary rings and coimage/image factors retain this original carrier.

Since the original \(a\ne0\), one has \(u=1+a\ne1\) in the native
endomorphism ring of the original module.

Source: derived here.
-/
theorem originalUnit_ne_one : originalUnit ≠ 1 := by
  intro h
  apply alpha_nonzero
  apply add_left_cancel (a := (1 : End X))
  simpa only [originalUnit, add_zero] using h

/-- **Both actual boundary rings see the original nontrivial unit as identity.**
Use the original integral module \(X=\mathbb Z/8\), its scalar-two
operator \(D\), and original scalar-four coefficient \(F\). All native
endomorphisms, boundary rings and coimage/image factors retain this original carrier.

The original \(a\in I_{D_2}\) gives
\(\Omega_{D_2}(u)=1\), although \(u\ne1\) and \(u\) is an actual native unit.

Source: derived here.
-/
theorem originalUnit_boundary_identity :
    boundaryEndRepresentation scalarTwoFamily X originalUnit = 1 := by
  have ha : boundaryEndRepresentation scalarTwoFamily X alpha = 0 :=
    RingHom.mem_ker.mp alpha_invisible
  rw [originalUnit, map_add, map_one, ha, add_zero]

/-- **The original invisible unit difference has a nonzero actual middle factor.**
Use the original integral module \(X=\mathbb Z/8\), its scalar-two
operator \(D\), and original scalar-four coefficient \(F\). All native
endomorphisms, boundary rings and coimage/image factors retain this original carrier.

The actual original ideal element \(a=u-1\ne0\) is detected by
\(\Phi_I(a)\ne0\), while both boundary observations of \(u\) equal identity.

Source: derived here.
-/
theorem originalUnit_invisible_middle_nonzero :
    invisibleIdealMiddleProbe scalarTwoFamily X ⟨alpha, alpha_invisible⟩ ≠ 0 := by
  intro h
  have hz := (invisibleIdealMiddleProbe_zero_iff scalarTwoFamily X
    ⟨alpha, alpha_invisible⟩).mp h
  exact alpha_nonzero (congrArg Subtype.val hz)

end MathlibExtTest.ModEightBoundaryUnit
