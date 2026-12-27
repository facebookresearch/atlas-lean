/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.EndpointFiberMaps
public import MathlibExtTest.Algebra.Homology.SplittingHomQuotientModSixControls

/-!
# Source multiplication on a Mod6 endpoint fiber

For the standard split `ZMod 6` row, translate the zero endpoint lift
by scalar three at the first endpoint. The resulting point is nonzero.
Precomposition by scalar two kills its difference from the zero lift.
Precomposition by scalar five reflects equality of middle maps because
its square is the identity. These are fiber statements using the same
row and scalar maps as the endpoint quotient controls.

The formulas use diagrammatic composition `⋆`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace EndpointFiberModSixSource

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open CategoryTheory.ShortComplex.Splitting
open SplittingHomQuotientModSixControls

/-- The zero endpoint representative is supplied by the section.

\(b=\operatorname{base}_s(0)\).

Source: defined here. -/
def base : S.endpointFiber (0 : V ⟶ V) := splitting.fiberBase 0

/-- Scalar three translates the zero lift at its first coordinate.

\(x=T_{3\,1_V}(b)\).

Source: defined here. -/
def point : S.endpointFiber (0 : V ⟶ V) := fiberTranslate three base

/-- The two fiber points have difference scalar three.

\(d_s(x,b)=3\,1_V\).

Source: derived here. -/
theorem difference_eq_three : splitting.fiberDifference point base = three :=
  splitting.fiberDifference_translate three base

/-- The scalar-three translation is distinct from the zero lift.

\(x\ne b\).

Source: derived here. -/
theorem point_ne_base : point ≠ base := by
  intro h
  have hh := (splitting.fiberDifference_eq_zero_iff point base).mpr h
  rw [difference_eq_three] at hh
  exact three_ne_zero hh

/-- Source multiplication by two kills the difference coordinate.

\(d_s(2^*(x),2^*(b))=0\).

Source: derived here. -/
theorem two_source_difference_zero : splitting.fiberDifference
    (endpointFiberPrecompose two point) (endpointFiberPrecompose two base) = 0 := by
  rw [fiberDifference_source, difference_eq_three]
  exact two_comp_three

/-- Source multiplication by two makes the two fiber images coincide.

\(2^*(x)=2^*(b)\).

Source: derived here. -/
theorem two_source_eq : endpointFiberPrecompose two point = endpointFiberPrecompose two base :=
  (splitting.fiberDifference_eq_zero_iff _ _).mp two_source_difference_zero

/-- Source multiplication by two fails to be injective on the zero-endpoint fiber.

\(2^*|_{\operatorname{Fiber}_S(V,0)}\text{ is not injective}\).

Source: derived here. -/
theorem two_source_not_injective :
    ¬ Function.Injective (endpointFiberPrecompose (S := S) two (y := (0 : V ⟶ V))) := by
  intro h
  exact point_ne_base (h two_source_eq)

/-- Source multiplication by five reflects equality in each endpoint fiber.

\(5^*(x)=5^*(z)\Longrightarrow x=z\).

Source: derived here. -/
theorem five_source_injective (y : V ⟶ V) :
    Function.Injective (endpointFiberPrecompose (S := S) five (y := y)) := by
  intro x z h
  apply endpointFiber_ext
  have hh := congrArg (fun w : S.endpointFiber (five ≫ y) => five ≫ w.val) h
  simpa only [endpointFiberPrecompose, ← Category.assoc, five_comp_five,
    Category.id_comp] using hh

end EndpointFiberModSixSource
