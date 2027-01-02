/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.EndpointFiberFunctorTransformations
public import MathlibExtTest.Algebra.Homology.SplittingHomQuotientZModEightControls

/-!
# Scalar four loses a fiber difference while scalar three preserves all fibers

Use the split `ZMod 8` row and scalar natural transformations from
`SplittingHomQuotientZModEightControls`. Translation of the zero
endpoint representative by scalar two is nontrivial. Scalar four on
the mapped row kills its first-coordinate difference. Scalar three has
an inverse at the first endpoint and gives a bijection on every fiber.

The formulas use diagrammatic composition `⋆`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace EndpointFiberZModEightDifference

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open CategoryTheory.ShortComplex.Splitting
open SplittingHomQuotientZModEightControls

/-- The zero endpoint has its section representative in the identity-coefficient row.

\(b=\operatorname{base}_{s_{1_C}}(0)\).

Source: defined here. -/
def base : (S.map (𝟭 C)).endpointFiber (0 : V ⟶ V) := (splitting.map (𝟭 C)).fiberBase 0

/-- Scalar two translates the zero-endpoint representative.

\(x=T_{2\,1_V}(b)\).

Source: defined here. -/
def point : (S.map (𝟭 C)).endpointFiber (0 : V ⟶ V) := fiberTranslate twoPoint base

/-- The two fiber points have the nonzero scalar-two difference.

\(d_{s_{1_C}}(x,b)=2\,1_V\).

Source: derived here. -/
theorem difference_eq_two : (splitting.map (𝟭 C)).fiberDifference point base = twoPoint :=
  (splitting.map (𝟭 C)).fiberDifference_translate twoPoint base

/-- The translated fiber point differs from the zero-endpoint base.

\(x\ne b\).

Source: derived here. -/
theorem point_ne_base : point ≠ base := by
  intro h
  have hh := ((splitting.map (𝟭 C)).fiberDifference_eq_zero_iff point base).mpr h
  rw [difference_eq_two] at hh
  exact twoPoint_ne_zero hh

/-- Scalar four makes the two distinct fiber images coincide.

\((\operatorname{scalarFamily}(4))_*(x)=(\operatorname{scalarFamily}(4))_*(b)\).

Source: derived here. -/
theorem fourFiber_eq : endpointFiberTransformation (scalarFamily 4) point =
    endpointFiberTransformation (scalarFamily 4) base := by
  apply ((splitting.map (𝟭 C)).fiberRowMap_eq_iff_difference
    (splitting.map (𝟭 C)) (S.mapNatTrans (scalarFamily 4)) point base).mpr
  rw [difference_eq_two]
  exact twoPoint_comp_four

/-- Scalar four fails to be injective on the zero-endpoint fiber.

\((\operatorname{scalarFamily}(4))_*\text{ is not injective on }
\operatorname{Fiber}_{S_{1_C}}(V,0)\).

Source: derived here. -/
theorem fourFiber_not_injective :
    ¬ Function.Injective (endpointFiberTransformation (S := S) (scalarFamily 4)
      (y := (0 : V ⟶ V))) := by
  intro h
  exact point_ne_base (h fourFiber_eq)

/-- Scalar three gives a bijection on every endpoint fiber.

\((\operatorname{scalarFamily}(3))_*:\operatorname{Fiber}(V,y)\to
\operatorname{Fiber}(V,y\star(3\,1_V))
\text{ is bijective}\).

Source: derived here. -/
theorem threeFiber_bijective (y : V ⟶ V) :
    Function.Bijective (endpointFiberTransformation (S := S) (scalarFamily 3) (y := y)) := by
  letI : IsIso ((scalarFamily 3).app V) := scalarThree_isIso V
  exact splitting.fiberTransformation_bijective_of_isIso_first (scalarFamily 3) y

end EndpointFiberZModEightDifference
