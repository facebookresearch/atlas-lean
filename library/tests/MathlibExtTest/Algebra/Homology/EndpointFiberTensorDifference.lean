/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.EndpointFiberCoefficients
public import MathlibExtTest.Algebra.Homology.OriginalSplitPointTensorQuotientControl

/-!
# A nonzero zero-endpoint fiber difference killed by tensoring

Use the split integer row and the tensor coefficient `H=-⊗ℤ/2` from
`OriginalSplitPointTensorQuotientControl`. In the fiber over the zero
endpoint, translate the zero section representative by twice the
identity at the first endpoint. This point differs from the base by a
nonzero first coordinate, but its tensor image agrees with the mapped
base. The split short-exact row remains short exact after tensoring.

The formulas use diagrammatic composition `⋆`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace EndpointFiberTensorDifference

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open CategoryTheory.ShortComplex.Splitting
open OriginalSplitPointTensorQuotientControl

/-- The zero endpoint has its splitting section representative.

\(b=\operatorname{base}_s(0)\).

Source: derived here. -/
def base : S.endpointFiber (0 : Z ⟶ Z) := splitting.fiberBase 0

/-- Twice the first-endpoint identity translates the zero endpoint representative.

\(x=T_{2\,1}(b)\).

Source: derived here. -/
def point : S.endpointFiber (0 : Z ⟶ Z) := fiberTranslate twice base

/-- The difference of the two lifts is twice the first-endpoint identity.

\(d_s(x,b)=2\,1_{\mathbb Z}\).

Source: derived here. -/
theorem difference_eq_twice : splitting.fiberDifference point base = twice :=
  splitting.fiberDifference_translate twice base

/-- The two middle lifts are distinct in the zero-endpoint fiber.

\(x\ne b\).

Source: derived here. -/
theorem point_ne_base : point ≠ base := by
  intro h
  have hh := (splitting.fiberDifference_eq_zero_iff point base).mpr h
  rw [difference_eq_twice] at hh
  exact twice_ne_zero hh

/-- The tensor coefficient kills the first-coordinate difference.

\(H(d_s(x,b))=0\).

Source: derived here. -/
theorem mapped_difference_zero : H.map (splitting.fiberDifference point base) = 0 := by
  rw [difference_eq_twice]
  exact tensor_twice_zero

/-- The tensor images of the distinct lifts agree in their fixed endpoint fiber.

\(H_*(x)=H_*(b)\).

Source: derived here. -/
theorem mapped_point_eq_base : endpointFiberMap H point = endpointFiberMap H base :=
  (fiberMap_eq_iff_difference_zero (H := H) splitting point base).mpr mapped_difference_zero

/-- The tensor fiber map fails to be injective.

\(H_*:\operatorname{Fiber}_S(\mathbb Z,0)\to\operatorname{Fiber}_{H(S)}(H(\mathbb Z),0)
\text{ is not injective}\).

Source: derived here. -/
theorem tensorFiber_not_injective :
    ¬ Function.Injective (endpointFiberMap H (y := (0 : Z ⟶ Z))) := by
  intro h
  exact point_ne_base (h mapped_point_eq_base)

/-- The mapped row remains short exact despite loss of the fiber difference.

\(H(S)\text{ is short exact}\).

Source: derived here. -/
theorem tensorRow_shortExact : (S.map H).ShortExact := tensor_split_shortExact

end EndpointFiberTensorDifference
