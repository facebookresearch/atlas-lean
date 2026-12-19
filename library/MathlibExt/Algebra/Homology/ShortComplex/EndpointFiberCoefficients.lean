/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.EndpointFiberMaps

/-!
# Additive coefficient maps on endpoint fibers

Let `H : C ⥤ D` be additive between preadditive categories. Applying `H`
to a lift over `y : P ⟶ S.X₃` gives a lift over `H.map y` in `S.map H`,
with source `H.obj P`. This map retains source and row transport and
first-coordinate translations. Faithfulness gives reflection of equality
of lifts; it is not imposed on the coefficient map itself.

The notation `⋆` in formulas is diagrammatic composition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {S T : ShortComplex C} {P Q : C} (H : C ⥤ D) [H.Additive]

/-- An additive coefficient functor maps each lift to the image endpoint fiber.

\(H_*(x)=H(x_{\rm mid})\in\operatorname{Fiber}_{H(S)}(H(P),H(y))\).

Source: derived here. -/
def endpointFiberMap {y : P ⟶ S.X₃} (x : S.endpointFiber y) :
    (S.map H).endpointFiber (H.map y) :=
  ⟨H.map x.val, by
    change H.map x.val ≫ H.map S.g = H.map y
    rw [← H.map_comp, x.property]⟩

/-- The coefficient image has the functor-mapped middle map.

\((H_*(x))_{\rm mid}=H(x_{\rm mid})\).

Source: derived here. -/
theorem endpointFiberMap_val {y : P ⟶ S.X₃} (x : S.endpointFiber y) :
    (endpointFiberMap H x).val = H.map x.val := rfl

/-- Coefficient mapping commutes with source transport on middle maps.

\((H_*(u^*(x)))_{\rm mid}=((H(u))^*(H_*(x)))_{\rm mid}\).

Source: derived here. -/
theorem endpointFiberMap_source_val (u : Q ⟶ P) {y : P ⟶ S.X₃}
    (x : S.endpointFiber y) :
    (endpointFiberMap H (endpointFiberPrecompose u x)).val =
      (endpointFiberPrecompose (H.map u) (endpointFiberMap H x)).val :=
  H.map_comp _ _

/-- Coefficient mapping commutes with row transport on middle maps.

\((H_*(\phi_*(x)))_{\rm mid}=((H(\phi))_*(H_*(x)))_{\rm mid}\).

Source: derived here. -/
theorem endpointFiberMap_row_val (φ : S ⟶ T) {y : P ⟶ S.X₃}
    (x : S.endpointFiber y) :
    (endpointFiberMap H (endpointFiberRowMap φ x)).val =
      (endpointFiberRowMap (H.mapShortComplex.map φ) (endpointFiberMap H x)).val :=
  H.map_comp _ _

/-- Faithful coefficients reflect equality of lifts in a fixed endpoint fiber.

\(H_*(x)=H_*(z)\Longleftrightarrow x=z\quad\text{if }H\text{ is faithful}\).

Source: derived here. -/
theorem endpointFiberMap_eq_iff [H.Faithful] {y : P ⟶ S.X₃}
    (x z : S.endpointFiber y) : endpointFiberMap H x = endpointFiberMap H z ↔ x = z := by
  constructor
  · intro h
    apply endpointFiber_ext
    exact (Functor.map_injective_iff H x.val z.val).mp (congrArg Subtype.val h)
  · rintro rfl
    rfl

/-- Faithful coefficients give an injective map on each endpoint fiber.

\(H_*:\operatorname{Fiber}_S(P,y)\to\operatorname{Fiber}_{H(S)}(H(P),H(y))
\text{ is injective}\).

Source: derived here. -/
theorem endpointFiberMap_injective [H.Faithful] (y : P ⟶ S.X₃) :
    Function.Injective (endpointFiberMap H (y := y)) := by
  intro x z h
  exact (endpointFiberMap_eq_iff H x z).mp h

namespace Splitting

variable (s : S.Splitting)

/-- Mapping the section representative gives the section representative of the mapped splitting.

\(H_*(\operatorname{base}_s(y))=\operatorname{base}_{H(s)}(H(y))\).

Source: derived here. -/
theorem fiberBase_map (y : P ⟶ S.X₃) :
    endpointFiberMap H (s.fiberBase y) = (s.map H).fiberBase (H.map y) := by
  apply endpointFiber_ext
  exact H.map_comp _ _

/-- Mapping a translation maps its first-endpoint parameter.

\(H_*(T_a(x))=T_{H(a)}(H_*(x))\).

Source: derived here. -/
theorem fiberTranslate_map (a : P ⟶ S.X₁) {y : P ⟶ S.X₃}
    (x : S.endpointFiber y) :
    endpointFiberMap H (fiberTranslate a x) =
      fiberTranslate (H.map a) (endpointFiberMap H x) := by
  apply endpointFiber_ext
  change H.map (a ≫ S.f + x.val) = H.map a ≫ H.map S.f + H.map x.val
  rw [H.map_add, H.map_comp]

/-- The difference of coefficient-mapped lifts is the mapped difference.

\(d_{H(s)}(H_*(x),H_*(z))=H(d_s(x,z))\).

Source: derived here. -/
theorem fiberDifference_map {y : P ⟶ S.X₃} (x z : S.endpointFiber y) :
    (s.map H).fiberDifference (endpointFiberMap H x) (endpointFiberMap H z) =
      H.map (s.fiberDifference x z) := by
  change (H.map x.val - H.map z.val) ≫ H.map s.r = H.map ((x.val - z.val) ≫ s.r)
  rw [H.map_comp, H.map_sub]

/-- Coefficient reflection of fiber equality is exactly reflection of the mapped difference.

\(H_*(x)=H_*(z)\Longleftrightarrow H(d_s(x,z))=0\).

Source: derived here. -/
theorem fiberMap_eq_iff_difference_zero {y : P ⟶ S.X₃}
    (x z : S.endpointFiber y) :
    endpointFiberMap H x = endpointFiberMap H z ↔ H.map (s.fiberDifference x z) = 0 := by
  rw [← fiberDifference_map, fiberDifference_eq_zero_iff]

end Splitting

end CategoryTheory.ShortComplex
