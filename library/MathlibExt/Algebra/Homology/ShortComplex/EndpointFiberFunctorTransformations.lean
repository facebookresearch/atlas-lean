/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.EndpointFiberCoefficients
public import MathlibExt.Algebra.Homology.ShortComplex.EndpointFiberLocalCriteria

/-!
# Natural transformations between coefficient images of endpoint fibers

Let `H,K : C ⥤ D` be additive and `a : H ⟶ K`. For a fixed source `P`
in `D`, the middle component of `a` maps the fiber over `y : P ⟶ H(S₃)`
to the fiber over `y ≫ a.app S₃`. The first component controls equality
and lifting within this fiber. For points mapped from a source
in `C`, naturality relates the transformation action to source
precomposition by `a` at that source.

The formulas use diagrammatic composition `⋆`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {S : ShortComplex C} {H K L : C ⥤ D} [H.Additive] [K.Additive] [L.Additive]
  (a : H ⟶ K) {P : D}

/-- The natural transformation acts by its middle component on a fixed-source fiber.

\(a_*(x)=x_{\rm mid}\star a_{S_2}\).

Source: defined here. -/
abbrev endpointFiberTransformation {y : P ⟶ H.obj S.X₃}
    (x : (S.map H).endpointFiber y) :
    (S.map K).endpointFiber (y ≫ a.app S.X₃) :=
  endpointFiberRowMap (S.mapNatTrans a) x

/-- The transformation retains the displayed middle-component formula.

\((a_*(x))_{\rm mid}=x_{\rm mid}\star a_{S_2}\).

Source: derived here. -/
theorem endpointFiberTransformation_val {y : P ⟶ H.obj S.X₃}
    (x : (S.map H).endpointFiber y) :
    (endpointFiberTransformation a x).val = x.val ≫ a.app S.X₂ := rfl

/-- Successive coefficient transformations compose in their order.

\((b_*(a_*(x)))_{\rm mid}=((a\star b)_*(x))_{\rm mid}\).

Source: derived here. -/
theorem endpointFiberTransformation_comp_val (b : K ⟶ L)
    {y : P ⟶ H.obj S.X₃} (x : (S.map H).endpointFiber y) :
    (endpointFiberTransformation b (endpointFiberTransformation a x)).val =
      (endpointFiberTransformation (a ≫ b) x).val :=
  Category.assoc _ _ _

/-- Source precomposition commutes with a coefficient transformation on middle maps.

\((u^*(a_*(x)))_{\rm mid}=(a_*(u^*(x)))_{\rm mid}\).

Source: derived here. -/
theorem endpointFiberTransformation_source_val {Q : D} (u : Q ⟶ P)
    {y : P ⟶ H.obj S.X₃} (x : (S.map H).endpointFiber y) :
    (endpointFiberPrecompose u (endpointFiberTransformation a x)).val =
      (endpointFiberTransformation a (endpointFiberPrecompose u x)).val :=
  (Category.assoc _ _ _).symm

/-- Naturality identifies transformation of a mapped point with source transport.

\((a_*(H_*(x)))_{\rm mid}=((a_Q)^*(K_*(x)))_{\rm mid}\).

Source: derived here. -/
theorem endpointFiberTransformation_original_point_val {Q : C}
    {y : Q ⟶ S.X₃} (x : S.endpointFiber y) :
    (endpointFiberTransformation a (endpointFiberMap H x)).val =
      (endpointFiberPrecompose (a.app Q) (endpointFiberMap K x)).val :=
  a.naturality x.val

namespace Splitting

variable (s : S.Splitting)

include s in
/-- A monic first coefficient component makes the fixed-source fiber action injective.

\(a_{S_1}\text{ monic}\Longrightarrow a_*\text{ injective on each fiber}\).

Source: derived here. -/
theorem fiberTransformation_injective_of_mono_first [Mono (a.app S.X₁)]
    (y : P ⟶ H.obj S.X₃) : Function.Injective (endpointFiberTransformation a (y := y)) := by
  haveI : Mono (S.mapNatTrans a).τ₁ := by
    change Mono (a.app S.X₁)
    infer_instance
  exact (s.map H).fiberRowMap_injective_of_mono_first (s.map K) (S.mapNatTrans a) y

include s in
/-- A right inverse of the first component lifts all points in the transformed fiber.

\(r\star a_{S_1}=1\Longrightarrow a_*\text{ surjective on each fiber}\).

Source: derived here. -/
theorem fiberTransformation_surjective_of_first_retraction
    (r : K.obj S.X₁ ⟶ H.obj S.X₁) (hr : r ≫ a.app S.X₁ = 𝟙 _)
    (y : P ⟶ H.obj S.X₃) :
    Function.Surjective (endpointFiberTransformation a (y := y)) :=
  (s.map H).fiberRowMap_surjective_of_first_retraction (s.map K) (S.mapNatTrans a) r hr y

include s in
/-- An invertible first component gives a bijective fixed-source fiber action.

\(a_{S_1}\text{ invertible}\Longrightarrow a_*\text{ bijective on each fiber}\).

Source: derived here. -/
theorem fiberTransformation_bijective_of_isIso_first [IsIso (a.app S.X₁)]
    (y : P ⟶ H.obj S.X₃) : Function.Bijective (endpointFiberTransformation a (y := y)) := by
  haveI : IsIso (S.mapNatTrans a).τ₁ := by
    change IsIso (a.app S.X₁)
    infer_instance
  exact (s.map H).fiberRowMap_bijective_of_isIso_first (s.map K) (S.mapNatTrans a) y

end Splitting

end CategoryTheory.ShortComplex
