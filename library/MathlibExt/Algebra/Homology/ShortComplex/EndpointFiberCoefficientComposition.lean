/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.EndpointFiberCoefficients
public import MathlibExt.Algebra.Homology.ShortComplex.EndpointFiberAffineRows
public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingSourceDefectComposition

/-!
# Coefficient composition and affine section defects

For additive functors `H : C ⥤ D`, `K : D ⥤ E`, applying the two
coefficients to a lift agrees with applying `H ⋙ K`. The same equality
holds for translations and lift differences. Mapping a row and its
splittings maps its section defect; the affine-coordinate formula
therefore commutes with additive coefficient change.

All category and Hom universes are independent. The notation `⋆` is
diagrammatic composition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD uE vE

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  {S T : ShortComplex C} {P : C}
  (H : C ⥤ D) [H.Additive] (K : D ⥤ E) [K.Additive]

/-- Composed coefficients give the same middle map as successive coefficients.

\(((H\circ K)_*(x))_{\rm mid}=(K_*(H_*(x)))_{\rm mid}\).

Source: derived here. -/
theorem endpointFiberMap_comp_val {y : P ⟶ S.X₃} (x : S.endpointFiber y) :
    (endpointFiberMap (H ⋙ K) x).val =
      (endpointFiberMap K (endpointFiberMap H x)).val := rfl

/-- The identity coefficient preserves the middle map of a lift.

\(((1_C)_*(x))_{\rm mid}=x_{\rm mid}\).

Source: derived here. -/
theorem endpointFiberMap_id_val {y : P ⟶ S.X₃} (x : S.endpointFiber y) :
    (endpointFiberMap (𝟭 C) x).val = x.val := rfl

namespace Splitting

variable (s : S.Splitting) (t : T.Splitting)

/-- Coefficients map the affine first-coordinate expression term by term.

\(H(a\star\phi_1+y\star b_{s,t}(\phi))
=H(a)\star H(\phi_1)+H(y)\star b_{H(s),H(t)}(H(\phi))\).

Source: derived here. -/
theorem fiberAffineCoordinate_map (φ : S ⟶ T) (a : P ⟶ S.X₁) (y : P ⟶ S.X₃) :
    H.map (a ≫ φ.τ₁ + y ≫ s.sourceDefect t φ) =
      H.map a ≫ H.map φ.τ₁ + H.map y ≫
        (s.map H).sourceDefect (t.map H) (H.mapShortComplex.map φ) := by
  rw [H.map_add, H.map_comp, H.map_comp, ← map_sourceDefect]

end Splitting

end CategoryTheory.ShortComplex
