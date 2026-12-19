/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.EndpointFiberAffineRows
public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingSourceDefectComposition

/-!
# Composition of affine endpoint-fiber row maps

For splittings `s`, `t`, `u` and row maps `φ : S ⟶ T`, `ψ : T ⟶ U`,
the section defect of the composite is the first-component image of
the first defect plus the last-component image of the second defect.
Consequently the affine coordinates of the composite agree with
successive affine coordinate transport. Identity and splitting-change
laws are special cases of the same section-difference calculation.

The formulas use diagrammatic composition `⋆`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {S T U : ShortComplex C} (s : S.Splitting) (t : T.Splitting) (u : U.Splitting)

/-- Affine coordinate transport composes with the defect cocycle.

\((a\star\phi_1+y\star b_{s,t}(\phi))\star\psi_1
+(y\star\phi_3)\star b_{t,u}(\psi)
=a\star(\phi_1\star\psi_1)+y\star b_{s,u}(\phi\star\psi)\).

Source: derived here. -/
theorem fiberAffineCoordinates_comp {P : C} (a : P ⟶ S.X₁) (y : P ⟶ S.X₃)
    (φ : S ⟶ T) (ψ : T ⟶ U) :
    (a ≫ φ.τ₁ + y ≫ s.sourceDefect t φ) ≫ ψ.τ₁ +
        (y ≫ φ.τ₃) ≫ t.sourceDefect u ψ =
      a ≫ (φ.τ₁ ≫ ψ.τ₁) + y ≫ s.sourceDefect u (φ ≫ ψ) := by
  rw [sourceDefect_comp, Preadditive.add_comp, Preadditive.comp_add]
  simp only [Category.assoc, add_assoc]

end CategoryTheory.ShortComplex.Splitting
