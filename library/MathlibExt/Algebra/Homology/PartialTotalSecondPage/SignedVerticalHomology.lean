/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.Algebra.Homology.ComplexShapeSigns
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.CategoryTheory.Linear.Basic
public import MathlibExt.Algebra.Homology.VerticalHomologyComplex

/-!
# Signed vertical homology in the first quadrant

Fix a vertical degree q in a first-quadrant chain bicomplex. The signed horizontal complex of
vertical homology has differential scaled by (-1)^q. The normalization to ordinary vertical
homology scales the degree-p term by (-1)^(p*q).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

variable (B : HomologicalComplex₂ C (ComplexShape.down ℕ)
  (ComplexShape.down ℕ))

/-- Vertical homology with horizontal sign `ε(q)`.

For fixed natural `q`, this horizontal chain complex has term `H_q(B.X p)` in degree `p` and
differential `ε(q) • H_q(B.d p p')`, where `ε(q) = (ComplexShape.down ℕ).ε q = (-1 : ℤˣ)^q`.
The sign acts on morphisms in the preadditive structure of the abelian category. -/
noncomputable def partialTotalSignedVerticalHomologyComplex (q : ℕ) :
    ChainComplex C ℕ where
  X p := (B.verticalHomologyComplex q).X p
  d p p' := (ComplexShape.down ℕ).ε q •
    (B.verticalHomologyComplex q).d p p'
  shape p p' h := by
    rw [HomologicalComplex.shape _ _ _ h, smul_zero]
  d_comp_d' p p' p'' hp hp' := by
    simp only [Linear.units_smul_comp, Linear.comp_units_smul,
      HomologicalComplex.d_comp_d, smul_zero]

/-- Terms of the signed vertical-homology complex.

The degree-`p` object of `B.partialTotalSignedVerticalHomologyComplex q` is `H_q(B.X p)`. -/
@[simp]
theorem signedVerticalHomologyComplex_X (p q : ℕ) :
    (B.partialTotalSignedVerticalHomologyComplex q).X p = (B.X p).homology q :=
  rfl

/-- Differential of the signed vertical-homology complex.

For natural `p`, `p'`, and `q`, the differential from degree `p` to `p'` is `ε(q) •
HomologicalComplex.homologyMap (B.d p p') q`, with `ε(q) = (-1 : ℤˣ)^q`. -/
@[simp]
theorem signedVerticalHomologyComplex_d (p p' q : ℕ) :
    (B.partialTotalSignedVerticalHomologyComplex q).d p p' =
      (ComplexShape.down ℕ).ε q •
        HomologicalComplex.homologyMap (B.d p p') q :=
  rfl

/-- Removing the constant horizontal sign `ε(q)`.

The signed vertical-homology complex at `q` is isomorphic to the ordinary horizontal complex
`B.verticalHomologyComplex q`. Its component in horizontal degree `p` multiplies by `ε(q)^p =
(-1 : ℤˣ)^(q*p)`. -/
noncomputable def signedVerticalHomologyIso (q : ℕ) :
    B.partialTotalSignedVerticalHomologyComplex q ≅ B.verticalHomologyComplex q :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => ((ComplexShape.down ℕ).ε q) ^ p • Iso.refl _)
    (fun i j hij => by
      change j + 1 = i at hij
      subst i
      change
        (((ComplexShape.down ℕ).ε q) ^ (j + 1) • 𝟙 _) ≫
            (B.verticalHomologyComplex q).d (j + 1) j =
          ((ComplexShape.down ℕ).ε q •
              (B.verticalHomologyComplex q).d (j + 1) j) ≫
            (((ComplexShape.down ℕ).ε q) ^ j • 𝟙 _)
      simp only [Linear.units_smul_comp, Linear.comp_units_smul,
        Category.id_comp, Category.comp_id, smul_smul, pow_succ])

/-- Forward component of the horizontal sign-removal isomorphism.

In horizontal degree `p`, the forward component of `B.signedVerticalHomologyIso q` is `ε(q)^p
• 𝟙 (H_q(B.X p))`. -/
@[simp]
theorem signedVerticalHomologyIso_hom_f (p q : ℕ) :
    (B.signedVerticalHomologyIso q).hom.f p =
      ((ComplexShape.down ℕ).ε q) ^ p •
        𝟙 ((B.X p).homology q) := by
  rfl

/-- Inverse component of the horizontal sign-removal isomorphism.

In horizontal degree `p`, the inverse component of `B.signedVerticalHomologyIso q` is
`(ε(q)^p)⁻¹ • 𝟙 (H_q(B.X p))`. -/
@[simp]
theorem signedVerticalHomologyIso_inv_f (p q : ℕ) :
    (B.signedVerticalHomologyIso q).inv.f p =
      (((ComplexShape.down ℕ).ε q) ^ p)⁻¹ •
        𝟙 ((B.X p).homology q) := by
  rfl

end HomologicalComplex₂

end
