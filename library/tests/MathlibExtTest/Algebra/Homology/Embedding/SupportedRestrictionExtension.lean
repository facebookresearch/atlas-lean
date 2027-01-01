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

import MathlibExt.Algebra.Homology.Embedding.SupportedRestrictionExtension

/-!
# Tests for supported restriction and extension

The tests are generic over a category with zero objects and zero morphisms.
They intentionally assume no abelian or homology structure.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

universe w₁ w₂ v u

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.SupportedRestrictionExtensionTests

variable {I : Type w₁} {J : Type w₂}
variable {c : ComplexShape I} {d : ComplexShape J}
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasZeroObject C]
variable (e : c.Embedding d) [e.IsRelIff]
variable (K : HomologicalComplex C d) [K.IsStrictlySupported e]

example : K.stupidTrunc e ≅ K :=
  K.restrictExtendIsoOfIsStrictlySupported e

example {i : I} {j : J} (h : e.f i = j) :
    (K.restrictExtendIsoOfIsStrictlySupported e).hom.f j =
      (K.stupidTruncXIso e h).hom :=
  K.restrictExtendIsoOfIsStrictlySupported_hom_f e h

example {i : I} {j : J} (h : e.f i = j) :
    (K.restrictExtendIsoOfIsStrictlySupported e).inv.f j =
      (K.stupidTruncXIso e h).inv :=
  K.restrictExtendIsoOfIsStrictlySupported_inv_f e h

example (j : J) (hj : ∀ i, e.f i ≠ j) :
    (K.restrictExtendIsoOfIsStrictlySupported e).hom.f j =
      (K.isZero_stupidTrunc_X e j hj).to_ (K.X j) :=
  K.restrictExtendIsoOfIsStrictlySupported_hom_f_of_notMem e j hj

example (j : J) (hj : ∀ i, e.f i ≠ j) :
    (K.restrictExtendIsoOfIsStrictlySupported e).inv.f j =
      (K.isZero_X_of_isStrictlySupported e j hj).to_ ((K.stupidTrunc e).X j) :=
  K.restrictExtendIsoOfIsStrictlySupported_inv_f_of_notMem e j hj

example {L : HomologicalComplex C d} [L.IsStrictlySupported e]
    (φ : K ⟶ L) :
    stupidTruncMap φ e ≫ (L.restrictExtendIsoOfIsStrictlySupported e).hom =
      (K.restrictExtendIsoOfIsStrictlySupported e).hom ≫ φ :=
  restrictExtendIsoOfIsStrictlySupported_hom_naturality e φ

example {L : HomologicalComplex C d} [L.IsStrictlySupported e]
    (φ : K ⟶ L) :
    φ ≫ (L.restrictExtendIsoOfIsStrictlySupported e).inv =
      (K.restrictExtendIsoOfIsStrictlySupported e).inv ≫ stupidTruncMap φ e :=
  restrictExtendIsoOfIsStrictlySupported_inv_naturality e φ

#print axioms HomologicalComplex.restrictExtendIsoOfIsStrictlySupported
#print axioms HomologicalComplex.restrictExtendIsoOfIsStrictlySupported_hom_f
#print axioms HomologicalComplex.restrictExtendIsoOfIsStrictlySupported_inv_f
#print axioms HomologicalComplex.restrictExtendIsoOfIsStrictlySupported_hom_naturality
#print axioms HomologicalComplex.restrictExtendIsoOfIsStrictlySupported_inv_naturality

end HomologicalComplex.SupportedRestrictionExtensionTests
