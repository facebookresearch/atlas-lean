/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.GoodCochainTruncationComparison

/-!
# The native single-object homology characteristic

The derived single homology isomorphism is defined through localization
of the cochain single object and its native homology factorization. Its
naturality computes the single comparison on the original source homology
chart. These are actual defining maps, not an assumed comparison square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace DerivedCategory.Plus

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The native derived single normalization is its cochain homology factorization. -/
lemma singleFunctorCompHomologyFunctorIso_cochain (n : ℤ) (M : C) :
    (singleFunctorCompHomologyFunctorIso (C := C) n).hom.app M =
      (DerivedCategory.homologyFunctorFactors C n).hom.app
          ((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj M) ≫
        (HomologicalComplex.homologyFunctorSingleIso C (ComplexShape.up ℤ) n).hom.app M := by
  simp [singleFunctorCompHomologyFunctorIso,
    DerivedCategory.singleFunctorCompHomologyFunctorIso,
    DerivedCategory.singleFunctorsPostcompQIso]

/-- The computed single comparison has the exact native cochain-derived homology characteristic. -/
lemma cochainSingleDerivedHomologyIso_homology (K : CochainComplex.Plus C) (n : ℤ) :
    (homologyFunctor C n).map (cochainSingleDerivedHomologyIso K n).hom =
      (DerivedCategory.homologyFunctorFactors C n).hom.app
          ((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (K.obj.homology n)) ≫
        (HomologicalComplex.homologyFunctorSingleIso C (ComplexShape.up ℤ) n).hom.app
          (K.obj.homology n) ≫
        (DerivedCategory.homologyFunctorFactors C n).inv.app K.obj ≫
        (singleFunctorCompHomologyFunctorIso (C := C) n).inv.app
          ((homologyFunctor C n).obj (Q.obj K)) := by
  let d := (DerivedCategory.homologyFunctorFactors C n).symm.app K.obj
  let η := singleFunctorCompHomologyFunctorIso (C := C) n
  let e := η.app ((homologyFunctor C n).obj (Q.obj K))
  have h : (homologyFunctor C n).map (cochainSingleDerivedHomologyIso K n).hom ≫ e.hom =
      η.hom.app (K.obj.homology n) ≫ d.hom := η.hom.naturality d.hom
  calc
    _ = ((homologyFunctor C n).map (cochainSingleDerivedHomologyIso K n).hom ≫
        e.hom) ≫ e.inv := by rw [Category.assoc, e.hom_inv_id, Category.comp_id]
    _ = (η.hom.app (K.obj.homology n) ≫ d.hom) ≫ e.inv := by rw [h]
    _ = _ := by
      rw [singleFunctorCompHomologyFunctorIso_cochain]
      simp only [Category.assoc]

end DerivedCategory.Plus
