/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CokernelComparisonCoefficientNaturality

/-!
# Actual coefficient natural isomorphisms on native cokernel comparisons

For e:F≅G and an original arrow f, native cokernel maps of e.hom/e.inv
are actual inverse maps on coker(Ff),coker(Gf). Their native comparison squares
retain actual original cokernel projections and coefficient maps. This constructs
transport from the original coefficient isomorphism rather than assuming a
cokernel model or expected comparison-isomorphism result.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  (e : F ≅ G) {X Y : C} (f : X ⟶ Y) [HasCokernel f]
  [HasCokernel (F.map f)] [HasCokernel (G.map f)]

/-- **An actual coefficient NatIso induces an isomorphism of native image cokernel objects.**
For e and f, native cokernel.mapIso uses the actual original endpoint
isomorphisms e(X),e(Y) and the original naturality square. Its hom/inv
are the same native cokernel maps, retaining actual coker(Ff),coker(Gf)
without an expected quotient or comparison model supplied as a premise.

Source: derived here.
-/
def coefficientCokernelNatIso : cokernel (F.map f) ≅ cokernel (G.map f) :=
  cokernel.mapIso (F.map f) (G.map f) (e.app X) (e.app Y) (e.hom.naturality f)

/-- **The actual coefficient cokernel isomorphism intertwines native comparison arrows.**
For e,f, the original cokernel isomorphism hom followed by κG equals
κF followed by original e at coker(f). This is the native coefficient
naturality square with an earned invertible source map, not an expected
comparison-isomorphism or coefficient exactness result premise.

Source: derived here.
-/
theorem coefficientCokernelNatIso_comparison_hom :
    (coefficientCokernelNatIso e f).hom ≫ cokernelComparison f G =
      cokernelComparison f F ≫ e.hom.app (cokernel f) :=
  (cokernelComparison_natTrans F G e.hom f).symm

/-- **The actual inverse coefficient cokernel isomorphism retains the reverse comparison square.**
For e,f, native inverse cokernel.map followed by κF equals κG followed
by original e.inv at coker(f). Its direction and original objects are
unchanged; no desired comparison inverse or quotient normalization outcome
is supplied as data.

Source: derived here.
-/
theorem coefficientCokernelNatIso_comparison_inv :
    (coefficientCokernelNatIso e f).inv ≫ cokernelComparison f F =
      cokernelComparison f G ≫ e.inv.app (cokernel f) :=
  (cokernelComparison_natTrans G F e.inv f).symm

end CategoryTheory.Limits.WeightedKernel
