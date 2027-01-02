/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Vanishing differentials in colimits of complexes

Let F be a diagram of complexes that has a colimit, and suppose evaluation in
degree i preserves it. Then the evaluated cocone is a colimit, so its inclusions
jointly determine a morphism, and each inclusion satisfies the chain-map equation.
This applies in particular when C has all colimits of the diagram's shape, or
when every degreewise diagram of F has a colimit.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe uC vC uJ vJ w

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {ι : Type w} {c : ComplexShape ι}
  {J : Type uJ} [Category.{vJ} J]

/-- A differential vanishing at every stage vanishes in the colimit complex.
It suffices that the diagram has a colimit and that evaluation in degree i
preserves it; the case where C has all colimits of the diagram's shape is a
special case. -/
theorem colimit_d_eq_zero (F : J ⥤ HomologicalComplex C c) (i j : ι)
    [HasColimit F] [PreservesColimit F (eval C c i)]
    (hF : ∀ a, (F.obj a).d i j = 0) : (colimit F).d i j = 0 := by
  let hc := isColimitOfPreserves (HomologicalComplex.eval C c i) (colimit.isColimit F)
  apply hc.hom_ext
  intro a
  change (colimit.ι F a).f i ≫ (colimit F).d i j = (colimit.ι F a).f i ≫ 0
  calc
    _ = (F.obj a).d i j ≫ (colimit.ι F a).f j := (colimit.ι F a).comm i j
    _ = 0 := by rw [hF a, zero_comp]
    _ = _ := (comp_zero).symm

end HomologicalComplex
