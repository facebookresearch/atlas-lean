/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.ProductCokernelComparisonDefectIso

/-!
# Actual source-square maps on native cokernel-comparison defects

For original f,g and a square f;q=p;g, native comparison naturality gives
an actual square between κF(f),κF(g) in their opposite cokernel-comparison
direction. Native cokernel.map therefore acts on comparison defects and retains
the original source and coefficient maps. Its projection characteristic is earned
from native universal properties, not an expected defect object or outcome field.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

attribute [local instance] prod_fst_preservesZero prod_snd_preservesZero

universe uA vA uC vC uD vD

variable {A : Type uA} [Category.{vA} A] [HasZeroMorphisms A]
  {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  [HasZeroMorphisms (C × D)]
  (F : A ⥤ C × D) [F.PreservesZeroMorphisms]
  {X Y X' Y' : A} (f : X ⟶ Y) (g : X' ⟶ Y')
  (p : X ⟶ X') (q : Y ⟶ Y') (hpq : f ≫ q = p ≫ g)
  [HasCokernel f] [HasCokernel g]
  [HasCokernel (F.map f)] [HasCokernel (F.map g)]
  [HasCokernel (F.map f).1] [HasCokernel (F.map f).2]
  [HasCokernel (F.map g).1] [HasCokernel (F.map g).2]
  [HasCokernel (cokernelComparison f F)] [HasCokernel (cokernelComparison g F)]

/-- **Original source squares give an actual native cokernel-defect map.**
For f,g,p,q, original native cokernelComparison naturality says
cokernel input map;κg=κf;F(original cokernel map). This actual square supplies
native cokernel.map on cokerκf→cokerκg with unchanged original objects,
without an expected comparison defect model or preservation premise.

Source: derived here.
-/
def cokernelComparisonDefectMap : cokernel (cokernelComparison f F) ⟶
    cokernel (cokernelComparison g F) :=
  cokernel.map (cokernelComparison f F) (cokernelComparison g F)
    (cokernel.map (F.map f) (F.map g) (F.map p) (F.map q)
      (by rw [← F.map_comp, hpq, F.map_comp]))
    (F.map (cokernel.map f g p q hpq))
    (cokernel_map_comp_cokernelComparison f F g p q hpq).symm

/-- **The actual native cokernel defect map has its original projection characteristic.**
For the earned cokernelComparisonDefectMap, original πκf followed by the map
is F of the original source cokernel map followed by πκg. This is native
cokernel descent factorization on actual original objects; no expected defect
reader or coefficient comparison-model equation is supplied as a hypothesis.

Source: derived here.
-/
theorem cokernelComparisonDefectMap_π :
    cokernel.π (cokernelComparison f F) ≫ cokernelComparisonDefectMap F f g p q hpq =
      F.map (cokernel.map f g p q hpq) ≫ cokernel.π (cokernelComparison g F) :=
  cokernel.π_desc _ _ _

end CategoryTheory.Limits
