/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexHomologyReadoutIso

/-!
# Actual original family homology class-point readout

An original point into assembled homology is read through the earned
native homology diagram comparison. Its natural components, zero,
source changes and original row maps remain actual original maps.
No pointwise lifting condition or expected reader isomorphism is given.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uD vD uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} {c : ComplexShape ι}
  {F G : J ⥤ HomologicalComplex D c} {P Q : J ⥤ D} (i : ι)

/-- The actual original family class point is retained through the native readout comparison. -/
theorem ofFunctorClassPoint_readback (q : P ⟶ (ofFunctor F).homology i) :
    (q ≫ (ofFunctorHomologyIso F i).hom) ≫ (ofFunctorHomologyIso F i).inv = q := by
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The original readout reflects zero of an actual assembled class point. -/
theorem ofFunctorClassPoint_zero_iff (q : P ⟶ (ofFunctor F).homology i) :
    q ≫ (ofFunctorHomologyIso F i).hom = 0 ↔ q = 0 := by
  constructor
  · intro h
    apply (cancel_mono (ofFunctorHomologyIso F i).hom).mp
    simpa only [Category.zero_comp] using h
  · intro h
    rw [h, Category.zero_comp]

/-- The actual original class point readout retains each native natural component. -/
theorem ofFunctorClassPoint_app (q : P ⟶ (ofFunctor F).homology i) (j : J) :
    (q ≫ (ofFunctorHomologyIso F i).hom).app j =
      q.app j ≫ (((ofFunctor F).sc i).mapHomologyIso ((evaluation J D).obj j)).inv := rfl

/-- Native component equality detects zero of the actual original readout point. -/
theorem ofFunctorClassPoint_zero_iff_components (q : P ⟶ (ofFunctor F).homology i) :
    q = 0 ↔ ∀ j : J,
      q.app j ≫ (((ofFunctor F).sc i).mapHomologyIso ((evaluation J D).obj j)).inv = 0 := by
  rw [← ofFunctorClassPoint_zero_iff i q]
  constructor
  · intro h j
    exact congrArg (fun f => f.app j) h
  · intro h
    apply NatTrans.ext
    funext j
    exact h j

/-- Original source precomposition retains the actual family class-point readout. -/
theorem ofFunctorClassPoint_precomp
    (s : Q ⟶ P) (q : P ⟶ (ofFunctor F).homology i) :
    (s ≫ q) ≫ (ofFunctorHomologyIso F i).hom =
      s ≫ (q ≫ (ofFunctorHomologyIso F i).hom) := Category.assoc _ _ _

/-- Actual original class-point sums retain the native family readout. -/
theorem ofFunctorClassPoint_add (q r : P ⟶ (ofFunctor F).homology i) :
    (q + r) ≫ (ofFunctorHomologyIso F i).hom =
      q ≫ (ofFunctorHomologyIso F i).hom + r ≫ (ofFunctorHomologyIso F i).hom :=
  Preadditive.add_comp P ((ofFunctor F).homology i) (F ⋙ homologyFunctor D c i)
    q r (ofFunctorHomologyIso F i).hom

/-- Actual original class-point differences retain the same native readout. -/
theorem ofFunctorClassPoint_sub (q r : P ⟶ (ofFunctor F).homology i) :
    (q - r) ≫ (ofFunctorHomologyIso F i).hom =
      q ≫ (ofFunctorHomologyIso F i).hom - r ≫ (ofFunctorHomologyIso F i).hom :=
  Preadditive.sub_comp _ _ _

/-- Original family morphisms commute with the actual class-point readout. -/
theorem ofFunctorClassPoint_row_naturality
    (q : P ⟶ (ofFunctor F).homology i) (a : F ⟶ G) :
    (q ≫ homologyMap (ofFunctorMap a) i) ≫ (ofFunctorHomologyIso G i).hom =
      (q ≫ (ofFunctorHomologyIso F i).hom) ≫
        whiskerRight a (homologyFunctor D c i) := by
  rw [Category.assoc, ofFunctorHomologyIso_hom_naturality]
  rw [Category.assoc]

/-- The native family readout detects zero of the actual original transported class point. -/
theorem ofFunctorClassPoint_row_zero_iff
    (q : P ⟶ (ofFunctor F).homology i) (a : F ⟶ G) :
    q ≫ homologyMap (ofFunctorMap a) i = 0 ↔
      (q ≫ (ofFunctorHomologyIso F i).hom) ≫
        whiskerRight a (homologyFunctor D c i) = 0 := by
  rw [← ofFunctorClassPoint_zero_iff i (q ≫ homologyMap (ofFunctorMap a) i)]
  rw [ofFunctorClassPoint_row_naturality]

/-- The original source/readout square remains an actual square for every family class point. -/
theorem ofFunctorClassPoint_source_row_cube
    (s : Q ⟶ P) (q : P ⟶ (ofFunctor F).homology i) (a : F ⟶ G) :
    ((s ≫ q) ≫ homologyMap (ofFunctorMap a) i) ≫ (ofFunctorHomologyIso G i).hom =
      s ≫ ((q ≫ (ofFunctorHomologyIso F i).hom) ≫
        whiskerRight a (homologyFunctor D c i)) := by
  rw [ofFunctorClassPoint_row_naturality]
  simp only [Category.assoc]

end HomologicalComplex
