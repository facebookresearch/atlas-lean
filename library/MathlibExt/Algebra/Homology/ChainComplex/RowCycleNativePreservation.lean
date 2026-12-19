/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.CycleCoefficientKernelComparison
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Native short-complex preservation and row cycles

The coefficient-cycle comparison agrees with the inverse of the native
short-complex cycle isomorphism whenever the local left homology data are
preserved. This identifies the actual forward map and gives a native sufficient
condition without assuming a comparison outcome or a global exactness property.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

universe u₁ u₂ v₁ v₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable {ι : Type*} {c : ComplexShape ι}
variable (F : C ⥤ D) [F.Additive] (K : HomologicalComplex C c) (i : ι)

/-- Mapping a complex and taking its native short complex gives the same short complex.

Both constructions have objects \(F(K_{\rm prev}),F(K_i),F(K_{\rm next})\)
and the two mapped original differentials. -/
theorem mapped_sc_eq :
    ((F.mapHomologicalComplex c).obj K).sc i = (K.sc i).map F := rfl

variable [F.PreservesLeftHomologyOf (K.sc i)]

/-- The inverse native short-complex cycle isomorphism has the coefficient characteristic.

It satisfies \(\gamma^{-1}\iota_{FK}=F(\iota_K)\), in the same direction
as the coefficient comparison from original cycles to mapped cycles. -/
@[reassoc]
theorem nativeMapCyclesIso_inv_iCycles :
    ((K.sc i).mapCyclesIso F).inv ≫
      ((F.mapHomologicalComplex c).obj K).iCycles i = F.map (K.iCycles i) := by
  have h := (K.sc i).mapCyclesIso_hom_iCycles F
  have h' := congrArg (fun f => ((K.sc i).mapCyclesIso F).inv ≫ f) h
  simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using h'.symm

/-- The native inverse cycle isomorphism is exactly the coefficient comparison.

No replacement map is introduced: uniqueness of the mapped cycle inclusion
identifies \(\gamma^{-1}=\kappa_i\). -/
theorem cycleCoefficientComparison_eq_native_mapCyclesIso_inv :
    cycleCoefficientComparison F K i = ((K.sc i).mapCyclesIso F).inv := by
  apply (cancel_mono (((F.mapHomologicalComplex c).obj K).iCycles i)).1
  rw [cycleCoefficientComparison_iCycles, nativeMapCyclesIso_inv_iCycles]

/-- Local native left-homology preservation makes the actual coefficient comparison invertible.

The instance is derived from the already-defined native cycle isomorphism,
without assuming invertibility of the desired comparison. -/
theorem cycleCoefficientComparison_isIso_of_preservesLeftHomology :
    IsIso (cycleCoefficientComparison F K i) := by
  rw [cycleCoefficientComparison_eq_native_mapCyclesIso_inv]
  infer_instance

end HomologicalComplex
