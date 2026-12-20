/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.CycleCoefficientKernelComparison

/-!
# Incoming boundaries under the canonical cycle coefficient comparison

The original incoming map to cycles followed by the coefficient comparison
is the mapped complex's incoming map. If the outgoing kernel is preserved,
the inverse cycle isomorphism recovers the original incoming map after applying
the coefficient functor. Both laws use the native cycles inclusions.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace HomologicalComplex

universe uC uD vC vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type*} {c : ComplexShape ι}
  (F : C ⥤ D) [F.Additive] (K : HomologicalComplex C c)

/-- The canonical coefficient comparison retains every native incoming boundary map. -/
@[reassoc]
theorem cycleCoefficientComparison_toCycles (i j : ι) :
    F.map (K.toCycles i j) ≫ cycleCoefficientComparison F K j =
      ((F.mapHomologicalComplex c).obj K).toCycles i j := by
  apply (cancel_mono (((F.mapHomologicalComplex c).obj K).iCycles j)).1
  rw [Category.assoc, cycleCoefficientComparison_iCycles, ← Functor.map_comp,
    HomologicalComplex.toCycles_i, HomologicalComplex.toCycles_i]
  rfl

/-- Preservation of the actual outgoing kernel identifies mapped incoming boundaries. -/
@[reassoc]
theorem cycleCoefficientIso_inv_toCycles (i j : ι)
    [PreservesLimit (parallelPair (K.d j (c.next j)) 0) F] :
    ((F.mapHomologicalComplex c).obj K).toCycles i j ≫
        (cycleCoefficientIso F K j).inv = F.map (K.toCycles i j) := by
  rw [← cycleCoefficientComparison_toCycles, ← cycleCoefficientIso_hom,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

end HomologicalComplex
