/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitCycleRowsGoodTruncationSourceHomology
public import MathlibExt.Algebra.Homology.CanonicalSplitCycleRows

/-!
# Native normalization of the existing canonical split rows

The existing canonical constructor uses the original native cycles,
homology, cycle inclusion and homology projection. The earned structural
cycles chart is therefore the identity by cancellation with iCycles, and
the earned structural homology chart is the identity by cancellation with
homologyπ. This specializes the generic original-source comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex₂

namespace HomologicalComplex

universe u v w u' v'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} (K : HomologicalComplex C c)
  (e : ι ≃ ι) (he : ∀ i j, c.Rel i j ↔ e i = j)
  (hH : ∀ i, Projective (K.homology i))
  (hB : ∀ i, Projective (kernel (K.homologyπ i)))

/-- The existing canonical structural cycles chart is the actual native identity. -/
lemma canonicalSplitCycleRows_nativeCyclesIso (i : ι) :
    ((K.canonicalSplitCycleRows e he hH hB).nativeCyclesIso i) = Iso.refl (K.cycles i) := by
  apply Iso.ext
  apply (cancel_mono (K.iCycles i)).1
  rw [SplitCycleRows.nativeCyclesIso_hom_iCycles]
  simp only [canonicalSplitCycleRows, Iso.refl_hom, Category.id_comp]

/-- The existing canonical structural homology chart is the actual native identity. -/
lemma canonicalSplitCycleRows_structuralHomologyIso (i : ι) :
    ((K.canonicalSplitCycleRows e he hH hB).structuralHomologyIso i) =
      Iso.refl (K.homology i) := by
  apply Iso.ext
  apply (cancel_epi (K.homologyπ i)).1
  rw [SplitCycleRows.homologyπ_structuralHomologyIso,
    K.canonicalSplitCycleRows_nativeCyclesIso e he hH hB i]
  simp only [canonicalSplitCycleRows, Iso.refl_inv, Category.id_comp, Category.comp_id]

end HomologicalComplex

namespace HomologicalComplex

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (K : ChainComplex Cᵒᵖ ℤ) (e : ℤ ≃ ℤ)
  (he : ∀ i j, (ComplexShape.down ℤ).Rel i j ↔ e i = j)
  (hH : ∀ i, Projective (K.homology i))
  (hB : ∀ i, Projective (kernel (K.homologyπ i)))
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- The actual canonical row uses the original native Hπ inverse in its lowest-degree comparison. -/
@[reassoc]
lemma canonicalSplitCycleRows_goodTrunc_lowest_original_source (n : ℤ) :
    homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (K.unop.πTruncGE n)) n ≫
      (F.lowestDegreeHomologyIso (rowGoodTruncGE K n).unop n).hom ≫
        F.map (asIso (homologyMap (K.unop.πTruncGE n) n)).inv ≫
          F.map (HomologicalComplex.homologyUnop K n).hom =
      (HomologicalComplex.homologyUnop
        ((F.op.mapHomologicalComplex (ComplexShape.down ℤ)).obj K) n).hom ≫
          ((K.canonicalSplitCycleRows e he hH hB).mapHomologyIso F.op n).inv.unop := by
  let R := K.canonicalSplitCycleRows e he hH hB
  have h := R.goodTrunc_lowestDegree_original_source_characteristic n F
  rw [K.canonicalSplitCycleRows_structuralHomologyIso e he hH hB n] at h
  simpa only [SplitCycleRows.goodTruncUnopProjectionHomologyIso,
    SplitCycleRows.unopMapHomologyIso, Iso.trans_hom, Iso.symm_hom, Iso.unop_hom,
    Iso.refl_inv, unop_id, F.map_id, Category.comp_id] using h

end HomologicalComplex
