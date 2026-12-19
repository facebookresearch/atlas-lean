/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# Original component maps of the additive cone comparison

The native additive comparison sends the image of an actual cochain cone to
the cone of the actual mapped comparison. Its first and second component maps
are the mapped original cone projections. The original first inclusion is also
retained componentwise.

The proofs use the native explicit comparison formula, including the ordered
cone factors. No kernel-preservation, K-injectivity, degree bound or global
replacement assertion is required.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CochainComplex

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasBinaryBiproducts D]

/-- **The original first inclusion is retained by the additive cone comparison.**

**Hypotheses.** Let `C,D` be preadditive with binary biproducts and independent
universes, let `F : C ⥤ D` be additive, and let `g : I ⟶ J` be a cochain map.
Let \(p,q\in\mathbb Z\) satisfy \(p-1=q\), and write \(H=F_*\)
and \(e_g:H(\operatorname{Cone}(g))\cong\operatorname{Cone}(H(g))\)
for the actual native comparison.

Its original first-inclusion equation is
\((e_g)^q\circ F(\mathrm{inl}_g^{p,q})=\mathrm{inl}_{H(g)}^{p,q}\).
The source is the actual mapped term `F.obj (I.X p)`.

Source: derived here. -/
@[reassoc]
theorem additiveConeComparison_inl_component (F : C ⥤ D) [F.Additive]
    {I J : CochainComplex C ℤ} (g : I ⟶ J) (p q : ℤ) (hpq : p + (-1) = q) :
    F.map ((mappingCone.inl g).v p q hpq) ≫
        (mappingCone.mapHomologicalComplexIso g F).hom.f q =
      (mappingCone.inl ((F.mapHomologicalComplex (.up ℤ)).map g)).v p q hpq := by
  have hqp : q + 1 = p := by rw [← hpq]; simp [add_assoc]
  change F.map ((mappingCone.inl g).v p q hpq) ≫
      (mappingCone.mapHomologicalComplexXIso g F q).hom = _
  rw [mappingCone.mapHomologicalComplexXIso_eq g F q p hqp,
    mappingCone.mapHomologicalComplexXIso'_hom]
  simp only [comp_add, Category.assoc, ← F.map_comp_assoc, mappingCone.inl_v_fst_v,
    mappingCone.inl_v_snd_v, Functor.map_id, Functor.map_zero, Category.id_comp,
    zero_comp, add_zero]

/-- **The first cone projection is the actual mapped original projection.**

**Hypotheses.** Let `C,D` be preadditive with binary biproducts, let `F` be
additive, and let `g : I ⟶ J` be an integer-indexed cochain map. Take
\(q,p\in\mathbb Z\) with \(q+1=p\), and let `e_g` be the native cone
comparison from \(H(\operatorname{Cone}(g))\) to \(\operatorname{Cone}(H(g))\).

The exact first-projection equation is
\(\mathrm{fst}_{H(g)}^{q,p}\circ(e_g)^q=F(\mathrm{fst}_g^{q,p})\)
as a morphism into the actual term `F.obj (I.X p)`.

Source: derived here. -/
@[reassoc]
theorem additiveConeComparison_fst_component (F : C ⥤ D) [F.Additive]
    {I J : CochainComplex C ℤ} (g : I ⟶ J) (q p : ℤ) (hqp : q + 1 = p) :
    (mappingCone.mapHomologicalComplexIso g F).hom.f q ≫
        (mappingCone.fst ((F.mapHomologicalComplex (.up ℤ)).map g)).1.v q p hqp =
      F.map ((mappingCone.fst g).1.v q p hqp) := by
  change (mappingCone.mapHomologicalComplexXIso g F q).hom ≫ _ = _
  rw [mappingCone.mapHomologicalComplexXIso_eq g F q p hqp,
    mappingCone.mapHomologicalComplexXIso'_hom]
  simp only [add_comp, Category.assoc, mappingCone.inl_v_fst_v,
    mappingCone.inr_f_fst_v, Category.comp_id, comp_zero, add_zero]

/-- **The second cone projection is the actual mapped original projection.**

**Hypotheses.** Let `C,D` be preadditive with binary biproducts, let `F` be
additive, and let `g : I ⟶ J` be a cochain map. Let `e_g` be the native additive
cone comparison and let \(q\in\mathbb Z\) be any degree.

The exact second-projection equation is
\(\mathrm{snd}_{H(g)}^{q,q}\circ(e_g)^q=F(\mathrm{snd}_g^{q,q})\)
as a morphism into the actual mapped term `F.obj (J.X q)`.

Source: derived here. -/
@[reassoc]
theorem additiveConeComparison_snd_component (F : C ⥤ D) [F.Additive]
    {I J : CochainComplex C ℤ} (g : I ⟶ J) (q : ℤ) :
    (mappingCone.mapHomologicalComplexIso g F).hom.f q ≫
        (mappingCone.snd ((F.mapHomologicalComplex (.up ℤ)).map g)).v q q (add_zero q) =
      F.map ((mappingCone.snd g).v q q (add_zero q)) := by
  change (mappingCone.mapHomologicalComplexXIso g F q).hom ≫ _ = _
  rw [mappingCone.mapHomologicalComplexXIso_eq g F q (q + 1) rfl,
    mappingCone.mapHomologicalComplexXIso'_hom]
  simp only [add_comp, Category.assoc, mappingCone.inl_v_snd_v,
    mappingCone.inr_f_snd_v, comp_zero, Category.comp_id, zero_add]

end CochainComplex
