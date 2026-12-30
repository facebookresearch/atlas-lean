/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.Restriction

/-!
# Restriction after zero extension

For a relation-reflecting embedding of complex shapes, restriction of a
zero-extended complex recovers the original complex. The isomorphism is
natural in the original complex and uses the canonical retained-degree
isomorphisms of the native extension.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ComplexShape.Embedding

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (e : c.Embedding c') [e.IsRelIff]
  (C : Type*) [Category* C] [HasZeroObject C] [HasZeroMorphisms C]

/-- Extending and restricting along the same embedding recovers the original
complex by the canonical isomorphisms at the retained degrees. -/
def extendFunctorCompRestrictionIso :
    e.extendFunctor C ⋙ e.restrictionFunctor C ≅ 𝟭 (HomologicalComplex C c) :=
  NatIso.ofComponents
    (fun K => HomologicalComplex.Hom.isoOfComponents
      (fun i => K.extendXIso e (show e.f i = e.f i from rfl)) (fun i j _ => by
        let eᵢ := K.extendXIso e (show e.f i = e.f i from rfl)
        let eⱼ := K.extendXIso e (show e.f j = e.f j from rfl)
        change eᵢ.hom ≫ K.d i j = (K.extend e).d (e.f i) (e.f j) ≫ eⱼ.hom
        have hd : (K.extend e).d (e.f i) (e.f j) = eᵢ.hom ≫ K.d i j ≫ eⱼ.inv :=
          K.extend_d_eq e rfl rfl
        simp only [hd, Category.assoc, Iso.inv_hom_id, Category.comp_id]))
    (fun {K L} f => by
      apply HomologicalComplex.hom_ext
      intro i
      change (extendMap f e).f (e.f i) ≫ (L.extendXIso e (rfl : e.f i = e.f i)).hom =
        (K.extendXIso e (rfl : e.f i = e.f i)).hom ≫ f.f i
      exact (e.extendFunctorCompEvalIso C (rfl : e.f i = e.f i)).hom.naturality f)

@[simp]
theorem extendFunctorCompRestrictionIso_hom_app_f (K : HomologicalComplex C c) (i : ι) :
    ((e.extendFunctorCompRestrictionIso C).hom.app K).f i =
      (K.extendXIso e (rfl : e.f i = e.f i)).hom :=
  rfl

@[simp]
theorem extendFunctorCompRestrictionIso_inv_app_f (K : HomologicalComplex C c) (i : ι) :
    ((e.extendFunctorCompRestrictionIso C).inv.app K).f i =
      (K.extendXIso e (rfl : e.f i = e.f i)).inv :=
  rfl

end ComplexShape.Embedding
