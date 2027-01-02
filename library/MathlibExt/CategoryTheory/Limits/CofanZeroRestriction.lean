/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.Tactic

/-! An actual coproduct cofan restricts across zero objects outside its support. -/

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {I : Type} {Y : I → C} (S : Set I) (X : S → C)
variable (e : ∀ i : S, X i ≅ Y i.val) (t : Cofan Y)

noncomputable def zeroRestrictionCofan : Cofan X :=
  Cofan.mk t.pt (fun i => (e i).hom ≫ t.inj i.val)

noncomputable def zeroRestrictionExtension (s : Cofan X) : Cofan Y := by
  classical
  exact Cofan.mk s.pt (fun i => if hi : i ∈ S then
    (e ⟨i, hi⟩).inv ≫ s.inj ⟨i, hi⟩ else 0)

noncomputable def zeroRestrictionDesc (ht : IsColimit t) (s : Cofan X) : t.pt ⟶ s.pt :=
  ht.desc (zeroRestrictionExtension S X e s)

@[reassoc] lemma zeroRestrictionDesc_fac (ht : IsColimit t) (s : Cofan X) (i : S) :
    ((e i).hom ≫ t.inj i.val) ≫ zeroRestrictionDesc S X e t ht s = s.inj i := by
  classical
  have h : t.inj i.val ≫ zeroRestrictionDesc S X e t ht s =
      (e i).inv ≫ s.inj i := by
    have hfac := ht.fac (zeroRestrictionExtension S X e s) ⟨i.val⟩
    change t.inj i.val ≫ zeroRestrictionDesc S X e t ht s =
      (if hi : i.val ∈ S then (e ⟨i.val, hi⟩).inv ≫ s.inj ⟨i.val, hi⟩ else 0) at hfac
    simpa only [dite_eq_left i.property] using hfac
  rw [Category.assoc, h, ← Category.assoc, (e i).hom_inv_id, Category.id_comp]

lemma zeroRestrictionDesc_unique (ht : IsColimit t)
    (hzero : ∀ i : I, i ∉ S → IsZero (Y i)) (s : Cofan X)
    (f : t.pt ⟶ s.pt)
    (hf : ∀ i : S, ((e i).hom ≫ t.inj i.val) ≫ f = s.inj i) :
    f = zeroRestrictionDesc S X e t ht s := by
  classical
  apply ht.hom_ext
  intro i
  change t.inj i.as ≫ f = t.inj i.as ≫ zeroRestrictionDesc S X e t ht s
  by_cases hi : i.as ∈ S
  · apply (cancel_epi (e ⟨i.as, hi⟩).hom).1
    have h : ((e ⟨i.as, hi⟩).hom ≫ t.inj i.as) ≫ f =
        ((e ⟨i.as, hi⟩).hom ≫ t.inj i.as) ≫ zeroRestrictionDesc S X e t ht s :=
      (hf ⟨i.as, hi⟩).trans (zeroRestrictionDesc_fac S X e t ht s ⟨i.as, hi⟩).symm
    simpa only [Category.assoc] using h
  · exact (hzero i.as hi).eq_of_src _ _

noncomputable def zeroRestrictionCofanIsColimit (ht : IsColimit t)
    (hzero : ∀ i : I, i ∉ S → IsZero (Y i)) :
    IsColimit (zeroRestrictionCofan S X e t) :=
  Cofan.IsColimit.mk _ (zeroRestrictionDesc S X e t ht)
    (zeroRestrictionDesc_fac S X e t ht)
    (zeroRestrictionDesc_unique S X e t ht hzero)

end CategoryTheory.Limits
