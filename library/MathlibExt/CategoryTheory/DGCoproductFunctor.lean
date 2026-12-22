/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGMoritaCospanModels

/-!
# Combining DG functors on a disjoint coproduct

On each summand we invert the inclusion on Hom complexes. For any mixed triple
of objects, at least one of the two factors in the source of composition is zero.

Source: `MathlibExt.CategoryTheory.DGMoritaCospanModels`, structures `DGCoproductModel`
and `CoproductFunctorModel` (the specification). The construction is derived here.
-/

open CategoryTheory Limits MonoidalCategory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGMoritaCospanModels

universe u

variable {k : Type u} [Field k] {A B C X : DGCat k}

/-- Transfer the Hom maps to a fully faithful image with prescribed object function `t`.
The last equation records the transport needed for equality of enriched functors. -/
private theorem mapsOnImage (i : A ⟶ C) (hi : ∀ a b, IsIso (i.map a b)) (f : A ⟶ X)
    (t : A → X) (ht : ∀ a, t a = f.obj a) :
    ∃ m : ∀ a b : A, dgHomComplex k (i.obj a) (i.obj b) ⟶ dgHomComplex k (t a) (t b),
      (∀ a, eId (Cochains k) (i.obj a) ≫ m a a = eId (Cochains k) (t a)) ∧
      (∀ a b c, eComp (Cochains k) (i.obj a) (i.obj b) (i.obj c) ≫ m a c =
        (m a b ⊗ₘ m b c) ≫ eComp (Cochains k) (t a) (t b) (t c)) ∧
      ∀ a b, (i.map a b ≫ m a b) ≫ eqToHom (by rw [ht, ht]) = f.map a b := by
  have h : t = f.obj := funext ht
  subst t
  let _ := hi
  refine ⟨fun a b => inv (i.map a b) ≫ f.map a b, ?_, ?_, ?_⟩
  · intro a
    rw [← i.map_id, Category.assoc, IsIso.hom_inv_id_assoc, f.map_id]
  · intro a b c
    rw [← cancel_epi (i.map a b ⊗ₘ i.map b c), ← Category.assoc, ← i.map_comp,
      Category.assoc, IsIso.hom_inv_id_assoc, f.map_comp, tensorHom_comp_tensorHom_assoc,
      IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc]
  · intro a b
    simp

private theorem tensorZero {U V : Cochains k} (h : IsZero U ∨ IsZero V) : IsZero (U ⊗ V) := by
  rw [IsZero.iff_id_eq_zero, ← id_tensorHom_id]
  rcases h with h | h
  · rw [h.eq_of_src (𝟙 U) 0]
    exact HomologicalComplex.zero_tensorHom (𝟙 V)
  · rw [h.eq_of_src (𝟙 V) 0]
    exact HomologicalComplex.tensorHom_zero (𝟙 U)

private theorem combinedFunctor (P : DGCoproductModel A B) (f : A ⟶ X) (g : B ⟶ X) :
    Nonempty (CoproductFunctorModel P f g) := by
  let t : P.category → X := fun x => Sum.elim f.obj g.obj (P.objects x)
  have hl (a : A) : t (P.inl.obj a) = f.obj a := by simp [t, P.inl_object]
  have hr (b : B) : t (P.inr.obj b) = g.obj b := by simp [t, P.inr_object]
  obtain ⟨l, lid, lcomp, leq⟩ := mapsOnImage P.inl P.inl_fullyFaithful f _ hl
  obtain ⟨r, rid, rcomp, req⟩ := mapsOnImage P.inr P.inr_fullyFaithful g _ hr
  -- Use an equivalence whose forward map computes on either constructor.
  have left : Function.LeftInverse P.objects (Sum.elim P.inl.obj P.inr.obj) := by
    rintro (a | b)
    · exact P.inl_object a
    · exact P.inr_object b
  let e : A ⊕ B ≃ P.category :=
    ⟨Sum.elim P.inl.obj P.inr.obj, P.objects, left, fun x => P.objects.injective (left _)⟩
  let M (x y : P.category) := dgHomComplex k x y ⟶ dgHomComplex k (t x) (t y)
  let blocks : ∀ x y : A ⊕ B, M (e x) (e y)
    | .inl a, .inl b => l a b
    | .inr a, .inr b => r a b
    | .inl _, .inr _ => 0
    | .inr _, .inl _ => 0
  let m := Equiv.piCongrLeft (fun x => ∀ y, M x y) e fun x =>
    Equiv.piCongrLeft (M (e x)) e (blocks x)
  have mb (x y) : m (e x) (e y) = blocks x y := by
    simp only [m, Equiv.piCongrLeft_apply_apply]
  have ml (a b : A) : m (P.inl.obj a) (P.inl.obj b) = l a b := mb (.inl a) (.inl b)
  have mr (a b : B) : m (P.inr.obj a) (P.inr.obj b) = r a b := mb (.inr a) (.inr b)
  have cover (x : P.category) : (∃ a, P.inl.obj a = x) ∨ ∃ b, P.inr.obj b = x := by
    obtain ⟨a | b, rfl⟩ := e.surjective x
    · exact .inl ⟨a, rfl⟩
    · exact .inr ⟨b, rfl⟩
  let F : P.category ⟶ X := {
    obj := t
    map := m
    map_id := by
      intro x
      rcases cover x with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · rw [ml, lid]
      · rw [mr, rid]
    map_comp := by
      intro x y z
      rcases cover x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases cover y with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
        rcases cover z with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · simp only [ml, lcomp]
      · exact (tensorZero (.inr (P.cross_zero b c).1)).eq_of_src _ _
      · exact (tensorZero (.inl (P.cross_zero a b).1)).eq_of_src _ _
      · exact (tensorZero (.inl (P.cross_zero a b).1)).eq_of_src _ _
      · exact (tensorZero (.inl (P.cross_zero b a).2)).eq_of_src _ _
      · exact (tensorZero (.inl (P.cross_zero b a).2)).eq_of_src _ _
      · exact (tensorZero (.inr (P.cross_zero c b).2)).eq_of_src _ _
      · simp only [mr, rcomp] }
  refine ⟨F, EnrichedFunctor.ext (Cochains k) hl ?_, EnrichedFunctor.ext (Cochains k) hr ?_⟩
  · intro a b
    have h := leq a b
    rw [← ml] at h
    exact h
  · intro a b
    have h := req a b
    rw [← mr] at h
    exact h

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

/-- The combined DG functor is fixed on both actual coproduct inclusions. -/
@[nolint defsWithUnderscore]
public noncomputable def dg_category_coproduct_functor (k : Type u) [Field k] (A B X : DGCat k)
    (P : DGCoproductModel A B) (f : A ⟶ X) (g : B ⟶ X) : CoproductFunctorModel P f g :=
  Classical.choice (combinedFunctor P f g)

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
