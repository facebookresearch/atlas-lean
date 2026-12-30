/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# Left Kan extensions of presheaves of sets along fibrations in groupoids

A functor `T : C ⥤ D` is a *fibration in groupoids up to isomorphism*
(`CategoryTheory.Functor.IsGroupoidFibration`) if every arrow `P ⟶ T.obj U` lifts to an arrow
`V ⟶ U` of `C`, up to an isomorphism `T.obj V ≅ P`, and if for two arrows `V₁ ⟶ U` and `V₂ ⟶ U`
every arrow `T.obj V₁ ⟶ T.obj V₂` over `T.obj U` lifts to a unique arrow `V₁ ⟶ V₂` over `U`.

For such a functor, a presheaf of sets `M` on `C` and an object `P` of `D`, the value at `P` of a
pointwise left Kan extension of `M` along `T` is the set of isomorphism classes of triples of an
object `U` of `C`, an isomorphism `T.obj U ≅ P` and an element of `M(U)`: every element comes from
such a triple (`IsGroupoidFibration.exists_eq`), and two triples giving the same element are
isomorphic (`IsGroupoidFibration.exists_iso_of_eq`).
-/

@[expose] public section

namespace CategoryTheory.Functor

open Opposite Limits

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A functor `T : C ⥤ D` is a fibration in groupoids up to isomorphism if

* for every object `U` of `C` and every arrow `g : P ⟶ T.obj U` of `D` there are an object `V` of
  `C`, an isomorphism `e : T.obj V ≅ P` and an arrow `f : V ⟶ U` with `T.map f = e.hom ≫ g`;
* for arrows `f₁ : V₁ ⟶ U` and `f₂ : V₂ ⟶ U` of `C` and an arrow `h : T.obj V₁ ⟶ T.obj V₂` with
  `h ≫ T.map f₂ = T.map f₁` there is a unique arrow `k : V₁ ⟶ V₂` with `T.map k = h` and
  `k ≫ f₂ = f₁`.

If the first condition holds with `T.obj V = P` and `T.map f = g` in place of an isomorphism `e`,
then `C` is fibred in groupoids over `D` in the usual sense. -/
structure IsGroupoidFibration (T : C ⥤ D) : Prop where
  /-- Arrows to `T.obj U` lift to arrows to `U`, up to an isomorphism. -/
  exists_lift {U : C} {P : D} (g : P ⟶ T.obj U) :
    ∃ (V : C) (e : T.obj V ≅ P) (f : V ⟶ U), T.map f = e.hom ≫ g
  /-- Arrows over `T.obj U` between the images of two arrows to `U` lift uniquely to arrows over
  `U`. -/
  existsUnique_hom {V₁ V₂ U : C} (f₁ : V₁ ⟶ U) (f₂ : V₂ ⟶ U) (h : T.obj V₁ ⟶ T.obj V₂)
    (w : h ≫ T.map f₂ = T.map f₁) : ∃! k : V₁ ⟶ V₂, T.map k = h ∧ k ≫ f₂ = f₁

namespace IsGroupoidFibration

variable {T : C ⥤ D} {M : Cᵒᵖ ⥤ Type w} {P : D}

/-- Isomorphisms over `T.obj U` between the images of two arrows to `U` lift to isomorphisms over
`U`. -/
private theorem exists_iso (hT : T.IsGroupoidFibration) {V₁ V₂ U : C} (f₁ : V₁ ⟶ U) (f₂ : V₂ ⟶ U)
    (e : T.obj V₁ ≅ T.obj V₂) (h : T.map f₁ = e.hom ≫ T.map f₂) :
    ∃ i : V₁ ≅ V₂, T.mapIso i = e ∧ i.hom ≫ f₂ = f₁ := by
  obtain ⟨k, ⟨hk, hkf⟩, -⟩ := hT.existsUnique_hom f₁ f₂ e.hom h.symm
  obtain ⟨l, ⟨hl, hlf⟩, -⟩ := hT.existsUnique_hom f₂ f₁ e.inv (by rw [h, Iso.inv_hom_id_assoc])
  refine ⟨⟨k, l, ?_, ?_⟩, Iso.ext hk, hkf⟩
  · exact (hT.existsUnique_hom f₁ f₁ (𝟙 _) (Category.id_comp _)).unique
      ⟨by rw [T.map_comp, hk, hl, Iso.hom_inv_id], by rw [Category.assoc, hlf, hkf]⟩
      ⟨T.map_id _, Category.id_comp _⟩
  · exact (hT.existsUnique_hom f₂ f₂ (𝟙 _) (Category.id_comp _)).unique
      ⟨by rw [T.map_comp, hk, hl, Iso.inv_hom_id], by rw [Category.assoc, hkf, hlf]⟩
      ⟨T.map_id _, Category.id_comp _⟩

/-- A triple of an object `U` of `C`, an isomorphism `T.obj U ≅ P` and an element of `M(U)`. -/
private structure Marked (T : C ⥤ D) (M : Cᵒᵖ ⥤ Type w) (P : D) where
  obj : C
  iso : T.obj obj ≅ P
  elt : M.obj (op obj)

/-- Isomorphism of triples. -/
private def Marked.Rel (a b : Marked T M P) : Prop :=
  ∃ i : a.obj ≅ b.obj, T.mapIso i ≪≫ b.iso = a.iso ∧ M.map i.hom.op b.elt = a.elt

private theorem Marked.rel_equivalence :
    _root_.Equivalence (Marked.Rel (T := T) (M := M) (P := P)) where
  refl a := ⟨Iso.refl _, by ext; simp, by simp⟩
  symm := by
    rintro a b ⟨i, h, h'⟩
    refine ⟨i.symm, by rw [← h]; ext; simp, ?_⟩
    rw [← h', ← types_comp_apply (M.map _) (M.map _), ← M.map_comp, ← op_comp]
    simp
  trans := by
    rintro a b c ⟨i, h, h'⟩ ⟨j, k, k'⟩
    refine ⟨i ≪≫ j, by rw [← h, ← k]; ext; simp, ?_⟩
    rw [← h', ← k', ← types_comp_apply (M.map _) (M.map _), ← M.map_comp, ← op_comp]
    simp

private def markedSetoid (T : C ⥤ D) (M : Cᵒᵖ ⥤ Type w) (P : D) : Setoid (Marked T M P) where
  r := Marked.Rel
  iseqv := Marked.rel_equivalence

/-- The triple `a` is obtained from the arrow `g : P ⟶ T.obj U` and the element `m` of `M(U)` by
lifting `g`. -/
private def Marked.IsLift (a : Marked T M P) {U : C} (g : P ⟶ T.obj U) (m : M.obj (op U)) : Prop :=
  ∃ f : a.obj ⟶ U, T.map f = a.iso.hom ≫ g ∧ a.elt = M.map f.op m

private theorem exists_isLift (hT : T.IsGroupoidFibration) {U : C} (g : P ⟶ T.obj U)
    (m : M.obj (op U)) : ∃ a : Marked T M P, a.IsLift g m := by
  obtain ⟨V, e, f, h⟩ := hT.exists_lift g
  exact ⟨⟨V, e, M.map f.op m⟩, f, h, rfl⟩

private theorem Marked.IsLift.rel (hT : T.IsGroupoidFibration) {a b : Marked T M P} {U : C}
    {g : P ⟶ T.obj U} {m : M.obj (op U)} (ha : a.IsLift g m) (hb : b.IsLift g m) : a.Rel b := by
  obtain ⟨f, hf, hm⟩ := ha
  obtain ⟨f', hf', hm'⟩ := hb
  obtain ⟨i, hi, hi'⟩ := hT.exists_iso f f' (a.iso ≪≫ b.iso.symm) (by rw [hf, hf']; simp)
  refine ⟨i, by rw [hi]; ext; simp, ?_⟩
  rw [hm, hm', ← types_comp_apply (M.map _) (M.map _), ← M.map_comp, ← op_comp, hi']

private theorem Marked.IsLift.comp {a : Marked T M P} {U V : C} (k : V ⟶ U)
    {g : P ⟶ T.obj V} {m : M.obj (op U)} (ha : a.IsLift g (M.map k.op m)) :
    a.IsLift (g ≫ T.map k) m := by
  obtain ⟨f, hf, hm⟩ := ha
  refine ⟨f ≫ k, by rw [T.map_comp, hf, Category.assoc], ?_⟩
  rw [hm, ← types_comp_apply (M.map _) (M.map _), ← M.map_comp, ← op_comp]

/-- The cocone of isomorphism classes of triples. -/
private noncomputable def markedCocone (hT : T.IsGroupoidFibration) (M : Cᵒᵖ ⥤ Type w) (P : D) :
    Functor.CoconeTypes (CostructuredArrow.proj T.op (op P) ⋙ M) where
  pt := Quotient (markedSetoid T M P)
  ι g m := Quotient.mk (markedSetoid T M P)
    (exists_isLift hT (U := g.left.unop) g.hom.unop m).choose
  ι_naturality {g g'} k := by
    funext m
    refine Quotient.sound (s := markedSetoid T M P) ?_
    have h' := (exists_isLift hT (U := g'.left.unop) g'.hom.unop (M.map k.left m)).choose_spec
    have h'' := h'.comp k.left.unop
    have hw : g'.hom.unop ≫ T.map k.left.unop = g.hom.unop :=
      congrArg Quiver.Hom.unop (CostructuredArrow.w k)
    rw [hw] at h''
    exact h''.rel hT (exists_isLift hT (U := g.left.unop) g.hom.unop m).choose_spec

variable {E : LeftExtension T.op M}

/-- Let `T : C ⥤ D` be a fibration in groupoids up to isomorphism, let `M` be a presheaf of sets on
`C`, and let `E` be a left extension of `M` along `T.op` that is a pointwise left Kan extension at
an object `P` of `D`. Then for every element `z` of the value of `E` at `P` there are an object `U`
of `C`, an isomorphism `e : T.obj U ≅ P` and an element of `M(U)` whose image under the unit of `E`
and the map given by `e` is `z`. -/
theorem exists_eq (hT : T.IsGroupoidFibration) (hE : E.IsPointwiseLeftKanExtensionAt (op P))
    (z : E.right.obj (op P)) : ∃ (U : C) (e : T.obj U ≅ P) (m : M.obj (op U)),
      E.right.map e.inv.op (E.hom.app (op U) m) = z := by
  obtain ⟨g, m, rfl⟩ := Types.jointly_surjective _ hE z
  obtain ⟨V, e, f, h⟩ := hT.exists_lift g.hom.unop
  refine ⟨V, e, M.map f.op m, ?_⟩
  have hn := ConcreteCategory.congr_hom (E.hom.naturality f.op) m
  have hg : T.op.map f.op ≫ e.inv.op = g.hom := by
    apply Quiver.Hom.unop_inj
    change e.inv ≫ T.map f = g.hom.unop
    rw [h, Iso.inv_hom_id_assoc]
  change E.right.map e.inv.op ((M.map f.op ≫ E.hom.app (op V)) m) = _
  rw [hn]
  change (E.right.map (T.op.map f.op) ≫ E.right.map e.inv.op) (E.hom.app _ m) = _
  rw [← E.right.map_comp, hg]
  rfl

/-- Let `T : C ⥤ D` be a fibration in groupoids up to isomorphism, let `M` be a presheaf of sets on
`C`, and let `E` be a left extension of `M` along `T.op` that is a pointwise left Kan extension at
an object `P` of `D`. Let `U` and `V` be objects of `C` with isomorphisms `e : T.obj U ≅ P` and
`e' : T.obj V ≅ P`. If elements `m` of `M(U)` and `m'` of `M(V)` have the same image in the value of
`E` at `P`, then there is an isomorphism `i : U ≅ V` that is compatible with `e` and `e'` and takes
`m'` to `m`. -/
theorem exists_iso_of_eq (hT : T.IsGroupoidFibration) (hE : E.IsPointwiseLeftKanExtensionAt (op P))
    {U V : C} (e : T.obj U ≅ P) (e' : T.obj V ≅ P) (m : M.obj (op U))
    (m' : M.obj (op V)) (h : E.right.map e.inv.op (E.hom.app (op U) m) =
      E.right.map e'.inv.op (E.hom.app (op V) m')) :
    ∃ i : U ≅ V, T.mapIso i ≪≫ e' = e ∧ M.map i.hom.op m' = m := by
  have hc := (Types.isColimit_iff_coconeTypesIsColimit _).1 ⟨hE⟩
  have hd := fun (g : CostructuredArrow T.op (op P)) (x : M.obj g.left) =>
    hc.fac_apply (markedCocone hT M P) g x
  have h₁ := hd (CostructuredArrow.mk (S := T.op) e.inv.op) m
  have h₂ := hd (CostructuredArrow.mk (S := T.op) e'.inv.op) m'
  have h₃ := h₁.symm.trans ((congrArg (hc.desc (markedCocone hT M P)) h).trans h₂)
  have hl : ∀ {W : C} (e : T.obj W ≅ P) (m : M.obj (op W)),
      (Marked.mk W e m : Marked T M P).IsLift e.inv m := fun {W} e m =>
    ⟨𝟙 W, by simp, by simp⟩
  have r₁ := (hl e m).rel hT (exists_isLift hT (U := U) e.inv m).choose_spec
  have r₂ := (hl e' m').rel hT (exists_isLift hT (U := V) e'.inv m').choose_spec
  exact Marked.rel_equivalence.trans r₁ (Marked.rel_equivalence.trans
    (Quotient.exact (s := markedSetoid T M P) h₃) (Marked.rel_equivalence.symm r₂))

end IsGroupoidFibration

end CategoryTheory.Functor
