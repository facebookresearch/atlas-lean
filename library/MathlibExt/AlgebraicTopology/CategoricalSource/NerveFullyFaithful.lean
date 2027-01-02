/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CategoricalSource.NerveBasic
public import MathlibExt.AlgebraicTopology.FullEnhancedSubcategory

/-!
# The simplicial nerve of a fully faithful simplicial functor

Let `E` be a simplicial functor between simplicial categories. If `E` is injective on objects and
its maps between mapping simplicial sets are monomorphisms, the map induced by `E` on simplicial
nerves is a monomorphism (`CategoryTheory.mono_simplicialNerveMap`). If the maps between mapping
simplicial sets are isomorphisms, its image is a full simplicial subset
(`CategoryTheory.fullEnhancedSubcategory_le_range_simplicialNerveMap`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe w v u v' u'

namespace CategoryTheory

namespace EnrichedFunctor
variable {V : Type u'} [Category.{v'} V] [MonoidalCategory V] {J : Type w} {C : Type u} {D : Type v}
  [EnrichedCategory V J] [EnrichedCategory V C] [EnrichedCategory V D] (E : EnrichedFunctor V C D)

private lemma exists_comp_eq_of_isIso [∀ x y, IsIso (E.map x y)] (G : EnrichedFunctor V J D)
    (h : ∀ j, ∃ x, E.obj x = G.obj j) : ∃ G' : EnrichedFunctor V J C, G'.comp V E = G := by
  choose o ho using h
  obtain ⟨obj, map, h₁, h₂⟩ := G
  obtain rfl : obj = fun j => E.obj (o j) := funext fun j => (ho j).symm
  refine ⟨⟨o, fun i j => map i j ≫ inv (E.map (o i) (o j)), fun i => ?_, fun i j k => ?_⟩, ?_⟩
  · rw [← Category.assoc, h₁, IsIso.comp_inv_eq, E.map_id]
  · rw [← Category.assoc, h₂, IsIso.comp_inv_eq, Category.assoc, E.map_comp, ← Category.assoc,
      tensorHom_comp_tensorHom, Category.assoc, Category.assoc, IsIso.inv_hom_id, IsIso.inv_hom_id,
      Category.comp_id, Category.comp_id]
  · refine EnrichedFunctor.ext V (fun _ => rfl) fun i j => ?_
    simp [EnrichedFunctor.comp]

private lemma comp_injective_of_mono (hE : Function.Injective E.obj) [∀ x y, Mono (E.map x y)]
    {G G' : EnrichedFunctor V J C} (h : G.comp V E = G'.comp V E) : G = G' := by
  obtain ⟨o, m, h₁, h₂⟩ := G
  obtain ⟨o', m', h₁', h₂'⟩ := G'
  obtain rfl : o = o' := funext fun j => hE (congrFun (congrArg EnrichedFunctor.obj h) j)
  have h' := (EnrichedFunctor.mk.injEq _ _ _ _ _ _ _ _).mp h
  congr 1
  ext i j
  rw [← cancel_mono (E.map (o i) (o j))]
  exact congrFun (congrFun (eq_of_heq h'.2) i) j

end EnrichedFunctor

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] (E : EnrichedFunctor SSet C D)

lemma mono_simplicialNerveMap (hE : Function.Injective E.obj) [∀ x y, Mono (E.map x y)] :
    Mono (simplicialNerveMap E) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [CategoryTheory.mono_iff_injective]
  intro G G' h
  rw [simplicialNerveMap_app, simplicialNerveMap_app] at h
  exact E.comp_injective_of_mono hE h

lemma fullEnhancedSubcategory_le_range_simplicialNerveMap [∀ x y, IsIso (E.map x y)] :
    (SimplicialNerve D).fullEnhancedSubcategory
        (fun x => x ∈ Set.range ((simplicialNerveMap E).app (op ⦋0⦌))) ≤
      SSet.Subcomplex.range (simplicialNerveMap E) := by
  intro n G hG
  obtain ⟨G', hG'⟩ := E.exists_comp_eq_of_isIso
    (J := SimplicialThickening (ULift.{v} (Fin (n.unop.len + 1)))) G (by
    rintro ⟨⟨j⟩⟩
    obtain ⟨y, hy⟩ := (SSet.mem_fullEnhancedSubcategory_obj_iff _ G).mp hG
      (SimplexCategory.const _ _ j)
    rw [simplicialNerveMap_app] at hy
    refine ⟨y.obj ⟨⟨0⟩⟩, ?_⟩
    exact congrArg (fun F : EnrichedFunctor SSet (SimplicialThickening (ULift.{v} (Fin 1))) D =>
      F.obj ⟨⟨0⟩⟩) hy)
  exact ⟨G', (simplicialNerveMap_app E n G').trans hG'⟩

lemma fromNerve_comp_simplicialNerveMap (E' : C ⥤ D) (hobj : ∀ x, E'.obj x = E.obj x)
    (h : ∀ {x y : C} (f : x ⟶ y), eHomEquiv SSet (E'.map f) =
      eHomEquiv SSet f ≫ E.map x y ≫ eqToHom (by rw [hobj, hobj])) :
    SimplicialNerve.fromNerve C ≫ simplicialNerveMap E =
      nerveMap E' ≫ SimplicialNerve.fromNerve D := by
  obtain ⟨obj, map, h₁, h₂⟩ := E'
  obtain rfl : obj = E.obj := funext hobj
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun G => ?_)
  change (simplicialNerveMap E).app n ((SimplicialNerve.fromNerve C).app n G) =
    (SimplicialNerve.fromNerve D).app n ((nerveMap _).app n G)
  rw [simplicialNerveMap_app, SimplicialNerve.fromNerve_app_apply,
    SimplicialNerve.fromNerve_app_apply]
  refine EnrichedFunctor.ext SSet (fun _ => rfl) fun i j => ?_
  rw [eqToHom_refl, Category.comp_id]
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun p => ?_)
  have hij : i.as ≤ j.as := SimplicialThickening.Path.le (p.obj 0)
  have := h (G.map (homOfLE (show i.as.down ≤ j.as.down from hij)))
  rw [eqToHom_refl, Category.comp_id] at this
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app this m) PUnit.unit).symm

end CategoryTheory
