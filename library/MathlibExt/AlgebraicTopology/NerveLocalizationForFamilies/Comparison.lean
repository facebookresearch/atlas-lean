/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.NerveLocalizationForFamilies.NerveTests
public import MathlibExt.AlgebraicTopology.FullEnhancedSubcategory
import MathlibExt.AlgebraicTopology.NativeQuasicategoryFunctors
public import Mathlib.CategoryTheory.Localization.Construction
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Recovering the ordinary localization from nerve tests

Use surjectivity on the core components for the nerve of the ordinary
localization. The bijection on objects allows a strict choice of the
resulting functor on the original source. Injectivity for the nerve of
the homotopy category then gives the other comparison isomorphism.
-/

open CategoryTheory CategoryTheory.Functor SSet Opposite
open scoped Simplicial

universe u v

namespace MathlibExt.AlgebraicTopology.NerveLocalization

open QuasicategoricalModels NativeSZeroFoldModels NativeQuasicategoryFunctors
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels

variable {A : Type u} [Category.{v} A]

private lemma strictify {B D : Type*} [Category* B] [Category* D]
    (F : A ⥤ B) (hf : Function.Bijective F.obj)
    (Q : A ⥤ D) (G : B ⥤ D) (e : F ⋙ G ≅ Q) :
    ∃ H : B ⥤ D, F ⋙ H = Q := by
  let r := Equiv.ofBijective F.obj hf
  have hr (b : B) : F.obj (r.symm b) = b := r.apply_symm_apply b
  let j (b : B) : G.obj b ≅ Q.obj (r.symm b) :=
    G.mapIso (eqToIso (hr b).symm) ≪≫ e.app _
  let H : B ⥤ D :=
    { obj b := Q.obj (r.symm b)
      map {x y} f := (j x).inv ≫ G.map f ≫ (j y).hom
      map_id x := by simp
      map_comp f g := by simp }
  let i : G ≅ H := NatIso.ofComponents j (by
    intro x y f
    change G.map f ≫ _ = _ ≫ (j x).inv ≫ G.map f ≫ _
    simp)
  have ha (a : A) : r.symm (F.obj a) = a := r.symm_apply_apply a
  refine ⟨H, CategoryTheory.Functor.ext_of_iso ((isoWhiskerLeft F i).symm ≪≫ e)
    (fun a => congrArg Q.obj (ha a)) ?_⟩
  intro a
  change (e.inv.app (r.symm (F.obj a)) ≫ G.map (eqToHom (hr (F.obj a)))) ≫ e.hom.app a = _
  have he := e.hom.naturality (eqToHom (ha a))
  simp only [CategoryTheory.Functor.comp_map, eqToHom_map] at he
  rw [Category.assoc, eqToHom_map, he, ← Category.assoc, e.inv_hom_id_app, Category.id_comp]

private lemma ordinary {B : Type (max u v)} [SmallCategory B]
    (W : MorphismProperty A) (F : A ⥤ B) (hf : Function.Bijective F.obj)
    (hw : W.IsInvertedBy F)
    (here : ∃ G : B ⥤ W.Localization, Nonempty (F ⋙ G ≅ W.Q))
    (there : ∀ K : B ⥤ B, F ⋙ K = F → Nonempty (K ≅ 𝟭 B)) :
    (Localization.Construction.lift F hw).IsEquivalence := by
  obtain ⟨G, ⟨e⟩⟩ := here
  obtain ⟨H, h⟩ := strictify F hf W.Q G e
  let J := Localization.Construction.lift F hw
  have fac : W.Q ⋙ J = F := Localization.Construction.fac F hw
  have eq : W.Q ⋙ (J ⋙ H) = W.Q ⋙ 𝟭 W.Localization := by
    change (W.Q ⋙ J) ⋙ H = W.Q
    rw [fac, h]
  obtain ⟨e₂⟩ := there (H ⋙ J) (by change (F ⋙ H) ⋙ J = F; rw [h, fac])
  let p := Localization.whiskeringLeftFunctor' W.Q W W.Localization
  let e₁ : J ⋙ H ≅ 𝟭 W.Localization := p.preimageIso (eqToIso eq)
  exact (CategoryTheory.Equivalence.mk J H e₁.symm e₂).isEquivalence_functor

variable {X : SSet.{max u v}} (s : nerve A ⟶ X)
    {T : Type (max u v)} [SmallCategory T]

private lemma restriction_iso {P : (mapping (nerve A) (nerve T)) _⦋0⦌ → Prop}
    (f : mapping X (nerve T) ⟶
      ((mapping (nerve A) (nerve T)).fullEnhancedSubcategory P).toSSet)
    (hf : f ≫ Subcomplex.ι _ = precomposition s (nerve T))
    (hw : CategoricalWeakEquivalence f)
    (G H : X.HomotopyCategory ⥤ T)
    (h : (generators A ⋙ mapHomotopyCategory s) ⋙ G =
      (generators A ⋙ mapHomotopyCategory s) ⋙ H) : Nonempty (G ≅ H) := by
  let _ := mapping_quasicategory X (nerve T)
  let _ := mapping_quasicategory (nerve A) (nerve T)
  obtain ⟨g, rfl⟩ := readNerve.surjective G
  obtain ⟨k, rfl⟩ := readNerve.surjective H
  have he : s ≫ g = s ≫ k := by
    apply readNerve.injective
    rw [readNerve_comp, readNerve_comp]
    exact generators_injective h
  apply readNerve_iso
  apply hw.bijective_core.injective
  apply congrArg π₀.mk
  apply Subtype.ext
  apply Subtype.ext
  have e (t : X ⟶ nerve T) : (f.app _ (mappingZero _ _ t)).val =
      mappingZero _ _ (s ≫ t) := ConcreteCategory.congr_hom (congr_app hf _) _
  exact (e g).trans (he ▸ (e k).symm)

private lemma restriction_essSurj {P : (mapping (nerve A) (nerve T)) _⦋0⦌ → Prop}
    (f : mapping X (nerve T) ⟶
      ((mapping (nerve A) (nerve T)).fullEnhancedSubcategory P).toSSet)
    (hf : f ≫ Subcomplex.ι _ = precomposition s (nerve T))
    (hw : CategoricalWeakEquivalence f)
    (q : nerve A ⟶ nerve T) (hq : P (mappingZero _ _ q)) :
    ∃ G : X.HomotopyCategory ⥤ T,
      Nonempty ((generators A ⋙ mapHomotopyCategory s) ⋙ G ≅ generators A ⋙ readNerve q) := by
  let _ := mapping_quasicategory X (nerve T)
  let _ := mapping_quasicategory (nerve A) (nerve T)
  let z : ((mapping (nerve A) (nerve T)).fullEnhancedSubcategory P).toSSet _⦋0⦌ :=
    ⟨mappingZero _ _ q, (mem_fullEnhancedSubcategory_obj_zero_iff P _).mpr hq⟩
  obtain ⟨a, ha⟩ := hw.bijective_core.surjective (π₀.mk (coreVertex _ z))
  obtain ⟨a, rfl⟩ := π₀.mk_surjective a
  obtain ⟨k, hk⟩ := (mappingZero X (nerve T)).surjective a.val
  have e := congrArg (mapπ₀ (coreMap
    ((mapping (nerve A) (nerve T)).fullEnhancedSubcategory P).ι)) ha
  rw [← mapπ₀_comp_apply, ← coreMap_comp, hf] at e
  have he : π₀.mk a = functorClass k := congrArg π₀.mk (Subtype.ext hk.symm)
  rw [he] at e
  obtain ⟨i⟩ := readNerve_iso (show functorClass (s ≫ k) = functorClass q from e)
  rw [readNerve_comp] at i
  exact ⟨readNerve k, ⟨isoWhiskerLeft (generators A) i⟩⟩

/-- If `s` is bijective on objects, sends `W` to isomorphisms on the homotopy
category, and precomposition along `s` for every small category in the universe
of the source nerve induces a categorical weak equivalence onto the full
subcomplex of functors inverting `W`, the canonical comparison
from the ordinary localization at `W` to the homotopy category is an equivalence. -/
public theorem localization_comparison {A : Type (max u v)} [Category.{v} A]
    {X : SSet.{max u v}} (s : nerve A ⟶ X) (W : MorphismProperty A)
    (hs : Function.Bijective (s.app (op ⦋0⦌)))
    (hw : W.IsInvertedBy (generators A ⋙ mapHomotopyCategory s))
    (tests : ∀ (D : Type (max u v)) [SmallCategory D],
      ∃ f : mapping X (nerve D) ⟶
        ((mapping (nerve A) (nerve D)).fullEnhancedSubcategory (fun a =>
          ∀ (x y : A) (w : x ⟶ y), W w → IsEquivalenceEdge (nerve D)
            (((mappingZero _ _).symm a).app _ (nerve.edgeMk w).edge))).toSSet,
          f ≫ Subcomplex.ι _ = precomposition s (nerve D) ∧ CategoricalWeakEquivalence f) :
    (Localization.Construction.lift (generators A ⋙ mapHomotopyCategory s) hw).IsEquivalence := by
  refine ordinary W _ ?_ hw ?_ ?_
  · exact SSet.HomotopyCategory.objEquiv.symm.bijective.comp
      (hs.comp (nerveEquiv (C := A)).symm.bijective)
  · obtain ⟨q, hq, hi⟩ := exists_nerve_test W.Q
    obtain ⟨f, hf, h⟩ := tests W.Localization
    rw [← hq]
    refine restriction_essSurj s f hf h q ?_
    intro x y w hW
    rw [Equiv.symm_apply_apply]
    exact hi x y w (Localization.inverts W.Q W w hW)
  · obtain ⟨f, hf, h⟩ := tests X.HomotopyCategory
    intro K hk
    exact restriction_iso s f hf h K (𝟭 _) hk

end MathlibExt.AlgebraicTopology.NerveLocalization
