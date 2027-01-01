/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.QuasicategoricalModels
public import MathlibExt.AlgebraicTopology.FullEnhancedSubcategory
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import MathlibExt.AlgebraicTopology.Quasicategory.EdgeEquivalence
import MathlibExt.AlgebraicTopology.NativeSZeroFoldModels
import MathlibExt.AlgebraicTopology.SimplicialSet.ConnectedComponents
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Ordinary categories as tests for categorical localization

The homotopy category functor preserves products. Taking mates gives the
mapping object into an ordinary nerve as a nerve of a functor category.
For this test only path components of the realized cores are needed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MathlibExt.AlgebraicTopology.OrdinaryShadowLocalization

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.MonoidalClosed
open _root_.CategoryTheory.CartesianMonoidalCategory SSet
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open MathlibExt.AlgebraicTopology.QuasicategoricalModels
open MathlibExt.AlgebraicTopology.NativeSZeroFoldModels (coreVertex identity_edge_isEquivalence)
open scoped Simplicial

universe u v

variable {X Y : SSet.{u}}

private def vertex (x : X _⦋0⦌) : toTop.obj X :=
  toTop.map (SSet.const (X := Δ[0]) x) default

private lemma vertex_natural (f : X ⟶ Y) (x : X _⦋0⦌) :
    toTop.map f (vertex x) = vertex (f.app _ x) := by
  unfold vertex
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, SSet.const_comp]

private lemma simplex_joined {n : SimplexCategory} (f : stdSimplex.obj n ⟶ X)
    (a b : toTop.obj (stdSimplex.obj n)) : Joined (toTop.map f a) (toTop.map f b) := by
  have : PathConnectedSpace (toTop.obj (stdSimplex.obj n)) :=
    n.toTopHomeo.symm.pathConnectedSpace
  exact (PathConnectedSpace.joined a b).map (toTop.map f).hom.continuous

private lemma exists_vertex (x : toTop.obj X) : ∃ a, Joined (vertex a) x := by
  have h := isColimitOfPreserves (forget TopCat)
    (isColimitOfPreserves toTop (denseAtUliftYoneda X))
  obtain ⟨i, y, rfl⟩ := Types.jointly_surjective_of_isColimit h x
  let a : (stdSimplex.obj i.left : SSet.{u}) _⦋0⦌ :=
    stdSimplex.objEquiv.symm (⦋0⦌.const i.left 0)
  refine ⟨i.hom.app _ a, ?_⟩
  rw [← vertex_natural]
  exact simplex_joined i.hom _ y

private lemma joined_edge {x y : X _⦋0⦌} (e : X.Edge x y) : Joined (vertex x) (vertex y) := by
  let f := SSet.yonedaEquiv.symm e.edge
  have h (i : Fin 2) : X.δ i e.edge = f.app _ (Δ[1].δ i (SSet.yonedaEquiv (𝟙 Δ[1]))) := by
    rw [SSet.δ_naturality_apply, ← SSet.yonedaEquiv_comp, Category.id_comp]
    simp [f]
  have h' := simplex_joined f
    (vertex (Δ[1].δ 1 (SSet.yonedaEquiv (𝟙 Δ[1]))))
    (vertex (Δ[1].δ 0 (SSet.yonedaEquiv (𝟙 Δ[1]))))
  rwa [vertex_natural, vertex_natural, ← h, ← h, e.src_eq, e.tgt_eq] at h'

private lemma mk_eq_of_joined {x y : X _⦋0⦌} (h : Joined (vertex x) (vertex y)) :
    π₀.mk x = π₀.mk y := by
  let : TopologicalSpace X.π₀ := ⊥
  have : DiscreteTopology X.π₀ := ⟨rfl⟩
  let T := TopCat.of X.π₀
  let c := Cofan.mk T (fun i : X.π₀ => TopCat.const (X := toTop.obj (π₀.component i)) i)
  let hc := (isColimitMapCoconeCofanMkEquiv toTop _ _).1
    (isColimitOfPreserves toTop (π₀.isColimitCofan X))
  let g : toTop.obj X ⟶ T := hc.desc c
  have hg (z : X _⦋0⦌) : g (vertex z) = π₀.mk z := by
    have hz : z ∈ (π₀.component (π₀.mk z)).obj (op ⦋0⦌) := by
      change π₀.mk (X.map (⦋0⦌.const ⦋0⦌ 0).op z) = _
      rw [show ⦋0⦌.const ⦋0⦌ 0 = 𝟙 _ by ext i; fin_cases i; rfl, op_id,
        X.map_id, ConcreteCategory.id_apply]
    let w : (π₀.component (π₀.mk z) : SSet) _⦋0⦌ := ⟨z, hz⟩
    have e := hc.fac c (Discrete.mk (π₀.mk z))
    change toTop.map (π₀.component (π₀.mk z)).ι ≫ g = _ at e
    have eq := ConcreteCategory.congr_hom e (vertex w)
    rw [ConcreteCategory.comp_apply, vertex_natural] at eq
    exact eq
  rw [← hg, ← hg]
  have e := isPreconnected_range (g.hom.continuous.comp h.somePath.continuous)
  exact e.subsingleton ⟨0, by simp⟩ ⟨1, by simp⟩

private lemma weak_components (f : X ⟶ Y) (h : WeakEquivalence f) :
    Function.Bijective (mapπ₀ f) := by
  constructor
  · intro a b e
    obtain ⟨x, rfl⟩ := π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := π₀.mk_surjective b
    apply mk_eq_of_joined
    apply h.2.1
    rw [vertex_natural, vertex_natural]
    rw [mapπ₀_mk, mapπ₀_mk, π₀.mk_eq_mk_iff] at e
    generalize f.app (op ⦋0⦌) x = a, f.app (op ⦋0⦌) y = b at e ⊢
    induction e with
    | rel a b h => exact joined_edge h.some
    | refl _ => exact Joined.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · intro a
    obtain ⟨y, rfl⟩ := π₀.mk_surjective a
    obtain ⟨x, hx⟩ := h.1 (vertex y)
    obtain ⟨z, hz⟩ := exists_vertex x
    refine ⟨π₀.mk z, mk_eq_of_joined ?_⟩
    rw [← vertex_natural]
    exact (hz.map (toTop.map f).hom.continuous).trans hx

private lemma equiv_of_inverse {x y : X _⦋0⦌} (e : X.Edge x y) (h : IsEquivalenceEdge X e.edge) :
    e.IsEquivalence := by
  obtain ⟨g, a, b, a₂, a₀, a₁, b₂, b₀, b₁⟩ := h
  have s : X.δ 1 g = y := by
    rw [← a₀, ← e.tgt_eq, ← a₂]
    exact (X.δ_comp_δ_apply (i := 0) (j := 1) (by decide) a).symm
  have t : X.δ 0 g = x := by
    rw [← b₂, ← e.src_eq, ← b₀]
    exact X.δ_comp_δ_apply (i := 0) (j := 1) (by decide) b
  rw [e.src_eq] at a₁
  rw [e.tgt_eq] at b₁
  exact Edge.InvStruct.isEquivalence (e := e)
    ⟨⟨g, s, t⟩, ⟨a, a₂, a₀, a₁⟩, ⟨b, b₂, b₀, b₁⟩⟩

private lemma core_edge_equiv (e : (core X) _⦋1⦌) : IsEquivalenceEdge X e.val := by
  have h := e.property 0 1 (by decide)
  rw [show edgeInclusion (0 : Fin 2) 1 (by decide) = 𝟙 ⦋1⦌ by ext i; fin_cases i <;> rfl,
    op_id, X.map_id, ConcreteCategory.id_apply] at h
  exact h

private lemma equiv_core_edge (e : X _⦋1⦌) (h : IsEquivalenceEdge X e) :
    e ∈ (coreSubcomplex X).obj (op ⦋1⦌) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · erw [show edgeInclusion (0 : Fin 2) 0 hij = SimplexCategory.σ 0 ≫ SimplexCategory.δ 1 by
          ext k; fin_cases k <;> rfl, op_comp, X.map_comp, ConcreteCategory.comp_apply]
    exact identity_edge_isEquivalence X _
  · erw [show edgeInclusion (0 : Fin 2) 1 hij = 𝟙 ⦋1⦌ by ext k; fin_cases k <;> rfl,
      op_id, X.map_id, ConcreteCategory.id_apply]
    exact h
  · exact (by decide : ¬ (1 : Fin 2) ≤ 0) hij |>.elim
  · erw [show edgeInclusion (1 : Fin 2) 1 hij = SimplexCategory.σ 0 ≫ SimplexCategory.δ 0 by
          ext k; fin_cases k <;> rfl, op_comp, X.map_comp, ConcreteCategory.comp_apply]
    exact identity_edge_isEquivalence X _

variable {C : Type u} [SmallCategory C]

private lemma nerve_equiv {x y : C} (g : x ⟶ y) [IsIso g] :
    IsEquivalenceEdge (nerve C) (nerve.edgeMk g).edge := by
  refine ⟨(nerve.edgeMk (inv g)).edge, ComposableArrows.mk₂ g (inv g),
    ComposableArrows.mk₂ (inv g) g, nerve.δ₂_mk₂_eq _ _, nerve.δ₀_mk₂_eq _ _, ?_,
    nerve.δ₂_mk₂_eq _ _, nerve.δ₀_mk₂_eq _ _, ?_⟩
  · rw [nerve.δ₁_mk₂_eq, IsIso.hom_inv_id, (nerve.edgeMk g).src_eq,
      nerve.σ_zero_nerveEquiv_symm]
  · rw [nerve.δ₁_mk₂_eq, IsIso.inv_hom_id, (nerve.edgeMk g).tgt_eq,
      nerve.σ_zero_nerveEquiv_symm]

private def cls (x : C) := π₀.mk (coreVertex (nerve C) (nerveEquiv.symm x))

private lemma cls_eq {x y : C} : cls x = cls y ↔ Nonempty (x ≅ y) := by
  constructor
  · intro h
    suffices ∀ a b : (core (nerve C)) _⦋0⦌, π₀.mk a = π₀.mk b →
        Nonempty (nerveEquiv a.val ≅ nerveEquiv b.val) from this _ _ h
    intro a b h
    rw [π₀.mk_eq_mk_iff] at h
    induction h with
    | rel _ _ h =>
      obtain ⟨e⟩ := h
      let d := e.map (coreSubcomplex (nerve C)).ι
      have := (Edge.isEquivalence_nerve_iff d).mp (equiv_of_inverse d (core_edge_equiv e.edge))
      exact ⟨asIso (nerve.homEquiv d)⟩
    | refl _ => exact ⟨Iso.refl _⟩
    | symm _ _ _ ih => exact ⟨ih.some.symm⟩
    | trans _ _ _ _ _ ih ih' => exact ⟨ih.some ≪≫ ih'.some⟩
  · rintro ⟨e⟩
    exact π₀.sound ⟨⟨_, equiv_core_edge _ (nerve_equiv e.hom)⟩,
      Subtype.ext (nerve.edgeMk e.hom).src_eq, Subtype.ext (nerve.edgeMk e.hom).tgt_eq⟩

private lemma cls_surj : Function.Surjective (cls (C := C)) := by
  intro a
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  refine ⟨nerveEquiv x.val, congrArg π₀.mk (Subtype.ext ?_)⟩
  exact nerveEquiv.symm_apply_apply x.val

variable (T : Cat.{u, u})

private def mappingComparison (X : SSet.{u}) :
    ihom (hoFunctor.obj X) ⋙ nerveFunctor ≅ nerveFunctor ⋙ ihom X :=
  conjugateIsoEquiv (nerveAdjunction.comp (ihom.adjunction (hoFunctor.obj X)))
    ((ihom.adjunction X).comp nerveAdjunction) (prodComparisonNatIso hoFunctor X)

private def mapIso (X : SSet.{u}) : nerve (hoFunctor.obj X ⥤ T) ≅ mapping X (nerve T) :=
  (mappingComparison X).app T

private lemma mappingComparison_nat (f : X ⟶ Y) :
    (mappingComparison Y).hom ≫ Functor.whiskerLeft nerveFunctor (pre f) =
      Functor.whiskerRight (pre (hoFunctor.map f)) nerveFunctor ≫ (mappingComparison X).hom := by
  unfold pre
  rw [← conjugateEquiv_whiskerRight _ _ nerveAdjunction,
    ← conjugateEquiv_whiskerLeft _ _ nerveAdjunction]
  simp only [mappingComparison, conjugateIsoEquiv_apply_hom, conjugateEquiv_comp]
  congr 1
  apply NatTrans.ext
  funext Z
  exact prodComparison_natural_whiskerRight hoFunctor f

private lemma pre_cat {C D : Cat.{u, u}} (F : C ⟶ D) :
    (pre F).app T = ((Functor.whiskeringLeft _ _ T).obj F.toFunctor).toCatHom := by
  apply ((ihom.adjunction C).homEquiv _ T).symm.injective
  rw [homEquiv_symm_apply_eq, uncurry_pre]
  rfl

private lemma pre_sset (f : X ⟶ Y) (Z : SSet.{u}) : (pre f).app Z = precomposition f Z := by
  apply ((ihom.adjunction X).homEquiv _ Z).symm.injective
  rw [homEquiv_symm_apply_eq, uncurry_pre]
  rfl

private lemma mapIso_nat (f : X ⟶ Y) :
    (mapIso T Y).hom ≫ precomposition f (nerve T) =
      nerveMap ((Functor.whiskeringLeft _ _ T).obj (hoFunctor.map f).toFunctor) ≫
        (mapIso T X).hom := by
  have h := NatTrans.congr_app (mappingComparison_nat f) T
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, pre_cat,
    pre_sset] at h
  exact h

private lemma components_of_iso (i : X ≅ Y) : Function.Bijective (mapπ₀ (coreMap i.hom)) := by
  have h (A B : SSet.{u}) (j : A ≅ B) :
      Function.LeftInverse (mapπ₀ (coreMap j.inv)) (mapπ₀ (coreMap j.hom)) := by
    intro a
    rw [← mapπ₀_comp_apply, ← coreMap_comp, j.hom_inv_id, coreMap_id, mapπ₀_id_apply]
  exact ⟨(h _ _ i).injective, (h _ _ i.symm).surjective⟩

private lemma transport_components {A B : SSet.{u}} (i : A ≅ X) (j : B ≅ Y)
    {f : X ⟶ Y} {g : A ⟶ B} (e : i.hom ≫ f = g ≫ j.hom)
    (h : Function.Bijective (mapπ₀ (coreMap f))) :
    Function.Bijective (mapπ₀ (coreMap g)) := by
  have eq : g = i.hom ≫ f ≫ j.inv := by rw [← Category.assoc, e, Category.assoc]; simp
  rw [eq, coreMap_comp, coreMap_comp]
  convert ((components_of_iso j.symm).comp h).comp (components_of_iso i) using 1
  funext a
  simp only [mapπ₀_comp_apply, Function.comp_apply, Iso.symm_hom]

private lemma functor_test (f : X ⟶ Y) (h : CategoricalWeakEquivalence f) (T : Cat.{u, u}) :
    Function.Bijective (mapπ₀ (coreMap (nerveMap
      ((Functor.whiskeringLeft _ _ T).obj (hoFunctor.map f).toFunctor)))) :=
  transport_components (mapIso T Y) (mapIso T X) (mapIso_nat T f)
    (weak_components _ (h (nerve T) inferInstance))

private lemma cls_map {A B : Type u} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B) (a : A) : mapπ₀ (coreMap (nerveMap F)) (cls a) = cls (F.obj a) := by
  unfold cls
  rw [mapπ₀_mk]
  apply congrArg π₀.mk
  exact Subtype.ext (nerveMap_app_mk₀ F a)

-- The test on nerves of both homotopy categories detects a two-sided inverse.
private lemma shadow_of_equivalence (f : X ⟶ Y) (h : CategoricalWeakEquivalence f) :
    (hoFunctor.map f).toFunctor.IsEquivalence := by
  let F := (hoFunctor.map f).toFunctor
  obtain ⟨a, ha⟩ := (functor_test f h (hoFunctor.obj X)).surjective (cls (𝟭 (hoFunctor.obj X)))
  obtain ⟨G, rfl⟩ := cls_surj a
  rw [cls_map, cls_eq] at ha
  let η : F ⋙ G ≅ 𝟭 _ := ha.some
  have ε : Nonempty (G ⋙ F ≅ 𝟭 _) := by
    apply cls_eq.mp
    apply (functor_test f h (hoFunctor.obj Y)).injective
    rw [cls_map, cls_map, cls_eq]
    exact ⟨Functor.isoWhiskerRight η F⟩
  exact (_root_.CategoryTheory.Equivalence.mk F G η.symm ε.some).isEquivalence_functor

section Localization

variable {A : Type u} [Category.{v} A] {E : SSet.{max u v}}
  (s : nerve A ⟶ E) (W : MorphismProperty A)

/-- The edge functor of an ordinary presentation of a simplicial set. -/
@[expose] public def edges : A ⥤ E.HomotopyCategory where
  obj a := SSet.HomotopyCategory.mk (s.app _ (nerveEquiv.symm a))
  map f := SSet.HomotopyCategory.homMk ((nerve.edgeMk f).map s)
  map_id a := by rw [nerve.edgeMk_id, SSet.Edge.map_id, SSet.HomotopyCategory.homMk_id]
  map_comp f g := by
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
    exact (SSet.HomotopyCategory.homMk_comp_homMk (t.map s)).symm

/-- At a vertex of the mapping object, the associated simplicial map sends every
arrow of `W` to an edge admitting both inverse triangles. -/
@[expose] public def inverting (Z : SSet.{max u v}) (a : (mapping (nerve A) Z) _⦋0⦌) : Prop :=
  ∀ (x y : A) (f : x ⟶ y), W f → IsEquivalenceEdge Z
    (((SimplicialCategory.homEquiv' _ _).symm a).app (op ⦋1⦌) (nerve.edgeMk f).edge)

end Localization

section Ordinary
variable {A : Type (max u v)} [Category.{v} A] {E : SSet.{max u v}}
  (s : nerve A ⟶ E) (W : MorphismProperty A)

section Mixed

variable {A : Type u} [Category.{v} A]

private def realise : (nerve A).HomotopyCategory ⥤ A :=
  Truncated.HomotopyCategory.lift (V := (truncation 2).obj (nerve A))
    (fun x => nerveEquiv x) (fun e => nerve.homEquiv (Edge.ofTruncated e))
    (fun x => nerve.homEquiv_id x) (fun h => nerve.homEquiv_comp (Edge.CompStruct.ofTruncated h))

private lemma realise_edge {x y : (nerve A) _⦋0⦌} (e : (nerve A).Edge x y) :
    realise.map (SSet.HomotopyCategory.homMk e) = nerve.homEquiv e := by
  unfold realise SSet.HomotopyCategory.homMk
  rw [Truncated.HomotopyCategory.lift_map_homMk]
  · rfl
  · exact fun h => nerve.homEquiv_comp (Edge.CompStruct.ofTruncated h)

private lemma edges_realise : edges (𝟙 (nerve A)) ⋙ realise = 𝟭 A := by
  refine _root_.CategoryTheory.Functor.ext (fun x => rfl) (fun x y f => ?_)
  simp only [_root_.CategoryTheory.Functor.comp_map, eqToHom_refl, Category.id_comp,
    Category.comp_id]
  change realise.map (SSet.HomotopyCategory.homMk (nerve.edgeMk f)) = f
  rw [realise_edge, nerve.homEquiv_edgeMk]

private lemma realise_edges : realise ⋙ edges (𝟙 (nerve A)) = 𝟭 (nerve A).HomotopyCategory := by
  apply Truncated.HomotopyCategory.functor_ext
    (fun x => congrArg SSet.HomotopyCategory.mk (nerveEquiv.symm_apply_apply x))
  intro x y e
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  have h := realise_edge (Edge.ofTruncated e)
  change (edges (𝟙 (nerve A))).map (realise.map
      (SSet.HomotopyCategory.homMk (Edge.ofTruncated e))) = _
  rw [h]
  have eh : nerve.edgeMk (nerve.homEquiv (Edge.ofTruncated e)) = Edge.ofTruncated e :=
    nerve.homEquiv.injective (nerve.homEquiv_edgeMk _)
  simp only [edges, eh, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private lemma edge_map {E : SSet.{max u v}} (s : nerve A ⟶ E) :
    edges (𝟙 (nerve A)) ⋙ (hoFunctor.map s).toFunctor = edges s := by
  refine _root_.CategoryTheory.Functor.ext (fun x => rfl) (fun x y f => ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

end Mixed

private lemma full_nerve_test {A B : Cat.{u, u}} (i : nerve A ≅ X) (j : nerve B ≅ Y)
    (P : Y _⦋0⦌ → Prop) (f : X ⟶ (Y.fullEnhancedSubcategory P).toSSet)
    (G : A ⥤ B) (e : i.hom ≫ f ≫ (Y.fullEnhancedSubcategory P).ι = nerveMap G ≫ j.hom)
    (h : CategoricalWeakEquivalence f) :
    (∀ b : B, P (j.hom.app (op ⦋0⦌) (nerveEquiv.symm b)) → ∃ a, Nonempty (G.obj a ≅ b)) ∧
    (∀ a a', (G.obj a ≅ G.obj a') → Nonempty (a ≅ a')) := by
  let R : ObjectProperty B := fun b => P (j.hom.app (op ⦋0⦌) (nerveEquiv.symm b))
  let r : nerve R.FullSubcategory ⟶ (Y.fullEnhancedSubcategory P).toSSet :=
    Subcomplex.lift (nerveMap R.ι ≫ j.hom)
      ((range_le_fullEnhancedSubcategory_iff P _).2 (by
        intro y
        obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
        change P (j.hom.app (op ⦋0⦌) ((nerveMap R.ι).app (op ⦋0⦌) (ComposableArrows.mk₀ y)))
        rw [nerveMap_app_mk₀]
        exact y.property))
  let H := edges (𝟙 (nerve A)) ⋙ (hoFunctor.map i.hom).toFunctor ⋙ (hoFunctor.map f).toFunctor
  have : (edges (𝟙 (nerve A))).IsEquivalence :=
    (_root_.CategoryTheory.Equivalence.mk _ realise (eqToIso edges_realise.symm)
      (eqToIso realise_edges)).isEquivalence_functor
  have : (hoFunctor.map i.hom).toFunctor.IsEquivalence :=
    (Cat.equivOfIso (hoFunctor.mapIso i)).isEquivalence_functor
  have := shadow_of_equivalence f h
  have hH : H.IsEquivalence := by unfold H; infer_instance
  let b' (b : B) (hb : R b) : (Y.fullEnhancedSubcategory P : SSet) _⦋0⦌ :=
    ⟨j.hom.app (op ⦋0⦌) (nerveEquiv.symm b), (mem_fullEnhancedSubcategory_obj_zero_iff P _).mpr hb⟩
  have he (a : A) : (f.app (op ⦋0⦌) (i.hom.app (op ⦋0⦌) (nerveEquiv.symm a))).val =
      j.hom.app (op ⦋0⦌) (nerveEquiv.symm (G.obj a)) := by
    have z := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) (ComposableArrows.mk₀ a)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveMap_app_mk₀] at z
    exact z
  have ra (a : A) : R (G.obj a) := by
    unfold R
    rw [← he]
    exact (mem_fullEnhancedSubcategory_obj_zero_iff P _).mp (Subtype.property _)
  have ha (a : A) : H.obj a = SSet.HomotopyCategory.mk (b' (G.obj a) (ra a)) :=
    congrArg (SSet.HomotopyCategory.mk (X := (Y.fullEnhancedSubcategory P).toSSet))
      (Subtype.ext (he a))
  constructor
  · let V := (hoFunctor.map ((Y.fullEnhancedSubcategory P).ι ≫ j.inv)).toFunctor ⋙ realise
    have hv (b : B) (hb : R b) : V.obj (SSet.HomotopyCategory.mk (b' b hb)) = b := by
      change nerveEquiv (j.inv.app (op ⦋0⦌) (j.hom.app (op ⦋0⦌) (nerveEquiv.symm b))) = _
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, j.hom_inv_id, NatTrans.id_app,
        ConcreteCategory.id_apply, Equiv.apply_symm_apply]
    intro b hb
    let y := SSet.HomotopyCategory.mk (b' b hb)
    refine ⟨H.objPreimage y, ⟨eqToIso ?_ ≪≫ V.mapIso (H.objObjPreimageIso y) ≪≫
      eqToIso (hv b hb)⟩⟩
    rw [ha, hv _ (ra _)]
  · have hr (b : B) (hb : R b) : (edges r).obj ⟨b, hb⟩ =
        SSet.HomotopyCategory.mk (b' b hb) := by
      apply congrArg SSet.HomotopyCategory.mk
      apply Subtype.ext
      change j.hom.app (op ⦋0⦌) ((nerveMap R.ι).app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨b, hb⟩)) = _
      rw [nerveMap_app_mk₀]
      rfl
    intro a a' α
    exact ⟨H.preimageIso (eqToIso ((ha a).trans (hr _ (ra a)).symm) ≪≫
      (edges r).mapIso (R.isoMk α) ≪≫ eqToIso ((hr _ (ra a')).trans (ha a').symm))⟩

section Coordinates
variable {S T : Cat.{u, u}}

private def display (G : hoFunctor.obj X ⥤ T) : X ⟶ nerve T :=
  (SimplicialCategory.homEquiv' _ _).symm
    ((mapIso T X).hom.app (op ⦋0⦌) (nerveEquiv.symm G))

private lemma display_left (f : X ⟶ Y) (G : hoFunctor.obj Y ⥤ T) :
    display ((hoFunctor.map f).toFunctor ⋙ G) = f ≫ display G := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (mapIso_nat T f) (op ⦋0⦌))
    (ComposableArrows.mk₀ G)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveMap_app_mk₀] at h
  have e := congrArg (SimplicialCategory.homEquiv' X (nerve T)).symm h.symm
  exact e

private lemma display_right (G : hoFunctor.obj X ⥤ S) (H : S ⥤ T) :
    display (G ⋙ H) = display G ≫ nerveMap H := by
  have h := (mappingComparison X).hom.naturality H.toCatHom
  change nerveMap ((Functor.whiskeringRight _ _ _).obj H) ≫ (mapIso T X).hom =
    (mapIso S X).hom ≫ (ihom X).map (nerveMap H) at h
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
    (ComposableArrows.mk₀ G)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveMap_app_mk₀] at h'
  exact congrArg (SimplicialCategory.homEquiv' X (nerve T)).symm h'

private lemma display_iso (G : hoFunctor.obj X ⥤ T)
    (h : ∀ {x y : hoFunctor.obj X} (f : x ⟶ y), IsIso (G.map f)) (e : X _⦋1⦌) :
    IsEquivalenceEdge (nerve T) ((display G).app _ e) := by
  rw [← _root_.CategoryTheory.Functor.id_comp G, display_right (S := hoFunctor.obj X),
    NatTrans.comp_app, ConcreteCategory.comp_apply]
  obtain ⟨x, y, f, eq⟩ := ComposableArrows.mk₁_surjective
    ((display (T := hoFunctor.obj X) (𝟭 _)).app (op ⦋1⦌) e)
  rw [eq, nerveMap_app_mk₁]
  have := h f
  exact nerve_equiv (G.map f)

private lemma iso_of_edge_eq (G : hoFunctor.obj X ⥤ T) {x y a b : X _⦋0⦌}
    (e : X.Edge x y) (d : X.Edge a b) (he : e.edge = d.edge)
    (hd : IsIso (G.map (SSet.HomotopyCategory.homMk d))) :
    IsIso (G.map (SSet.HomotopyCategory.homMk e)) := by
  obtain rfl : x = a := by rw [← e.src_eq, ← d.src_eq, he]
  obtain rfl : y = b := by rw [← e.tgt_eq, ← d.tgt_eq, he]
  rwa [Edge.ext he]

-- Restrict to the classifying 1-simplex. Every arrow of its homotopy category maps
-- to an isomorphism because each generating edge is the given edge or degenerate.
private lemma display_edge (G : hoFunctor.obj X ⥤ T) {x y : X _⦋0⦌} (e : X.Edge x y)
    (he : IsIso (G.map (SSet.HomotopyCategory.homMk e))) :
    IsEquivalenceEdge (nerve T) ((display G).app _ e.edge) := by
  let d := SSet.yonedaEquiv.symm e.edge
  have h : ∀ {a b : (Δ[1] : SSet.{u}).HomotopyCategory} (g : a ⟶ b),
      IsIso (((hoFunctor.map d).toFunctor ⋙ G).map g) := by
    intro a b g
    induction g using SSet.HomotopyCategory.hom_rec with
    | comp f g hf hg => rw [_root_.CategoryTheory.Functor.map_comp]; infer_instance
    | homMk v =>
      change IsIso (G.map (SSet.HomotopyCategory.homMk (v.map d)))
      obtain ⟨f, hf⟩ := stdSimplex.objEquiv.symm.surjective v.edge
      have eq : (v.map d).edge = X.map f.op e.edge := by
        rw [Edge.map_edge, ← hf]
        rfl
      rcases SimplexCategory.eq_of_one_to_one f with ⟨i, rfl⟩ | rfl
      · refine iso_of_edge_eq G _ (.id (X.map (⦋0⦌.const ⦋1⦌ i).op e.edge)) ?_ ?_
        · rw [eq, Edge.id_edge]
          change _ = X.map (SimplexCategory.σ 0).op _
          rw [← _root_.CategoryTheory.Functor.map_comp_apply, ← op_comp]
          rfl
        · rw [SSet.HomotopyCategory.homMk_id, _root_.CategoryTheory.Functor.map_id]
          infer_instance
      · apply iso_of_edge_eq G _ e _ he
        rw [eq, op_id, X.map_id, ConcreteCategory.id_apply]
  have r := display_iso ((hoFunctor.map d).toFunctor ⋙ G) h (SSet.yonedaEquiv (𝟙 Δ[1]))
  rw [display_left, NatTrans.comp_app, ConcreteCategory.comp_apply, ← SSet.yonedaEquiv_comp,
    Category.id_comp, show SSet.yonedaEquiv d = e.edge from Equiv.apply_symm_apply _ _] at r
  exact r

end Coordinates

/-- A categorical localization of an ordinary nerve presents the ordinary
localization on passage to the homotopy category. -/
public theorem localization
    (hinv : ∀ (x y : A) (f : x ⟶ y), W f → IsEquivalenceEdge E
      (s.app (op ⦋1⦌) (nerve.edgeMk f).edge))
    (huniv : ∀ (Z : SSet.{max u v}) [SSet.Quasicategory Z],
      ∃ f : mapping E Z ⟶ ((mapping (nerve A) Z).fullEnhancedSubcategory (inverting W Z)).toSSet,
        f ≫ SSet.Subcomplex.ι _ = precomposition s Z ∧ CategoricalWeakEquivalence f) :
    (edges s).IsLocalization W := by
  have hi : W.IsInvertedBy (edges s) := fun x y f hf =>
    equiv_of_inverse ((nerve.edgeMk f).map s) (hinv x y f hf)
  refine ⟨hi, ?_⟩
  let J := Localization.Construction.lift (edges s) hi
  let L := (hoFunctor.map s).toFunctor
  have test (T : Cat.{max u v, max u v}) :=
    full_nerve_test (A := Cat.of (hoFunctor.obj E ⥤ T))
      (B := Cat.of (hoFunctor.obj (nerve A) ⥤ T)) (mapIso T E) (mapIso T (nerve A))
      (inverting W (nerve T)) (huniv (nerve T)).choose ((Functor.whiskeringLeft _ _ T).obj L)
      (by rw [(huniv (nerve T)).choose_spec.1]; exact mapIso_nat T s)
      (huniv (nerve T)).choose_spec.2
  -- The test with the ordinary localization gives a candidate inverse to `J`.
  -- The test with the homotopy category reflects the remaining inverse equation.
  have hQ : inverting W (nerve W.Localization)
      ((mapIso (Cat.of W.Localization) (nerve A)).hom.app (op ⦋0⦌)
        (nerveEquiv.symm (realise ⋙ W.Q))) := by
    intro x y f hf
    apply display_edge (T := Cat.of W.Localization) (realise ⋙ W.Q) (nerve.edgeMk f)
    rw [_root_.CategoryTheory.Functor.comp_map, realise_edge, nerve.homEquiv_edgeMk]
    exact W.Q_inverts f hf
  obtain ⟨G, ⟨α⟩⟩ := (test (Cat.of W.Localization)).1 (realise ⋙ W.Q) hQ
  change L ⋙ G ≅ realise ⋙ W.Q at α
  have la : edges s ⋙ G ≅ W.Q := by
    rw [← edge_map]
    exact Functor.isoWhiskerLeft (edges (𝟙 (nerve A))) α ≪≫
      eqToIso (by rw [← _root_.CategoryTheory.Functor.assoc, edges_realise]; rfl)
  have unit : 𝟭 W.Localization ≅ J ⋙ G := by
    apply (Localization.whiskeringLeftFunctor' W.Q W W.Localization).preimageIso
    change W.Q ⋙ 𝟭 _ ≅ W.Q ⋙ J ⋙ G
    rw [← _root_.CategoryTheory.Functor.assoc, show W.Q ⋙ J = edges s from
      Localization.Construction.fac _ _]
    exact la.symm
  have counit : Nonempty (G ⋙ J ≅ 𝟭 E.HomotopyCategory) := by
    apply (test (hoFunctor.obj E)).2
    change L ⋙ G ⋙ J ≅ L ⋙ 𝟭 _
    refine Functor.isoWhiskerRight α J ≪≫ eqToIso ?_
    change (realise ⋙ W.Q) ⋙ J = L ⋙ 𝟭 _
    rw [_root_.CategoryTheory.Functor.assoc, show W.Q ⋙ J = edges s from
      Localization.Construction.fac _ _, ← edge_map, ← _root_.CategoryTheory.Functor.assoc,
      realise_edges]
    rfl
  exact (_root_.CategoryTheory.Equivalence.mk J G unit counit.some).isEquivalence_functor

end Ordinary

end MathlibExt.AlgebraicTopology.OrdinaryShadowLocalization
