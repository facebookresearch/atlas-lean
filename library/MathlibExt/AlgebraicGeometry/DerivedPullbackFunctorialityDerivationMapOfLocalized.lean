/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedGlobalCotangentModels
import MathlibExt.AlgebraicGeometry.DerivedPullbackCylinder
import MathlibExt.AlgebraicGeometry.GlobalClosedPullbackLocalizedId
import MathlibExt.AlgebraicGeometry.SimplicialWeakCobase
import MathlibExt.Topology.Homotopy.BasepointChange
import MathlibExt.Topology.Homotopy.FiberTransport

/-!
# Independence of the lift for maps of global derivation spaces

Two lifts of the same map of split square-zero families to the replaced derivation diagrams
induce the same map of global derivation spaces in the localization at weak equivalences.
-/

namespace WantedExt.AlgebraicGeometry.DerivedPullbackFunctorialityWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedFamilyDerivations
open MathlibExt.AlgebraicGeometry.DerivedSquareZeroFamilies
open MathlibExt.AlgebraicGeometry.DerivedGlobalCotangentModels
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open TopCat.FiberTransport
open scoped Simplicial

universe u v

noncomputable section

section Realization

variable {X Y : SSet.{v}}

-- Geometric realization, with maps of spaces taken up to homotopy.
private abbrev realize : SSet.{v} ⥤ Ho.{v} := SSet.toTop ⋙ toHo

private theorem toHo_comp_eq_id {S T : TopCat.{v}} {a : S ⟶ T} {b : T ⟶ S} :
    toHo.map a ≫ toHo.map b = 𝟙 (toHo.obj S) ↔ homotopyRel (a ≫ b) (𝟙 S) := by
  rw [← toHo.map_comp, ← toHo.map_id]
  exact CategoryTheory.Quotient.functor_map_eq_iff _ _ _

private theorem isIso_realize {f : X ⟶ Y}
    (h : ∃ e : ContinuousMap.HomotopyEquiv (SSet.toTop.obj X) (SSet.toTop.obj Y),
      e.toFun = (SSet.toTop.map f).hom) : IsIso (realize.map f) := by
  obtain ⟨e, he⟩ := h
  have hl := e.left_inv
  have hr := e.right_inv
  rw [he] at hl hr
  exact ⟨toHo.map (TopCat.ofHom e.invFun), toHo_comp_eq_id.2 hl, toHo_comp_eq_id.2 hr⟩

private theorem weakEquivalence_of_isIso (f : X ⟶ Y) [IsIso (realize.map f)] :
    WeakEquivalence f := by
  obtain ⟨g, hg⟩ := toHo.map_surjective (inv (realize.map f))
  have hl : homotopyRel (SSet.toTop.map f ≫ g) (𝟙 _) :=
    toHo_comp_eq_id.1 (by rw [hg]; exact IsIso.hom_inv_id (realize.map f))
  have hr : homotopyRel (g ≫ SSet.toTop.map f) (𝟙 _) :=
    toHo_comp_eq_id.1 (by rw [hg]; exact IsIso.inv_hom_id (realize.map f))
  have fixes {T : TopCat.{v}} {a : T ⟶ T} (h : homotopyRel a (𝟙 T)) (z : ZerothHomotopy T) :
      TopCat.zerothHomotopyMap a z = z := by
    obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective z
    exact ZerothHomotopy.sound (h.some.evalAt z)
  rw [WeakEquivalence, isWeakHomotopyEquivalence_iff_bijective]
  refine ⟨Function.bijective_iff_has_inverse.2 ⟨TopCat.zerothHomotopyMap g, fun z ↦ ?_,
    fun z ↦ ?_⟩, fun x n ↦
      HomotopyGroup.mapOfEqMonoidHom_bijective_of_homotopyEquiv ⟨_, g.hom, hl, hr⟩ n x⟩
  · rw [← TopCat.zerothHomotopyMap_comp_apply, fixes hl]
  · rw [← TopCat.zerothHomotopyMap_comp_apply, fixes hr]

private theorem isIso_realize_of_deformation {s : X ⟶ Y} {p : Y ⟶ X} (hs : s ≫ p = 𝟙 X)
    (H : Y ⊗ Δ[1] ⟶ Y) (h₀ : SSet.ι₀ ≫ H = p ≫ s) (h₁ : SSet.ι₁ ≫ H = 𝟙 Y) :
    IsIso (realize.map s) := by
  have := isIso_realize (cylinder_equiv Y)
  have hp : realize.map (SSet.ι₀ (X := Y)) ≫ realize.map (fst Y Δ[1]) = 𝟙 _ := by
    rw [← realize.map_comp, SSet.ι₀_fst, realize.map_id]
  have := IsIso.of_isIso_fac_left hp
  have ends : realize.map (SSet.ι₀ (X := Y)) = realize.map SSet.ι₁ := by
    rw [← cancel_mono (realize.map (fst Y Δ[1])), hp, ← realize.map_comp, SSet.ι₁_fst,
      realize.map_id]
  refine ⟨realize.map p, by rw [← realize.map_comp, hs, realize.map_id], ?_⟩
  rw [← realize.map_comp, ← h₀, realize.map_comp, ends, ← realize.map_comp, h₁, realize.map_id]

end Realization

section Diagrams

variable {J : Type (u + 1)} [Category.{u} J] {Y Z B : J ⥤ SSet.{u + 1}}

-- An `n`-simplex over `j` is a set of pairs of an arrow out of `j` and a simplicial operator out
-- of `n`. A map `Y ⟶ sets J` is then an arbitrary set of simplices of `Y` (`classify`, `member`).
private def sets (J : Type (u + 1)) [Category.{u} J] : J ⥤ SSet.{u + 1} where
  obj j :=
    { obj n := ∀ (a : J) (m : SimplexCategoryᵒᵖ), (j ⟶ a) → (n ⟶ m) → Prop
      map θ := ↾fun w a m g t ↦ w a m g (θ ≫ t) }
  map f := { app n := ↾fun w a m g t ↦ w a m (f ≫ g) t }

private def classify (S : ∀ j n, (Y.obj j).obj n → Prop) : Y ⟶ sets J where
  app j :=
    { app n := ↾fun y a m g t ↦ S a m ((Y.map g).app m ((Y.obj j).map t y))
      naturality n n' θ := by
        ext y
        funext a m g t
        change S a m ((Y.map g).app m ((Y.obj j).map t ((Y.obj j).map θ y))) =
          S a m ((Y.map g).app m ((Y.obj j).map (θ ≫ t) y))
        simp }
  naturality j j' f := by
    ext n y
    funext a m g t
    change S a m ((Y.map g).app m ((Y.obj j').map t ((Y.map f).app n y))) =
      S a m ((Y.map (f ≫ g)).app m ((Y.obj j).map t y))
    simp

private def member (f : Y ⟶ sets J) (j : J) (n : SimplexCategoryᵒᵖ) (y : (Y.obj j).obj n) :
    Prop :=
  (f.app j).app n y j n (𝟙 j) (𝟙 n)

private theorem member_comp (h : Y ⟶ Z) (f : Z ⟶ sets J) (j : J) (n : SimplexCategoryᵒᵖ)
    (y : (Y.obj j).obj n) : member (h ≫ f) j n y = member f j n ((h.app j).app n y) := rfl

private theorem member_classify (S : ∀ j n, (Y.obj j).obj n → Prop) :
    member (classify S) = S := by
  funext j n y
  change S j n ((Y.map (𝟙 j)).app n ((Y.obj j).map (𝟙 n) y)) = _
  simp

private theorem classify_member (f : Y ⟶ sets J) : classify (member f) = f := by
  ext j n y
  funext a m g t
  have hg := ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality g) m) ((Y.obj j).map t y)
  have ht := ConcreteCategory.congr_hom ((f.app j).naturality t) y
  refine (congrArg (fun w : ((sets J).obj a).obj m ↦ w a m (𝟙 a) (𝟙 m)) hg).trans ?_
  refine (congrArg (fun w : ((sets J).obj j).obj m ↦ w a m (g ≫ 𝟙 a) (𝟙 m)) ht).trans ?_
  change (f.app j).app n y a m (g ≫ 𝟙 a) (t ≫ 𝟙 m) = (f.app j).app n y a m g t
  rw [Category.comp_id, Category.comp_id]

private theorem sets_ext {f g : Y ⟶ sets J} (h : ∀ j n y, member f j n y ↔ member g j n y) :
    f = g := by
  rw [← classify_member f, ← classify_member g]
  congr 1
  funext j n y
  exact propext (h j n y)

private theorem sets_extend (i : Y ⟶ Z) (hi : ∀ j, Mono (i.app j)) (f : Y ⟶ sets J) :
    ∃ g : Z ⟶ sets J, i ≫ g = f := by
  refine ⟨classify fun j n z ↦ ∃ y, (i.app j).app n y = z ∧ member f j n y, sets_ext ?_⟩
  intro j n y
  rw [member_comp, member_classify]
  refine ⟨?_, fun h ↦ ⟨y, rfl, h⟩⟩
  rintro ⟨y', hy, h⟩
  have := hi j
  rwa [← (mono_iff_injective ((i.app j).app n)).1 inferInstance hy]

private theorem tensor_sets_ext {f g : Y ⟶ B ⊗ sets J} (h₁ : f ≫ fst _ _ = g ≫ fst _ _)
    (h₂ : ∀ j n y, member (f ≫ snd _ _) j n y ↔ member (g ≫ snd _ _) j n y) : f = g :=
  CartesianMonoidalCategory.hom_ext _ _ h₁ (sets_ext h₂)

private theorem fibrant_tensor_sets (hB : IsSpaceInjectivelyFibrant.{u, u + 1, u} B) :
    IsSpaceInjectivelyFibrant.{u, u + 1, u} (B ⊗ sets J) := by
  intro Y Z i hi f
  obtain ⟨g, hg⟩ := hB _ _ i hi (f ≫ fst _ _)
  obtain ⟨g', hg'⟩ := sets_extend i (fun j ↦ (hi j).1) (f ≫ snd _ _)
  exact ⟨lift g g', by rw [comp_lift, hg, hg', lift_comp_fst_snd]⟩

-- The graph of the map `B ⟶ sets J` given by a set of simplices of `B`.
private def graph (S : ∀ j n, (B.obj j).obj n → Prop) : B ⟶ B ⊗ sets J := lift (𝟙 B) (classify S)

private theorem graph_fst (S : ∀ j n, (B.obj j).obj n → Prop) : graph S ≫ fst _ _ = 𝟙 B :=
  lift_fst _ _

private theorem member_graph (S : ∀ j n, (B.obj j).obj n → Prop) :
    member (graph S ≫ snd _ _) = S := by
  rw [graph, lift_snd, member_classify]

private abbrev full (B : J ⥤ SSet.{u + 1}) : B ⟶ B ⊗ sets J := graph fun _ _ _ ↦ True

private theorem isIso_realize_full (j : J) : IsIso (realize.map ((full B).app j)) := by
  let C := (B ⊗ sets J) ⋙ tensorRight (Δ[1] : SSet.{u + 1})
  let p : C ⟶ B ⊗ sets J := { app _ := fst _ _ }
  let d₀ : B ⊗ sets J ⟶ C := { app _ := SSet.ι₀ }
  let d₁ : B ⊗ sets J ⟶ C := { app _ := SSet.ι₁ }
  let H : C ⟶ B ⊗ sets J := lift (p ≫ fst _ _) (classify fun j n z ↦
    SSet.stdSimplex.asOrderHom z.2 0 = 0 ∨ member (snd B (sets J)) j n z.1)
  have h₀ : d₀ ≫ H = fst _ _ ≫ full B := by
    refine tensor_sets_ext ?_ fun j n z ↦ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, graph_fst]
      rfl
    · rw [Category.assoc, Category.assoc, lift_snd, member_comp, member_comp, member_classify,
        member_graph]
      exact iff_true_intro (.inl rfl)
  have h₁ : d₁ ≫ H = 𝟙 _ := by
    refine tensor_sets_ext ?_ fun j n z ↦ ?_
    · rw [Category.assoc, lift_fst]
      rfl
    · rw [Category.assoc, lift_snd, Category.id_comp, member_comp, member_classify]
      exact or_iff_right (one_ne_zero (α := Fin 2))
  exact isIso_realize_of_deformation (NatTrans.congr_app (graph_fst _) j) (H.app j)
    (NatTrans.congr_app h₀ j) (NatTrans.congr_app h₁ j)

private theorem mono_weakEquivalence_desc {A : J ⥤ SSet.{u + 1}} (i : A ⟶ B)
    (hi : ∀ j, Mono (i.app j) ∧ WeakEquivalence (i.app j))
    (h : i ≫ full B = i ≫ graph fun j n ↦ (· ∈ Set.range ((i.app j).app n))) (j : J) :
    Mono ((pushout.desc _ _ h).app j) ∧ WeakEquivalence ((pushout.desc _ _ h).app j) := by
  have sq : IsPushout (i.app j) (i.app j) ((pushout.inl i i).app j) ((pushout.inr i i).app j) :=
    (IsPushout.of_hasPushout i i).map ((evaluation J SSet.{u + 1}).obj j)
  obtain ⟨_, hw⟩ := hi j
  constructor
  · rw [NatTrans.mono_iff_mono_app]
    intro n
    have hm (S : ∀ j n, (B.obj j).obj n → Prop) : Mono (((graph S).app j).app n) :=
      mono_of_mono_fac (NatTrans.congr_app (NatTrans.congr_app (graph_fst S) j) n)
    refine Types.mono_of_isPushout_of_isPullback (sq.map ((evaluation _ _).obj n))
      ((Types.isPullback_iff _ _ _ _).2 ⟨NatTrans.congr_app (NatTrans.congr_app h j) n,
        fun _ _ e ↦ (mono_iff_injective ((i.app j).app n)).1 inferInstance e.1, fun b b' e ↦ ?_⟩)
      (NatTrans.congr_app (NatTrans.congr_app (pushout.inl_desc _ _ h) j) n)
      (NatTrans.congr_app (NatTrans.congr_app (pushout.inr_desc _ _ h) j) n)
      fun _ _ _ _ e ↦ (mono_iff_injective _).1 (hm _) e
    have hb : member (full B ≫ snd _ _) j n b = member (graph _ ≫ snd _ _) j n b' :=
      congrArg (fun z : ((B ⊗ sets J).obj j).obj n ↦ z.2 j n (𝟙 j) (𝟙 n)) e
    rw [member_graph, member_graph] at hb
    obtain ⟨a, rfl⟩ := hb.mp trivial
    exact ⟨a, (congrArg Prod.fst e).symm, rfl⟩
  · have := isIso_realize_full (B := B) j
    have := isIso_realize (realizesEquiv_of_pushout sq.flip hw)
    have hk : realize.map ((pushout.inl i i).app j) ≫ realize.map ((pushout.desc _ _ h).app j) =
        realize.map ((full B).app j) := by
      rw [← realize.map_comp, ← NatTrans.comp_app, pushout.inl_desc]
    have := IsIso.of_isIso_fac_left hk
    exact weakEquivalence_of_isIso _

private theorem localized_limit_ext {A C : J ⥤ SSet.{u + 1}} (i : A ⟶ B)
    (hi : ∀ j, Mono (i.app j) ∧ WeakEquivalence (i.app j))
    (hB : IsSpaceInjectivelyFibrant.{u, u + 1, u} B)
    (hC : IsSpaceInjectivelyFibrant.{u, u + 1, u} C) {f g : B ⟶ C} (h : i ≫ f = i ≫ g) :
    (spaceQ.{u}).map (lim.map f) = (spaceQ.{u}).map (lim.map g) := by
  let s := full B
  let t : B ⟶ B ⊗ sets J := graph fun j n ↦ (· ∈ Set.range ((i.app j).app n))
  have hst : i ≫ s = i ≫ t := by
    refine tensor_sets_ext ?_ fun j n a ↦ ?_
    · rw [Category.assoc, Category.assoc, graph_fst, graph_fst]
    · rw [Category.assoc, Category.assoc, member_comp i, member_comp i, member_graph, member_graph]
      exact (iff_true_intro ⟨a, rfl⟩).symm
  obtain ⟨e, he⟩ := hC _ _ _ (mono_weakEquivalence_desc i hi hst) (pushout.desc f g h)
  have hs : s ≫ e = f := by
    rw [← pushout.inl_desc s t hst, Category.assoc, he, pushout.inl_desc]
  have ht : t ≫ e = g := by
    rw [← pushout.inr_desc s t hst, Category.assoc, he, pushout.inr_desc]
  have hφ := localized_limit_id (B ⊗ sets J) s
    (fun j ↦ ⟨mono_of_mono_fac (NatTrans.congr_app (graph_fst _) j),
      have := isIso_realize_full (B := B) j; weakEquivalence_of_isIso _⟩) (fibrant_tensor_sets hB)
    (fst _ _ ≫ s) (by rw [← Category.assoc, graph_fst, Category.id_comp])
  have hts : t ≫ fst _ _ ≫ s = s := by rw [← Category.assoc, graph_fst, Category.id_comp]
  rw [← hs, ← ht, lim.map_comp, lim.map_comp, spaceQ.map_comp, spaceQ.map_comp, ← hts,
    lim.map_comp, spaceQ.map_comp, hφ, Category.comp_id]

end Diagrams

variable {k : Type u} [CommRing k] {X : Prestack k} {B : DerivationBase X}

/-- Two lifts give the same map of global derivation spaces after inverting weak equivalences. -/
public theorem derivationMapOf_localized {E F : SquareZeroFamily X} (f : SquareZeroFamilyMap E F)
    (h : liftMap f ≫ liftProjection X F = liftProjection X E)
    (DE : DerivationModel B E) (DF : DerivationModel B F)
    {ℓ ℓ' : DE.replacement.diagram ⟶ DF.replacement.diagram}
    (hℓ : IsDerivationLift f h DE DF ℓ) (hℓ' : IsDerivationLift f h DE DF ℓ') :
    (spaceQ.{u}).map (derivationMapOf ℓ) = (spaceQ.{u}).map (derivationMapOf ℓ') :=
  localized_limit_ext DE.replacement.map
    (fun j ↦ ⟨DE.replacement.mono j, DE.replacement.weak j⟩) DE.replacement.fibrant
    DF.replacement.fibrant (hℓ.trans hℓ'.symm)

end

end WantedExt.AlgebraicGeometry.DerivedPullbackFunctorialityWanted
