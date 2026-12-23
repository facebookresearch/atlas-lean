/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedGlobalCotangentModels
import MathlibExt.AlgebraicGeometry.GlobalClosedPullbackLocalizedId
import MathlibExt.AlgebraicGeometry.SimplicialWeakCobase
import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.CylinderHomotopy
import MathlibExt.CategoryTheory.Limits.Shapes.DiscreteCofreeEnoughInjectives
import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalenceLaws

/-!
# Composition of maps of global derivation spaces

After inverting weak equivalences, the map of global derivation spaces induced by a composite of
maps of split square-zero families is the composite of the maps induced by the factors.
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
open scoped Simplicial

universe u v

noncomputable section

section Realization

variable {X Y Z : SSet.{v}}

/-- Weak equivalences can be cancelled on the right. -/
private theorem weakEquivalence_of_comp {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h)
    (hg : WeakEquivalence g) (hh : WeakEquivalence h) : WeakEquivalence f := by
  rw [← w, WeakEquivalence, SSet.toTop.map_comp] at hh
  exact (IsWeakHomotopyEquivalence.comp_weak_iff _ hg).1 hh

/-- A retraction of a map that realizes to a homotopy equivalence is a weak equivalence. -/
private theorem weakEquivalence_of_retraction {s : X ⟶ Y} {r : Y ⟶ X} (h : s ≫ r = 𝟙 X)
    (hs : ∃ e : ContinuousMap.HomotopyEquiv (SSet.toTop.obj X) (SSet.toTop.obj Y),
      e.toFun = (SSet.toTop.map s).hom) : WeakEquivalence r := by
  obtain ⟨e, he⟩ := hs
  have hr : (SSet.toTop.map r).hom.comp e.toFun = .id _ := by
    rw [he, ← TopCat.hom_comp, ← SSet.toTop.map_comp, h, SSet.toTop.map_id, TopCat.hom_id]
  have H := (ContinuousMap.Homotopic.refl (SSet.toTop.map r).hom).comp e.right_inv
  rw [← ContinuousMap.comp_assoc, hr, ContinuousMap.id_comp, ContinuousMap.comp_id] at H
  exact (IsWeakHomotopyEquivalence.homotopic_iff H).1 (.ofEquiv e.symm)

end Realization

section Diagrams

variable {J : Type (u + 1)} [Category.{u} J] {A B T : J ⥤ SSet.{u + 1}}

/-- Every diagram embeds in an injective one. -/
private theorem exists_mono_injective (D : J ⥤ SSet.{u + 1}) :
    ∃ (T : J ⥤ SSet.{u + 1}) (k : D ⟶ T), Mono k ∧ Injective T := by
  have : EnoughInjectives SSet.{u + 1} := enoughInjectives_functorCategory_of_products
  have : EnoughInjectives (J ⥤ SSet.{u + 1}) := enoughInjectives_functorCategory_of_products
  exact ⟨_, Injective.ι D, inferInstance, inferInstance⟩

/-- The end at `0` of the pointwise cylinder. -/
private def end₀ (B : J ⥤ SSet.{u + 1}) : B ⟶ B ⋙ tensorRight Δ[1] := { app _ := SSet.ι₀ }

/-- The end at `1` of the pointwise cylinder. -/
private def end₁ (B : J ⥤ SSet.{u + 1}) : B ⟶ B ⋙ tensorRight Δ[1] := { app _ := SSet.ι₁ }

/-- The two ends of the cylinder embed disjointly. -/
private theorem mono_ends : Mono (coprod.desc (end₀ B) (end₁ B)) := by
  rw [NatTrans.mono_iff_mono_app]
  intro j
  rw [NatTrans.mono_iff_mono_app]
  intro n
  let E : (J ⥤ SSet.{u + 1}) ⥤ Type (u + 1) := (evaluation _ _).obj j ⋙ (evaluation _ _).obj n
  have hc := mapIsColimitOfPreservesOfIsColimit E _ _ (coprodIsCoprod B B)
  have h := codisjoint_iff_le_sup.1 ((Types.binaryCofan_isColimit_iff _).1 ⟨hc⟩).2.2.codisjoint
  have e₀ := ConcreteCategory.congr_hom (E.congr_map (coprod.inl_desc (end₀ B) (end₁ B)))
  have e₁ := ConcreteCategory.congr_hom (E.congr_map (coprod.inr_desc (end₀ B) (end₁ B)))
  rw [E.map_comp] at e₀ e₁
  let g (q : (B.obj j ⊗ Δ[1]).obj n) : E.obj (B ⨿ B) :=
    if SSet.stdSimplex.asOrderHom q.2 0 = 0 then E.map coprod.inl q.1 else E.map coprod.inr q.1
  refine (mono_iff_injective _).2 (Function.LeftInverse.injective (g := g) fun z ↦ ?_)
  obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := h (Set.mem_univ z)
  · exact (congrArg g (e₀ a)).trans (ite_eq_left rfl)
  · exact (congrArg g (e₁ a)).trans (ite_eq_right (one_ne_zero (α := Fin 2)))

/-- Any two maps into an injective diagram are homotopic. -/
private theorem exists_homotopy [Injective T] (f g : B ⟶ T) :
    ∃ H : B ⋙ tensorRight Δ[1] ⟶ T, end₀ B ≫ H = f ∧ end₁ B ≫ H = g := by
  have := mono_ends (B := B)
  obtain ⟨H, h⟩ : ∃ H, coprod.desc (end₀ B) (end₁ B) ≫ H = coprod.desc f g :=
    ⟨_, Injective.comp_factorThru _ _⟩
  refine ⟨H, ?_, ?_⟩
  · rw [← coprod.inl_desc (end₀ B) (end₁ B), Category.assoc, h, coprod.inl_desc]
  · rw [← coprod.inr_desc (end₀ B) (end₁ B), Category.assoc, h, coprod.inr_desc]

/-- Projecting away an injective factor is a pointwise weak equivalence. -/
private theorem weakEquivalence_fst [Injective T] (k : B ⟶ T) (j : J) :
    WeakEquivalence ((fst B T).app j) := by
  obtain ⟨H, h₀, h₁⟩ := exists_homotopy (fst B T ≫ k) (snd B T)
  let p : (B ⊗ T) ⋙ tensorRight Δ[1] ⟶ B ⊗ T := { app _ := fst _ _ }
  have k₀ : end₀ (B ⊗ T) ≫ lift (p ≫ fst B T) H = fst B T ≫ lift (𝟙 B) k := by
    rw [comp_lift, comp_lift, h₀, Category.comp_id]
    rfl
  have k₁ : end₁ (B ⊗ T) ≫ lift (p ≫ fst B T) H = 𝟙 _ := by
    rw [comp_lift, h₁, ← lift_fst_snd]
    rfl
  have hs : (lift (𝟙 B) k).app j ≫ (fst B T).app j = 𝟙 _ := NatTrans.congr_app (lift_fst _ _) j
  have h := SSet.Realization.realizingHomotopic _ _ ((lift (p ≫ fst B T) H).app j)
    (NatTrans.congr_app k₀ j) (NatTrans.congr_app k₁ j)
  rw [NatTrans.comp_app, SSet.toTop.map_comp, NatTrans.id_app, SSet.toTop.map_id] at h
  exact .ofEquiv ⟨(SSet.toTop.map ((fst B T).app j)).hom,
    (SSet.toTop.map ((lift (𝟙 B) k).app j)).hom, h, by
      rw [← TopCat.hom_comp, ← SSet.toTop.map_comp, hs, SSet.toTop.map_id, TopCat.hom_id]⟩

/-- The double of `B` along `i` embeds by a pointwise weak equivalence in a diagram in which the
two copies of `B` induce the same map on localized limits. -/
private theorem exists_double (i : A ⟶ B) (hi : ∀ j, Mono (i.app j) ∧ WeakEquivalence (i.app j))
    (hB : IsSpaceInjectivelyFibrant.{u, u + 1, u} B) :
    ∃ (R : J ⥤ SSet.{u + 1}) (m : pushout i i ⟶ R),
      (∀ j, Mono (m.app j) ∧ WeakEquivalence (m.app j)) ∧
        (spaceQ.{u}).map (lim.map (pushout.inl i i ≫ m)) =
          (spaceQ.{u}).map (lim.map (pushout.inr i i ≫ m)) := by
  obtain ⟨T, k, _, _⟩ := exists_mono_injective (pushout i i)
  let fold : pushout i i ⟶ B := pushout.desc (𝟙 B) (𝟙 B) rfl
  let m : pushout i i ⟶ B ⊗ T := lift fold k
  have hm : m ≫ fst B T = fold := lift_fst _ _
  -- Both copies of `B` are sections of the projection, which is a weak equivalence.
  have hl : (pushout.inl i i ≫ m) ≫ fst B T = 𝟙 B := by
    rw [Category.assoc, hm, pushout.inl_desc]
  have hr : (pushout.inr i i ≫ m) ≫ fst B T = 𝟙 B := by
    rw [Category.assoc, hm, pushout.inr_desc]
  have hp := weakEquivalence_fst (pushout.inl i i ≫ k)
  have hR : IsSpaceInjectivelyFibrant.{u, u + 1, u} (B ⊗ T) := by
    intro Y Z q hq f
    obtain ⟨g, hg⟩ := hB _ _ q hq (f ≫ fst B T)
    have (x : J) : Mono (q.app x) := (hq x).1
    have := NatTrans.mono_of_mono_app q
    exact ⟨lift g (Injective.factorThru (f ≫ snd B T) q), by
      rw [comp_lift, hg, Injective.comp_factorThru, lift_comp_fst_snd]⟩
  -- Projecting to `B` and returning by the first copy fixes the image of `A`.
  have hs : (i ≫ pushout.inl i i ≫ m) ≫ fst B T = i := by
    rw [Category.assoc, hl, Category.comp_id]
  have h := localized_limit_id (B ⊗ T) (i ≫ pushout.inl i i ≫ m) (fun j ↦
    have := (hi j).1
    ⟨mono_of_mono_fac (NatTrans.congr_app hs j),
      weakEquivalence_of_comp (NatTrans.congr_app hs j) (hp j) (hi j).2⟩) hR
    (fst B T ≫ pushout.inl i i ≫ m) (by rw [← Category.assoc, hs])
  refine ⟨B ⊗ T, m, fun j ↦ ⟨?_, weakEquivalence_of_comp (NatTrans.congr_app hm j) (hp j) ?_⟩, ?_⟩
  · have : Mono m := mono_of_mono_fac (lift_snd fold k)
    infer_instance
  · have hf : (pushout.inl i i).app j ≫ fold.app j = 𝟙 _ :=
      NatTrans.congr_app (pushout.inl_desc _ _ _) j
    have sq := (IsPushout.of_hasPushout i i).map ((evaluation J SSet.{u + 1}).obj j)
    have : Mono (((evaluation J SSet.{u + 1}).obj j).map i) := (hi j).1
    exact weakEquivalence_of_retraction hf (realizesEquiv_of_pushout sq.flip (hi j).2)
  · rw [← Category.comp_id ((spaceQ.{u}).map (lim.map (pushout.inr i i ≫ m))), ← h,
      ← Functor.map_comp, ← Functor.map_comp, ← Category.assoc _ (fst B T), hr, Category.id_comp]

end Diagrams

variable {k : Type u} [CommRing k] {X : Prestack k} {B : DerivationBase X}

set_option backward.isDefEq.respectTransparency false in
/-- Before replacement, the maps of derivation diagrams compose strictly. -/
private theorem derivationDiagramMap_comp {E F H : SquareZeroFamily X}
    (f : SquareZeroFamilyMap E F) (g : SquareZeroFamilyMap F H)
    (hf : liftMap f ≫ liftProjection X F = liftProjection X E)
    (hg : liftMap g ≫ liftProjection X H = liftProjection X F)
    (hfg : liftMap (squareZeroFamilyComp f g) ≫ liftProjection X H = liftProjection X E) :
    derivationDiagramMap (B := B) (squareZeroFamilyComp f g) hfg =
      derivationDiagramMap f hf ≫ derivationDiagramMap g hg := by
  have h : liftMap (squareZeroFamilyComp f g) = liftMap f ≫ liftMap g := by
    unfold liftMap mappingFamiliesMap
    rw [← Functor.map_comp, ← Functor.whiskerRight_comp]
    rfl
  unfold derivationDiagramMap
  apply pullback.hom_ext
  · simp only [pullback.lift_fst, Category.assoc, pullback.lift_fst_assoc, prod.map_map, h,
      Category.comp_id]
  · simp only [pullback.lift_snd, Category.assoc]

/-- The composite of the chosen lifts is a lift of the composite. -/
private theorem isDerivationLift_comp {E F H : SquareZeroFamily X}
    (f : SquareZeroFamilyMap E F) (g : SquareZeroFamilyMap F H)
    (hf : liftMap f ≫ liftProjection X F = liftProjection X E)
    (hg : liftMap g ≫ liftProjection X H = liftProjection X F)
    (hfg : liftMap (squareZeroFamilyComp f g) ≫ liftProjection X H = liftProjection X E)
    (DE : DerivationModel B E) (DF : DerivationModel B F) (DH : DerivationModel B H) :
    IsDerivationLift (squareZeroFamilyComp f g) hfg DE DH
      (derivationMapLift f hf DE DF ≫ derivationMapLift g hg DF DH) := by
  have h₁ := derivationMapLift_spec f hf DE DF
  have h₂ := derivationMapLift_spec g hg DF DH
  unfold IsDerivationLift at h₁ h₂ ⊢
  rw [derivationDiagramMap_comp f g hf hg, ← Category.assoc, h₁, Category.assoc, h₂,
    Category.assoc]

/-- After inverting weak equivalences, the maps of derivation spaces compose. -/
public theorem derivationMap_localized_comp {E F H : SquareZeroFamily X}
    (f : SquareZeroFamilyMap E F) (g : SquareZeroFamilyMap F H)
    (hf : liftMap f ≫ liftProjection X F = liftProjection X E)
    (hg : liftMap g ≫ liftProjection X H = liftProjection X F)
    (hfg : liftMap (squareZeroFamilyComp f g) ≫ liftProjection X H = liftProjection X E)
    (DE : DerivationModel B E) (DF : DerivationModel B F) (DH : DerivationModel B H) :
    (spaceQ.{u}).map (derivationMap (squareZeroFamilyComp f g) hfg DE DH) =
      (spaceQ.{u}).map (derivationMap f hf DE DF) ≫ (spaceQ.{u}).map (derivationMap g hg DF DH) :=
  let i := DE.replacement.map
  have w := (derivationMapLift_spec _ hfg DE DH).trans
    (isDerivationLift_comp f g hf hg hfg DE DF DH).symm
  let ⟨_, m, hm, h⟩ := exists_double i (fun j ↦ ⟨DE.replacement.mono j, DE.replacement.weak j⟩)
    DE.replacement.fibrant
  let ⟨r, hr⟩ := DH.replacement.fibrant _ _ m hm (pushout.desc _ _ w)
  calc
    _ = (spaceQ.{u}).map (lim.map (pushout.inl i i ≫ m)) ≫ (spaceQ.{u}).map (lim.map r) := by
      rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, hr, pushout.inl_desc]
      rfl
    _ = (spaceQ.{u}).map (lim.map (pushout.inr i i ≫ m)) ≫ (spaceQ.{u}).map (lim.map r) := by
      rw [h]
    _ = _ := by
      rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, hr, pushout.inr_desc,
        Functor.map_comp, Functor.map_comp]
      rfl

end

end WantedExt.AlgebraicGeometry.DerivedPullbackFunctorialityWanted
