/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.OpenDeligneSymbolSources
import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedKInjective
import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution
import MathlibExt.AlgebraicGeometry.SphericalTwists.TwistComparison

/-!
# Shift compatibility of derived pullback and open base change

Take shift structures on derived pullbacks and derived direct images which are normalized on
complexes (`DeligneSymbolModels.DerivedFunctorShiftSources`). The comparisons of iterated derived
pullbacks (`commShift_composition`) and of derived direct images over an open subset of the base
(`commShift_baseChange`) commute with these shifts. If a short complex of complexes has short exact
images under two additive functors, a natural transformation which commutes with the shifts gives a
morphism between the triangles of these images (`boundaryMap`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category CategoryTheory.Functor
open DerivedCategory

namespace MathlibExt.AlgebraicGeometry.DeligneCubicalModels.Internal

/-! ### Compatibility with the shift by one -/

section Shift

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
  {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]

-- Compatibility with a shift gives compatibility with the inverse shift.
private theorem commShiftCore_neg {τ : F ⟶ G} {a b : ℤ} (h : b + a = 0)
    (hτ : NatTrans.CommShiftCore τ a) : NatTrans.CommShiftCore τ b := by
  refine ⟨?_⟩
  ext X
  apply (shiftFunctor D a).map_injective
  have e₁ := F.map_shiftFunctorCompIsoId_hom_app X b a h
  have e₂ := G.map_shiftFunctorCompIsoId_hom_app X b a h
  have n := τ.naturality ((shiftFunctorCompIsoId C b a h).hom.app X)
  rw [e₁, e₂] at n
  have c := hτ.shift_app_comm _ (X⟦b⟧)
  have i := (shiftFunctorCompIsoId D b a h).hom.naturality (τ.app X)
  dsimp at n i c ⊢
  rw [assoc, assoc, ← i, ← reassoc_of% c, cancel_epi, ← assoc, ← assoc, cancel_mono] at n
  rw [Functor.map_comp, Functor.map_comp]
  exact n

-- Compatibility with the shift by one gives compatibility with all shifts.
private theorem commShift_of_one {τ : F ⟶ G} (h : NatTrans.CommShiftCore τ (1 : ℤ)) :
    NatTrans.CommShift τ ℤ := by
  have pos (n : ℕ) : NatTrans.CommShiftCore τ (n : ℤ) := by
    induction n with
    | zero => exact NatTrans.CommShiftCore.zero (τ := τ) ℤ
    | succ n ih => rw [Nat.cast_succ]; exact ih.add h
  refine NatTrans.CommShift.of_core fun a ↦ ?_
  by_cases ha : 0 ≤ a
  · rw [← Int.toNat_of_nonneg ha]
    exact pos _
  · exact commShiftCore_neg (a := ((-a).toNat : ℤ)) (by omega) (pos _)

end Shift

/-! ### Triangles of short exact sequences -/

section Triangle

variable {A B C : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
  [HasDerivedCategory B] [Category* C] [Abelian C] [HasDerivedCategory C]
  {E : Type*} [Category* E] [HasShift E ℤ]
  {F : A ⥤ B} [F.Additive] {G : A ⥤ C} [G.Additive]
  {Φ : DerivedCategory B ⥤ E} [Φ.CommShift ℤ] {Ψ : DerivedCategory C ⥤ E} [Ψ.CommShift ℤ]
  {S : ShortComplex (CochainComplex A ℤ)}

-- The connecting morphism, read on the mapping cone before applying the additive functor.
private theorem descShortComplex_boundary
    (hF : (S.map (F.mapHomologicalComplex (.up ℤ))).ShortExact) :
    Φ.map (Q.map ((F.mapHomologicalComplex (.up ℤ)).map
      (CochainComplex.mappingCone.descShortComplex S))) ≫ Φ.map (triangleOfSESδ hF) ≫
        (Φ.commShiftIso (1 : ℤ)).hom.app _ =
    Φ.map (Q.map ((F.mapHomologicalComplex (.up ℤ)).map
      (CochainComplex.mappingCone.triangle S.f).mor₃)) ≫
      ((F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⋙ Φ).commShiftIso
        (1 : ℤ)).hom.app S.X₁ := by
  have h := CochainComplex.mappingCone.map_δ S.f F
  have h' := CochainComplex.mappingCone.mapHomologicalComplexIso_hom_descShortComplex F S
  have d := descShortComplex_triangleOfSESδ hF
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app]
  have e : Q.map ((F.mapHomologicalComplex (.up ℤ)).map
      (CochainComplex.mappingCone.descShortComplex S)) ≫ triangleOfSESδ hF =
      Q.map ((F.mapHomologicalComplex (.up ℤ)).map
        (CochainComplex.mappingCone.triangle S.f).mor₃) ≫
      Q.map (((F.mapHomologicalComplex (.up ℤ)).commShiftIso (1 : ℤ)).hom.app S.X₁) ≫
        (Q.commShiftIso (1 : ℤ)).hom.app _ := by
    rw [← h', Q.map_comp, assoc]
    refine (congrArg (_ ≫ ·) d).trans ?_
    refine (Q.map_comp_assoc _ _ _).symm.trans ?_
    refine (congrArg (fun k ↦ Q.map k ≫ _) h.symm).trans ?_
    rw [Q.map_comp, assoc]
    rfl
  rw [← Φ.map_comp_assoc, e]
  simp only [Functor.map_comp, assoc]
  rfl

variable (ν : F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⋙ Φ ⟶
    G.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⋙ Ψ) [NatTrans.CommShift ν ℤ]

-- A natural transformation which commutes with the shifts commutes with connecting morphisms.
private theorem boundary_natural (hF : (S.map (F.mapHomologicalComplex (.up ℤ))).ShortExact)
    (hG : (S.map (G.mapHomologicalComplex (.up ℤ))).ShortExact) :
    (Φ.map (triangleOfSESδ hF) ≫ (Φ.commShiftIso (1 : ℤ)).hom.app _) ≫
      (ν.app S.X₁)⟦(1 : ℤ)⟧' =
      ν.app S.X₃ ≫ Ψ.map (triangleOfSESδ hG) ≫ (Ψ.commShiftIso (1 : ℤ)).hom.app _ := by
  let q := CochainComplex.mappingCone.descShortComplex S
  let d : CochainComplex.mappingCone S.f ⟶ S.X₁⟦(1 : ℤ)⟧ :=
    (CochainComplex.mappingCone.triangle S.f).mor₃
  have : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map q) := by
    rw [← CochainComplex.mappingCone.mapHomologicalComplexIso_hom_descShortComplex F S]
    have := CochainComplex.mappingCone.quasiIso_descShortComplex hF
    infer_instance
  have : IsIso (Φ.map (Q.map ((F.mapHomologicalComplex (.up ℤ)).map q))) := inferInstance
  rw [← cancel_epi (Φ.map (Q.map ((F.mapHomologicalComplex (.up ℤ)).map q)))]
  have h₁ := descShortComplex_boundary (Φ := Φ) hF
  have h₂ := descShortComplex_boundary (Φ := Ψ) hG
  have n₁ := ν.naturality q
  have n₂ := ν.naturality d
  have c := NatTrans.shift_app_comm ν (1 : ℤ) S.X₁
  dsimp only [Functor.comp_map] at n₁ n₂
  refine (assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  rw [assoc, c]
  refine (assoc _ _ _).symm.trans ((congrArg (· ≫ _) n₂).trans ?_)
  refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂.symm).trans ?_)
  refine (assoc _ _ _).symm.trans ((congrArg (· ≫ _) n₁.symm).trans (assoc _ _ _))

-- The morphism between the triangles of the two short exact images of a short complex.
def boundaryMap (hF : (S.map (F.mapHomologicalComplex (.up ℤ))).ShortExact)
    (hG : (S.map (G.mapHomologicalComplex (.up ℤ))).ShortExact) :
    Φ.mapTriangle.obj (triangleOfSES hF) ⟶ Ψ.mapTriangle.obj (triangleOfSES hG) where
  hom₁ := ν.app S.X₁
  hom₂ := ν.app S.X₂
  hom₃ := ν.app S.X₃
  comm₁ := ν.naturality S.f
  comm₂ := ν.naturality S.g
  comm₃ := by exact boundary_natural ν hF hG

end Triangle

/-! ### Detection along a localization -/

section Detect

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [HasShift C ℤ] [HasShift D ℤ]
  [HasShift E ℤ] {L : C ⥤ D} [L.CommShift ℤ] {F G : D ⥤ E} [F.CommShift ℤ] [G.CommShift ℤ]
  {H₁ H₂ : C ⥤ E} [H₁.CommShift ℤ] [H₂.CommShift ℤ]

-- Shift compatibility may be checked after composing with maps which are isomorphisms on enough
-- objects.
private theorem commShift_of_detect (τ : F ⟶ G) (e : H₁ ⟶ L ⋙ F) (c : L ⋙ G ⟶ H₂)
    [NatTrans.CommShift e ℤ] [NatTrans.CommShift c ℤ]
    (h : NatTrans.CommShift (e ≫ whiskerLeft L τ ≫ c) ℤ)
    (hX : ∀ K : D, ∃ X : C, Nonempty (L.obj X ≅ K) ∧ IsIso (e.app (X⟦(1 : ℤ)⟧)) ∧
      IsIso (c.app X)) : NatTrans.CommShift τ ℤ := by
  refine commShift_of_one ⟨?_⟩
  ext K
  obtain ⟨X, ⟨i⟩, _, _⟩ := hX K
  have key : (F.commShiftIso (1 : ℤ)).hom.app (L.obj X) ≫ (τ.app (L.obj X))⟦(1 : ℤ)⟧' =
      τ.app ((L.obj X)⟦(1 : ℤ)⟧) ≫ (G.commShiftIso (1 : ℤ)).hom.app (L.obj X) := by
    rw [← cancel_mono ((c.app X)⟦(1 : ℤ)⟧'),
      ← cancel_epi (e.app (X⟦(1 : ℤ)⟧) ≫ F.map ((L.commShiftIso (1 : ℤ)).hom.app X))]
    have h₁ := NatTrans.shift_app_comm e (1 : ℤ) X
    have h₂ := NatTrans.shift_app_comm c (1 : ℤ) X
    have h₃ := NatTrans.shift_app_comm (e ≫ whiskerLeft L τ ≫ c) (1 : ℤ) X
    have n := τ.naturality ((L.commShiftIso (1 : ℤ)).hom.app X)
    simp only [Functor.commShiftIso_comp_hom_app, NatTrans.comp_app, whiskerLeft_app,
      Functor.map_comp, assoc] at h₁ h₂ h₃
    simp only [assoc]
    dsimp only [Functor.comp_obj] at n h₁ h₂ h₃ ⊢
    rw [← reassoc_of% h₁, h₃, reassoc_of% n, h₂]
  have n₁ := (F.commShiftIso (1 : ℤ)).hom.naturality i.hom
  have n₂ := (G.commShiftIso (1 : ℤ)).hom.naturality i.hom
  have n₃ := τ.naturality (i.hom⟦(1 : ℤ)⟧')
  have n₄ := τ.naturality i.hom
  rw [← cancel_epi (F.map (i.hom⟦(1 : ℤ)⟧'))]
  dsimp at n₁ n₂ n₃ n₄ ⊢
  rw [reassoc_of% n₁, ← Functor.map_comp, n₄, Functor.map_comp, reassoc_of% key, ← n₂,
    reassoc_of% n₃]

end Detect

/-! ### Derived pullback and derived direct image -/

section Derived

open _root_.AlgebraicGeometry FourierMukai DeterminantPullbackCoherence OpenDeligneSymbolSources
open DeligneSymbolModels FiniteCoverLocalComparison

attribute [local instance] HasDerivedCategory.standard

variable {X Y Z : Scheme.{0}}

-- The termwise pullback of complexes of module sheaves.
abbrev pullC (g : X ⟶ Y) : Cochains Y ⥤ Cochains X :=
  (Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)

-- The termwise direct image of complexes of module sheaves.
abbrev pushC (g : X ⟶ Y) : Cochains X ⥤ Cochains Y :=
  (Scheme.Modules.pushforward g).mapHomologicalComplex (ComplexShape.up ℤ)

instance instCommShiftPullbackSource (g : X ⟶ Y) : (pullbackSource g).CommShift ℤ :=
  inferInstanceAs ((pullC g ⋙ DerivedCategory.Q).CommShift ℤ)

private instance instCommShiftPushforwardSource (g : X ⟶ Y) :
    (pushforwardSource g).CommShift ℤ :=
  inferInstanceAs ((pushC g ⋙ DerivedCategory.Q).CommShift ℤ)

private theorem pullbackSource_shift (g : X ⟶ Y) (C : Cochains Y) :
    ((pullbackSource g).commShiftIso (1 : ℤ)).hom.app C =
      Q.map (((pullC g).commShiftIso (1 : ℤ)).hom.app C) ≫
        (Q.commShiftIso (1 : ℤ)).hom.app (pulledComplex g C) :=
  Functor.commShiftIso_comp_hom_app _ _ _ _

private theorem pushforwardSource_shift (g : X ⟶ Y) (C : Cochains X) :
    ((pushforwardSource g).commShiftIso (1 : ℤ)).hom.app C =
      Q.map (((pushC g).commShiftIso (1 : ℤ)).hom.app C) ≫
        (Q.commShiftIso (1 : ℤ)).hom.app (pushedComplex g C) :=
  Functor.commShiftIso_comp_hom_app _ _ _ _

-- The termwise base change map of `f` over the open subset `U` of the base.
private def mate (f : X ⟶ Y) (U : Y.Opens) :
    Scheme.Modules.pushforward f ⋙ Scheme.Modules.pullback U.ι ⟶
      Scheme.Modules.pullback (f ⁻¹ᵁ U).ι ⋙ Scheme.Modules.pushforward (restrictedMap f U) where
  app M := openBaseChangeMap f U M
  naturality M N φ := by
    have n₁ := congrArg (Scheme.Modules.pushforward f).map
      ((Scheme.Modules.pullbackPushforwardAdjunction (f ⁻¹ᵁ U).ι).unit.naturality φ)
    have n₂ := (Scheme.Modules.pushforwardComp (f ⁻¹ᵁ U).ι f).hom.naturality
      ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).map φ)
    have n₃ := (Scheme.Modules.pushforwardCongr (restriction_square f U)).hom.naturality
      ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).map φ)
    have n₄ := (Scheme.Modules.pushforwardComp (restrictedMap f U) U.ι).inv.naturality
      ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).map φ)
    have n₅ := (Scheme.Modules.pullbackPushforwardAdjunction U.ι).counit.naturality
      ((Scheme.Modules.pushforward (restrictedMap f U)).map
        ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).map φ))
    dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_map, Functor.id_obj] at *
    rw [Functor.map_comp, Functor.map_comp] at n₁
    dsimp only [openBaseChangeMap]
    rw [assoc, ← n₅, ← Functor.map_comp_assoc (Scheme.Modules.pullback U.ι),
      ← Functor.map_comp_assoc (Scheme.Modules.pullback U.ι)]
    refine congrArg (fun k ↦ (Scheme.Modules.pullback U.ι).map k ≫
      (Scheme.Modules.pullbackPushforwardAdjunction U.ι).counit.app _) ?_
    simp only [assoc]
    rw [reassoc_of% n₁, reassoc_of% n₂, reassoc_of% n₃, n₄]

-- The base change map on complexes.
private def mateC (f : X ⟶ Y) (U : Y.Opens) :
    pushC f ⋙ pullC U.ι ⟶ pullC (f ⁻¹ᵁ U).ι ⋙ pushC (restrictedMap f U) :=
  (mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℤ)).hom ≫
    NatTrans.mapHomologicalComplex (mate f U) (ComplexShape.up ℤ) ≫
      (mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℤ)).inv

private instance instCommShiftMateC (f : X ⟶ Y) (U : Y.Opens) :
    NatTrans.CommShift (mateC f U) ℤ := by
  unfold mateC
  infer_instance

variable [HasDerivedPullbacks.{0}]

-- The comparison of derived pullbacks along a composition, on complexes.
private def compositionTrans (f : X ⟶ Y) (g : Y ⟶ Z) :
    DerivedCategory.Q ⋙ derivedPullback g ⋙ derivedPullback f ⟶ pullbackSource (f ≫ g) :=
  (associator DerivedCategory.Q (derivedPullback g) (derivedPullback f)).inv ≫
    whiskerRight (derivedPullbackCounit g) (derivedPullback f) ≫
    (associator (pullC g) DerivedCategory.Q (derivedPullback f)).hom ≫
    whiskerLeft (pullC g) (derivedPullbackCounit f) ≫
    (associator (pullC g) (pullC f) DerivedCategory.Q).inv ≫
    whiskerRight (mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp f g)
      (ComplexShape.up ℤ)).hom DerivedCategory.Q

variable [HasDerivedPushforwards.{0}]

private theorem mateC_app {f : X ⟶ Y} {U : Y.Opens} (B : DerivedOpenBaseChange f U)
    (C : Cochains X) : (mateC f U).app C = B.cochainMate C := by
  ext i : 1
  rw [B.component]
  simp [mateC, mate]

-- The comparison of derived direct images over an open subset of the base, on complexes.
private def baseTrans (f : X ⟶ Y) (U : Y.Opens) :
    pushforwardSource f ⋙ derivedPullback U.ι ⟶ pullbackSource (f ⁻¹ᵁ U).ι ⋙
      derivedPushforward (restrictedMap f U) :=
  (associator (pushC f) DerivedCategory.Q (derivedPullback U.ι)).hom ≫
    whiskerLeft (pushC f) (derivedPullbackCounit U.ι) ≫
    (associator (pushC f) (pullC U.ι) DerivedCategory.Q).inv ≫
    whiskerRight (mateC f U) DerivedCategory.Q ≫
    (associator (pullC (f ⁻¹ᵁ U).ι) (pushC (restrictedMap f U)) DerivedCategory.Q).hom ≫
    whiskerLeft (pullC (f ⁻¹ᵁ U).ι) (derivedPushforwardUnit (restrictedMap f U)) ≫
    (associator (pullC (f ⁻¹ᵁ U).ι) DerivedCategory.Q
      (derivedPushforward (restrictedMap f U))).inv

variable [DerivedFunctorShiftSources]

instance instCommShiftPullbackCounit (g : X ⟶ Y) :
    NatTrans.CommShift (derivedPullbackCounit g) ℤ := by
  refine commShift_of_one ⟨?_⟩
  ext C
  have h := DerivedFunctorShiftSources.pullback_normalized g C
  rw [NatTrans.comp_app, NatTrans.comp_app, whiskerRight_app, whiskerLeft_app,
    pullbackSource_shift, Functor.commShiftIso_comp_hom_app, assoc]
  exact h

private instance instCommShiftPushforwardUnit (g : X ⟶ Y) :
    NatTrans.CommShift (derivedPushforwardUnit g) ℤ := by
  refine commShift_of_one ⟨?_⟩
  ext C
  have h := DerivedFunctorShiftSources.pushforward_normalized g C
  rw [NatTrans.comp_app, NatTrans.comp_app, whiskerRight_app, whiskerLeft_app,
    pushforwardSource_shift, Functor.commShiftIso_comp_hom_app, assoc]
  exact h.symm

-- A map into a derived pullback commutes with the shifts if it does so on complexes.
private theorem commShift_into_pullback {g : X ⟶ Y}
    {F : FourierMukai.D Y ⥤ FourierMukai.D X} [F.CommShift ℤ] (τ : F ⟶ derivedPullback g)
    (h : NatTrans.CommShift (whiskerLeft DerivedCategory.Q τ ≫ derivedPullbackCounit g) ℤ) :
    NatTrans.CommShift τ ℤ := by
  refine commShift_of_one ⟨?_⟩
  apply leftDerived_ext _ ((associator Q (derivedPullback g) (shiftFunctor _ (1 : ℤ))).inv ≫
    whiskerRight (derivedPullbackCounit g) _) (FourierMukai.quasiIso Y)
  ext C
  have h₂ := NatTrans.shift_app_comm (derivedPullbackCounit g) (1 : ℤ) C
  have h₃ := NatTrans.shift_app_comm (whiskerLeft DerivedCategory.Q τ ≫
    derivedPullbackCounit g) (1 : ℤ) C
  have n := τ.naturality ((Q.commShiftIso (1 : ℤ)).hom.app C)
  rw [← cancel_epi (F.map ((Q.commShiftIso (1 : ℤ)).hom.app C))]
  simp only [Functor.commShiftIso_comp_hom_app, NatTrans.comp_app, whiskerLeft_app,
    Functor.map_comp, assoc, whiskerRight_app, associator_inv_app, id_comp] at h₂ h₃ ⊢
  dsimp only [Functor.comp_obj] at n h₂ h₃ ⊢
  rw [h₃, reassoc_of% n, h₂]

private instance instCommShiftCompositionTrans (f : X ⟶ Y) (g : Y ⟶ Z) :
    NatTrans.CommShift (compositionTrans f g) ℤ := by
  unfold compositionTrans
  have h₁ : NatTrans.CommShift (associator DerivedCategory.Q (derivedPullback g)
    (derivedPullback f)).inv ℤ := inferInstance
  have h₂ : NatTrans.CommShift (whiskerRight (derivedPullbackCounit g) (derivedPullback f)) ℤ :=
    inferInstance
  have h₃ : NatTrans.CommShift (associator (pullC g) DerivedCategory.Q
    (derivedPullback f)).hom ℤ := inferInstance
  have h₄ : NatTrans.CommShift (whiskerLeft (pullC g) (derivedPullbackCounit f)) ℤ := inferInstance
  have h₅ : NatTrans.CommShift (associator (pullC g) (pullC f) DerivedCategory.Q).inv ℤ :=
    inferInstance
  have h₆ : NatTrans.CommShift (whiskerRight (mapHomologicalComplexCompIso
    (Scheme.Modules.pullbackComp f g) (ComplexShape.up ℤ)).hom DerivedCategory.Q) ℤ := inferInstance
  exact @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h₁
    (@NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h₂
      (@NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h₃
        (@NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h₄
          (@NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h₅ h₆))))

-- The comparison of iterated derived pullbacks commutes with the shifts.
theorem commShift_composition (f : X ⟶ Y) (g : Y ⟶ Z) (c : CompositionData f g) :
    NatTrans.CommShift c.comparison.hom ℤ := by
  apply commShift_into_pullback
  have h : whiskerLeft DerivedCategory.Q c.comparison.hom ≫ derivedPullbackCounit (f ≫ g) =
      compositionTrans f g := by
    ext C
    refine (c.normalization C).trans ?_
    simp only [compositionTrans, NatTrans.comp_app, associator_inv_app, associator_hom_app,
      whiskerLeft_app, whiskerRight_app, id_comp]
    exact congrArg (_ ≫ ·) ((id_comp _).trans (congrArg (_ ≫ ·) (id_comp _))).symm
  rw [h]
  infer_instance

private instance instCommShiftBaseTrans (f : X ⟶ Y) (U : Y.Opens) :
    NatTrans.CommShift (baseTrans f U) ℤ := by
  let g := restrictedMap f U
  let j := (f ⁻¹ᵁ U).ι
  have h₁ : NatTrans.CommShift (associator (pushC f) DerivedCategory.Q
    (derivedPullback U.ι)).hom ℤ := inferInstance
  have h₂ : NatTrans.CommShift (whiskerLeft (pushC f) (derivedPullbackCounit U.ι)) ℤ :=
    inferInstance
  have h₃ : NatTrans.CommShift (associator (pushC f) (pullC U.ι) DerivedCategory.Q).inv ℤ :=
    inferInstance
  have h₄ : NatTrans.CommShift (whiskerRight (mateC f U) DerivedCategory.Q) ℤ := inferInstance
  have h₅ : NatTrans.CommShift (associator (pullC j) (pushC g) DerivedCategory.Q).hom ℤ :=
    inferInstance
  have h₆ : NatTrans.CommShift (whiskerLeft (pullC j) (derivedPushforwardUnit g)) ℤ :=
    inferInstance
  have h₇ : NatTrans.CommShift (associator (pullC j) DerivedCategory.Q
    (derivedPushforward g)).inv ℤ := inferInstance
  exact @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h₁
    (@NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h₂
      (@NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h₃
        (@NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h₄
          (@NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h₅
            (@NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ h₆ h₇)))))

-- The comparison of derived direct images over an open subset of the base commutes with the shifts.
theorem commShift_baseChange {f : X ⟶ Y} {U : Y.Opens} (B : DerivedOpenBaseChange f U) :
    NatTrans.CommShift B.comparison.hom ℤ := by
  let e := whiskerRight (derivedPushforwardUnit f) (derivedPullback U.ι) ≫
    (associator DerivedCategory.Q (derivedPushforward f) (derivedPullback U.ι)).hom
  let c := (associator DerivedCategory.Q (derivedPullback (f ⁻¹ᵁ U).ι)
    (derivedPushforward (restrictedMap f U))).inv ≫
    whiskerRight (derivedPullbackCounit (f ⁻¹ᵁ U).ι) (derivedPushforward (restrictedMap f U))
  have he : NatTrans.CommShift e ℤ := inferInstance
  have hc : NatTrans.CommShift c ℤ := inferInstance
  refine commShift_of_detect (L := DerivedCategory.Q) B.comparison.hom e c ?_ ?_
  · have h : e ≫ whiskerLeft DerivedCategory.Q B.comparison.hom ≫ c = baseTrans f U := by
      ext C
      have h := B.normalized C
      rw [← mateC_app] at h
      simp only [e, c, baseTrans, NatTrans.comp_app, associator_inv_app, associator_hom_app,
        whiskerLeft_app, whiskerRight_app, id_comp, comp_id]
      exact h.trans ((id_comp _).trans (congrArg (_ ≫ ·) (id_comp _))).symm
    rw [h]
    infer_instance
  · intro K
    let C := DerivedCategory.Q.objPreimage K
    let I := (CochainComplex.kInjectiveResolutionFunctor.{0} _).obj C
    let i := (CochainComplex.kInjectiveResolutionInclusion.{0} _).app C
    refine ⟨I, ⟨(asIso (DerivedCategory.Q.map i)).symm ≪≫
      DerivedCategory.Q.objObjPreimageIso K⟩, ?_, ?_⟩
    · have := RightDerivedKInjective.isIso_unit (Scheme.Modules.pushforward f)
        (derivedPushforwardUnit f) (I⟦(1 : ℤ)⟧)
      simp only [e, NatTrans.comp_app, whiskerRight_app, associator_hom_app]
      infer_instance
    · simp only [c, NatTrans.comp_app, whiskerRight_app, associator_inv_app]
      infer_instance

end Derived

end MathlibExt.AlgebraicGeometry.DeligneCubicalModels.Internal
