/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Adjunction.CanonicalPullbackSquareCoherence
public import MathlibExt.CategoryTheory.Adjunction.PushoutPullbackFunctor
public import MathlibExt.CategoryTheory.LocallyCartesianClosed.DiskJet

/-!
# Restriction of jets along factorizations

Let `ηK : A ⟶ K`, `q : K ⟶ B` and `η : A ⟶ B` be morphisms of an arbitrary category with
`h : ηK ≫ q = η`, and chosen pullback functors along `ηK` and `η`.

* `DiskJet.diskMapOfFactorization ηK q η h : diskBundle ηK ⟶ diskBundle η` maps the chosen
  pullback of `S.hom ≫ ηK` along `ηK` to the chosen pullback of `S.hom ≫ η` along `η` by
  `ChosenPullbacksAlong.pullbackMap` over `q`, preserving both projections. It is the identity
  for `η ≫ 𝟙 B = η`, composes along successive factorizations, and carries the unit of
  `Over.map ηK ⊣ pullback ηK` to that of `Over.map η ⊣ pullback η`.
* `DiskJet.jetRestrictionOfFactorization ηK q η h : jetBundle η ⟶ jetBundle ηK` is its conjugate
  with respect to `diskJetAdjunction η` and `diskJetAdjunction ηK`. Uncurrying a restricted map
  is precomposition with `diskMapOfFactorization`; restriction is the identity for
  `η ≫ 𝟙 B = η`, is contravariantly functorial along successive factorizations, and commutes
  with the counits of `jetComonad η` and `jetComonad ηK`. For the factorization
  `𝟙 A ≫ η = η` it is `(jetComonad η).ε` followed by the inverse of the invertible counit of
  `jetComonad (𝟙 A)`.

All pullbacks and pushforwards are the caller's chosen ones, including those along `𝟙 A`.
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.DiskJet

universe v u

variable {C : Type u} [Category.{v} C]

section Factorization

variable {A K B : C} (ηK : A ⟶ K) (q : K ⟶ B) (η : A ⟶ B)
variable [ChosenPullbacksAlong ηK] [ChosenPullbacksAlong η]

/-- For `h : ηK ≫ q = η`, the natural transformation `diskBundle ηK ⟶ diskBundle η` whose
component at `S : Over A` has underlying morphism
`ChosenPullbacksAlong.pullbackMap (S.hom ≫ η) η (S.hom ≫ ηK) ηK (𝟙 S.left) (𝟙 A) q`: the map from
the chosen pullback of `S.hom ≫ ηK` along `ηK` to the chosen pullback of `S.hom ≫ η` along `η`
induced by `q`, whose two projections are those of its source. -/
def diskMapOfFactorization (h : ηK ≫ q = η) : diskBundle ηK ⟶ diskBundle η where
  app S := Over.homMk
    (ChosenPullbacksAlong.pullbackMap (S.hom ≫ η) η (S.hom ≫ ηK) ηK (𝟙 S.left) (𝟙 A) q
      (by rw [Category.assoc, h, Category.id_comp]) (by rw [h, Category.id_comp]))
    ((ChosenPullbacksAlong.pullbackMap_snd _ _).trans (Category.comp_id _))
  naturality S T a := by
    have hK : ((diskBundle ηK).map a).left ≫ ChosenPullbacksAlong.fst (T.hom ≫ ηK) ηK =
        ChosenPullbacksAlong.fst (S.hom ≫ ηK) ηK ≫ a.left :=
      DependentBeckChevalley.chosenPullbackMap_fst ηK ((Over.map ηK).map a)
    have hη : ((diskBundle η).map a).left ≫ ChosenPullbacksAlong.fst (T.hom ≫ η) η =
        ChosenPullbacksAlong.fst (S.hom ≫ η) η ≫ a.left :=
      DependentBeckChevalley.chosenPullbackMap_fst η ((Over.map η).map a)
    apply Over.OverMorphism.ext
    apply ChosenPullbacksAlong.hom_ext (T.hom ≫ η) η
    · simp only [Over.comp_left, Over.homMk_left, Category.assoc,
        ChosenPullbacksAlong.pullbackMap_fst, Category.comp_id, hη]
      rw [← Category.assoc, hK]
      simp
    · have sK : ((diskBundle ηK).map a).left ≫ ChosenPullbacksAlong.snd (T.hom ≫ ηK) ηK =
          ChosenPullbacksAlong.snd (S.hom ≫ ηK) ηK :=
        Over.w ((diskBundle ηK).map a)
      have sη : ((diskBundle η).map a).left ≫ ChosenPullbacksAlong.snd (T.hom ≫ η) η =
          ChosenPullbacksAlong.snd (S.hom ≫ η) η :=
        Over.w ((diskBundle η).map a)
      simp only [Over.comp_left, Over.homMk_left, Category.assoc,
        ChosenPullbacksAlong.pullbackMap_snd, Category.comp_id, sη]
      exact sK

/-- For `h : ηK ≫ q = η` and `S : Over A`, the component of `diskMapOfFactorization ηK q η h`
preserves the first projections:
`((diskMapOfFactorization ηK q η h).app S).left ≫ ChosenPullbacksAlong.fst (S.hom ≫ η) η =
ChosenPullbacksAlong.fst (S.hom ≫ ηK) ηK`. -/
@[reassoc (attr := simp)]
theorem diskMapOfFactorization_app_left_fst (h : ηK ≫ q = η) (S : Over A) :
    ((diskMapOfFactorization ηK q η h).app S).left ≫ ChosenPullbacksAlong.fst (S.hom ≫ η) η =
      ChosenPullbacksAlong.fst (S.hom ≫ ηK) ηK := by
  simp [diskMapOfFactorization]

/-- For `h : ηK ≫ q = η` and `S : Over A`, the component of `diskMapOfFactorization ηK q η h`
preserves the second projections:
`((diskMapOfFactorization ηK q η h).app S).left ≫ ChosenPullbacksAlong.snd (S.hom ≫ η) η =
ChosenPullbacksAlong.snd (S.hom ≫ ηK) ηK`. -/
@[reassoc (attr := simp)]
theorem diskMapOfFactorization_app_left_snd (h : ηK ≫ q = η) (S : Over A) :
    ((diskMapOfFactorization ηK q η h).app S).left ≫ ChosenPullbacksAlong.snd (S.hom ≫ η) η =
      ChosenPullbacksAlong.snd (S.hom ≫ ηK) ηK := by
  simp [diskMapOfFactorization]

/-- For `h : ηK ≫ q = η`, `diskMapOfFactorization ηK q η h` carries the unit of
`Over.map ηK ⊣ ChosenPullbacksAlong.pullback ηK` to the unit of
`Over.map η ⊣ ChosenPullbacksAlong.pullback η`:
`(ChosenPullbacksAlong.mapPullbackAdj ηK).unit ≫ diskMapOfFactorization ηK q η h =
(ChosenPullbacksAlong.mapPullbackAdj η).unit`. -/
@[reassoc (attr := simp)]
theorem unit_comp_diskMapOfFactorization (h : ηK ≫ q = η) :
    (ChosenPullbacksAlong.mapPullbackAdj ηK).unit ≫ diskMapOfFactorization ηK q η h =
      (ChosenPullbacksAlong.mapPullbackAdj η).unit := by
  ext S
  apply ChosenPullbacksAlong.hom_ext (S.hom ≫ η) η
  · have hK : ((ChosenPullbacksAlong.mapPullbackAdj ηK).unit.app S).left ≫
        ChosenPullbacksAlong.fst (S.hom ≫ ηK) ηK = 𝟙 S.left :=
      congrArg CommaMorphism.left
        ((ChosenPullbacksAlong.mapPullbackAdj ηK).left_triangle_components S)
    have hη : ((ChosenPullbacksAlong.mapPullbackAdj η).unit.app S).left ≫
        ChosenPullbacksAlong.fst (S.hom ≫ η) η = 𝟙 S.left :=
      congrArg CommaMorphism.left
        ((ChosenPullbacksAlong.mapPullbackAdj η).left_triangle_components S)
    simp only [NatTrans.comp_app, Over.comp_left, Category.assoc,
      diskMapOfFactorization_app_left_fst]
    exact hK.trans hη.symm
  · simp only [NatTrans.comp_app, Over.comp_left, Category.assoc,
      diskMapOfFactorization_app_left_snd]
    exact (Over.w ((ChosenPullbacksAlong.mapPullbackAdj ηK).unit.app S)).trans
      (Over.w ((ChosenPullbacksAlong.mapPullbackAdj η).unit.app S)).symm

omit [ChosenPullbacksAlong ηK] in
/-- For the factorization `η ≫ 𝟙 B = η`, `diskMapOfFactorization η (𝟙 B) η (Category.comp_id η)`
is the identity of `diskBundle η`. -/
@[simp]
theorem diskMapOfFactorization_comp_id :
    diskMapOfFactorization η (𝟙 B) η (Category.comp_id η) = 𝟙 (diskBundle η) := by
  ext S
  apply ChosenPullbacksAlong.hom_ext (S.hom ≫ η) η
  · simp
  · simp

/-- For successive factorizations `hKL : ηK ≫ qKL = ηL` and `hLB : ηL ≫ qLB = η`, the map of
the composite factorization `ηK ≫ (qKL ≫ qLB) = η` is the composite
`diskMapOfFactorization ηK qKL ηL hKL ≫ diskMapOfFactorization ηL qLB η hLB`. -/
theorem diskMapOfFactorization_comp {L : C} (ηL : A ⟶ L) (qKL : K ⟶ L) (qLB : L ⟶ B)
    [ChosenPullbacksAlong ηL] (hKL : ηK ≫ qKL = ηL) (hLB : ηL ≫ qLB = η) :
    diskMapOfFactorization ηK (qKL ≫ qLB) η (by rw [← Category.assoc, hKL, hLB]) =
      diskMapOfFactorization ηK qKL ηL hKL ≫ diskMapOfFactorization ηL qLB η hLB := by
  ext S
  apply ChosenPullbacksAlong.hom_ext (S.hom ≫ η) η
  · simp
  · simp

variable [ExponentiableMorphism ηK] [ExponentiableMorphism η]

/-- For `h : ηK ≫ q = η` with `ηK` and `η` exponentiable, the restriction
`jetBundle η ⟶ jetBundle ηK`: the conjugate
`conjugateEquiv (diskJetAdjunction η) (diskJetAdjunction ηK) (diskMapOfFactorization ηK q η h)`
of the disk map. -/
def jetRestrictionOfFactorization (h : ηK ≫ q = η) : jetBundle η ⟶ jetBundle ηK :=
  conjugateEquiv (diskJetAdjunction η) (diskJetAdjunction ηK) (diskMapOfFactorization ηK q η h)

/-- Uncurrying a restricted map is precomposition with the disk map: for
`j : S ⟶ (jetBundle η).obj E`,
`((diskJetAdjunction ηK).homEquiv S E).symm (j ≫ (jetRestrictionOfFactorization ηK q η h).app E) =
(diskMapOfFactorization ηK q η h).app S ≫ ((diskJetAdjunction η).homEquiv S E).symm j`. -/
theorem jetRestrictionOfFactorization_uncurry (h : ηK ≫ q = η) {S E : Over A}
    (j : S ⟶ (jetBundle η).obj E) :
    ((diskJetAdjunction ηK).homEquiv S E).symm
        (j ≫ (jetRestrictionOfFactorization ηK q η h).app E) =
      (diskMapOfFactorization ηK q η h).app S ≫ ((diskJetAdjunction η).homEquiv S E).symm j := by
  rw [Equiv.symm_apply_eq, jetRestrictionOfFactorization, Adjunction.homEquiv_conjugate,
    Equiv.apply_symm_apply]

/-- Restriction commutes with the counits of `pullback ηK ⊣ pushforward ηK` and
`pullback η ⊣ pushforward η` (the counits of `jetComonad ηK` and `jetComonad η`): for
`h : ηK ≫ q = η`,
`jetRestrictionOfFactorization ηK q η h ≫ (ExponentiableMorphism.pullbackPushforwardAdj ηK).counit =
(ExponentiableMorphism.pullbackPushforwardAdj η).counit`. -/
@[reassoc (attr := simp)]
theorem jetRestrictionOfFactorization_comp_counit (h : ηK ≫ q = η) :
    jetRestrictionOfFactorization ηK q η h ≫
        (ExponentiableMorphism.pullbackPushforwardAdj ηK).counit =
      (ExponentiableMorphism.pullbackPushforwardAdj η).counit := by
  rw [jetRestrictionOfFactorization, ← conjugateEquiv_unit_eq_counit ηK, conjugateEquiv_comp,
    unit_comp_diskMapOfFactorization, conjugateEquiv_unit_eq_counit]

omit [ChosenPullbacksAlong ηK] [ExponentiableMorphism ηK] in
/-- For the factorization `η ≫ 𝟙 B = η`, the restriction
`jetRestrictionOfFactorization η (𝟙 B) η (Category.comp_id η)` is the identity of
`jetBundle η`. -/
@[simp]
theorem jetRestrictionOfFactorization_comp_id :
    jetRestrictionOfFactorization η (𝟙 B) η (Category.comp_id η) = 𝟙 (jetBundle η) := by
  rw [jetRestrictionOfFactorization, diskMapOfFactorization_comp_id, conjugateEquiv_id]

/-- For successive factorizations `hKL : ηK ≫ qKL = ηL` and `hLB : ηL ≫ qLB = η`, restriction
along the composite factorization is
`jetRestrictionOfFactorization ηL qLB η hLB ≫ jetRestrictionOfFactorization ηK qKL ηL hKL`. -/
theorem jetRestrictionOfFactorization_comp {L : C} (ηL : A ⟶ L) (qKL : K ⟶ L) (qLB : L ⟶ B)
    [ChosenPullbacksAlong ηL] [ExponentiableMorphism ηL]
    (hKL : ηK ≫ qKL = ηL) (hLB : ηL ≫ qLB = η) :
    jetRestrictionOfFactorization ηL qLB η hLB ≫ jetRestrictionOfFactorization ηK qKL ηL hKL =
      jetRestrictionOfFactorization ηK (qKL ≫ qLB) η (by rw [← Category.assoc, hKL, hLB]) := by
  rw [jetRestrictionOfFactorization, jetRestrictionOfFactorization, conjugateEquiv_comp,
    ← diskMapOfFactorization_comp ηK η ηL qKL qLB hKL hLB]
  rfl

end Factorization

section OrderZero

variable {A B : C} (η : A ⟶ B) [ChosenPullbacksAlong η] [ExponentiableMorphism η]
variable [ChosenPullbacksAlong (𝟙 A)] [ExponentiableMorphism (𝟙 A)]

/-- For the factorization `𝟙 A ≫ η = η`, with any chosen pullback and pushforward along `𝟙 A`,
the restriction `jetBundle η ⟶ jetBundle (𝟙 A)` is the counit
`(ExponentiableMorphism.pullbackPushforwardAdj η).counit : jetBundle η ⟶ 𝟭 (Over A)` followed by
the inverse of `jetBundleIsoId (𝟙 A) : jetBundle (𝟙 A) ≅ 𝟭 (Over A)`. -/
theorem jetRestrictionOfFactorization_id_comp :
    jetRestrictionOfFactorization (𝟙 A) η η (Category.id_comp η) =
      (ExponentiableMorphism.pullbackPushforwardAdj η).counit ≫ (jetBundleIsoId (𝟙 A)).inv := by
  rw [Iso.eq_comp_inv, jetBundleIsoId, asIso_hom]
  exact jetRestrictionOfFactorization_comp_counit (𝟙 A) η η (Category.id_comp η)

end OrderZero

end CategoryTheory.DiskJet
