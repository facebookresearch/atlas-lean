/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.LevelledPullback

/-!
# Pullbacks of realization fibrations are homotopy pullbacks

Let `p : E ⟶ B` be a realization fibration of simplicial sets, for instance a Kan fibration, and
`g : A ⟶ B` a map of simplicial sets. The realization of the pullback of `p` and `g` is homotopy
equivalent to the homotopy pullback of the realizations of `p` and `g`, compatibly up to homotopy
with the projections.

For a Kan fibration, the statement is reduced to levelled simplicial sets, by the levelled
replacements of `A` and `B`. A realization fibration is the composite of an anodyne extension and a
Kan fibration, and its pullbacks have the homotopy type of those of the Kan fibration.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra

namespace SSet

open BasePullback modelCategoryQuillen Internal

section Levelled

variable {X Y : SSet.{u}}

/-- The map between the levelled replacements induced by a map of simplicial sets. -/
private def levelledMap (g : X ⟶ Y) : (levelled X : SSet.{u}) ⟶ levelled Y :=
  Subcomplex.lift ((levelled X).ι ≫ g ▷ levels) (by
    rintro ⟨⟨k⟩⟩ _ ⟨x, rfl⟩ a b h hab
    have h1 := NatTrans.naturality_apply g (collapse a b hab).op x.1.1
    rw [x.2 a b h hab] at h1
    exact h1.symm)

private lemma levelledMap_proj (g : X ⟶ Y) :
    levelledMap g ≫ levelledProj Y = levelledProj X ≫ g := rfl

private lemma realizationEquiv_levelledProj_self (Y : SSet.{u}) :
    RealizationEquiv (levelledProj Y) := by
  have h1 := realizationEquiv_levelledProj (𝟙 Y)
  have e : pullback.fst (𝟙 Y) (levelledProj Y) =
      pullback.snd (𝟙 Y) (levelledProj Y) ≫ levelledProj Y := by
    rw [← pullback.condition, Category.comp_id]
  rw [e] at h1
  exact (RealizationEquiv.of_isIso _).of_comp_left h1

end Levelled

/-- The map from the realization of the pullback of `p : E ⟶ B` and `g : A ⟶ B` to the product of
the realizations of `E` and `A` given by the projections. -/
def Internal.pullbackPair {E A B : SSet.{u}} (p : E ⟶ B) (g : A ⟶ B) :
    C(toTop.obj (pullback p g), toTop.obj E × toTop.obj A) :=
  (toTop.map (pullback.fst p g)).hom.prodMk (toTop.map (pullback.snd p g)).hom

/-- **Pullbacks of Kan fibrations.** Let `q : F ⟶ B` be a Kan fibration and `g : A ⟶ B` a map of
simplicial sets. The realization of the pullback of `q` and `g` is homotopy equivalent to the
homotopy pullback of the realizations of `q` and `g`, by a homotopy equivalence compatible up to
homotopy with the projections. -/
private theorem overEquiv_pullback_of_fibration {A F B : SSet.{u}} (q : F ⟶ B) [Fibration q]
    (g : A ⟶ B) : OverEquiv (pullbackPair q g) (pathPullbackPair (toTop.map q) (toTop.map g)) := by
  let q' := pullback.snd q (levelledProj B)
  let g' := levelledMap g
  obtain ⟨e, he⟩ := Levelling.Internal.exists_homotopyEquiv_pathPullback (levelledLevelling B)
    (levelledLevelling A) (g := g') rfl q'
  let ρ : pullback q' g' ⟶ pullback q g := pullback.map q' g' q g (pullback.fst q (levelledProj B))
    (levelledProj A) (levelledProj B) pullback.condition.symm (levelledMap_proj g)
  have sq : IsPullback ρ (pullback.snd q' g') (pullback.snd q g) (levelledProj A) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst q g) (h₂₂ := g) (v₁₃ := q) ?_
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback q g)
    rw [pullback.lift_fst]
    exact (IsPullback.of_hasPullback q' g').paste_horiz
      (IsPullback.of_hasPullback q (levelledProj B))
  have hρ : RealizationEquiv ρ := by
    rw [← sq.isoPullback_hom_fst]
    exact (RealizationEquiv.of_isIso _).comp (realizationEquiv_levelledProj (pullback.snd q g))
  have e₁ : OverEquiv (pullbackPair q' g') (pathPullbackPair (toTop.map q') (toTop.map g')) :=
    .of_eq e (ContinuousMap.ext he)
  have e₂ := overEquiv_pathPullback (q := q) (g := g) (q' := q') (g' := g')
    pullback.condition (levelledMap_proj g).symm (realizationEquiv_levelledProj q)
    (realizationEquiv_levelledProj_self A) (realizationEquiv_levelledProj_self B)
  obtain ⟨r, hr⟩ := hρ
  have e₃ : OverEquiv (((toTop.map (pullback.fst q (levelledProj B))).hom.prodMap
      (toTop.map (levelledProj A)).hom).comp (pullbackPair q' g')) (pullbackPair q g) := by
    refine .of_eq r (ContinuousMap.ext fun z => ?_)
    have h : r z = toTop.map ρ z := DFunLike.congr_fun hr z
    refine Prod.ext ?_ ?_
    · change toTop.map (pullback.fst q g) (r z) = toTop.map _ (toTop.map _ z)
      rw [h, ← toTop.map_comp_apply, ← toTop.map_comp_apply, pullback.lift_fst]
    · change toTop.map (pullback.snd q g) (r z) = toTop.map _ (toTop.map _ z)
      rw [h, ← toTop.map_comp_apply, ← toTop.map_comp_apply, pullback.lift_snd]
  exact overEquiv_trans (overEquiv_trans (overEquiv_symm e₃) (overEquiv_map e₁ _)) e₂

/-- **Pullbacks of a fibrant replacement.** Let `p` be a realization fibration which is the
composite of an anodyne extension `a` and a Kan fibration `q`. For every map `y` to the base, the
map from the pullback of `p` to the pullback of `q` along `y` induced by `a` realizes to a homotopy
equivalence. -/
private theorem IsRealizationFibration.realizationEquiv_pullback {E F Y A : SSet.{u}} {p : E ⟶ Y}
    (hp : IsRealizationFibration p) (q : F ⟶ Y) [Fibration q] {a : E ⟶ F}
    (ha : anodyneExtensions a) (h : a ≫ q = p) (y : A ⟶ Y) :
    RealizationEquiv (pullback.map p y q y a (𝟙 _) (𝟙 _) (by simp [h]) (by simp)) := by
  obtain ⟨D, d, b, hd, hb, rfl⟩ := exists_factorization y
  have h₁ : RealizationEquiv (over p d b) := .of_llp (hp.of_anodyne hd b)
  have h₂ : RealizationEquiv (over q d b) :=
    .of_llp ((isRealizationFibration_of_fibration q).of_anodyne hd b)
  let c : pullback p b ⟶ pullback q b := pullback.map p b q b a (𝟙 _) (𝟙 _) (by simp [h]) (by simp)
  have sq : IsPullback c (pullback.fst p b) (pullback.fst q b) a := by
    refine IsPullback.of_right (h₁₂ := pullback.snd q b) (h₂₂ := q) (v₁₃ := b) ?_ (by simp [c])
      (IsPullback.of_hasPullback q b).flip
    simpa [c, h] using (IsPullback.of_hasPullback p b).flip
  have h₃ : RealizationEquiv c :=
    .of_llp ((isRealizationFibration_of_fibration (pullback.fst q b)).llp_of_isPullback _ ha sq)
  refine h₂.of_comp_right ?_
  have e : pullback.map p (d ≫ b) q (d ≫ b) a (𝟙 _) (𝟙 _) (by simp [h]) (by simp) ≫ over q d b =
      over p d b ≫ c := by
    apply pullback.hom_ext <;> simp [c]
  rw [e]
  exact h₁.comp h₃

/-- The realization of the pullback of a realization fibration `p : E ⟶ B` and a map `g : A ⟶ B` is
homotopy equivalent to the homotopy pullback of the realizations of `p` and `g`, by a homotopy
equivalence compatible up to homotopy with the maps to the product of the realizations of `E` and
`A`. -/
theorem Internal.overEquiv_pullback {E A B : SSet.{u}} {p : E ⟶ B}
    (hp : IsRealizationFibration p) (g : A ⟶ B) :
    OverEquiv (pullbackPair p g) (pathPullbackPair (toTop.map p) (toTop.map g)) := by
  obtain ⟨F, a, q, ha, hq, hpq⟩ := exists_factorization p
  obtain ⟨r, hr⟩ := hp.realizationEquiv_pullback q ha hpq g
  refine overEquiv_of_left (.of_llp (llp_of_anodyne ha)) hpq ?_
  refine overEquiv_trans (.of_eq r (ContinuousMap.ext fun z => ?_))
    (overEquiv_pullback_of_fibration q g)
  have h : r z = toTop.map (pullback.map p g q g a (𝟙 _) (𝟙 _) (by simp [hpq]) (by simp)) z :=
    DFunLike.congr_fun hr z
  refine Prod.ext ?_ ?_
  · change toTop.map (pullback.fst q g) (r z) = toTop.map _ (toTop.map _ z)
    rw [h, ← toTop.map_comp_apply, ← toTop.map_comp_apply, pullback.lift_fst]
  · change toTop.map (pullback.snd q g) (r z) = toTop.map _ z
    rw [h, ← toTop.map_comp_apply, pullback.lift_snd, Category.comp_id]

section HomotopyPullback

open TopCat

variable {X Y Z : TopCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- The homeomorphism between the two models of the homotopy pullback, with paths parametrized by
the interval of `TopCat` and by the unit interval. -/
private def homeoPathPullback : homotopyPullback f g ≃ₜ pathPullback f g where
  toFun z := ⟨(homotopyPullbackLeft f g z, homotopyPullbackRight f g z,
      (homotopyPullbackPath f g z).comp (.ofClass I.homeomorph.symm)),
    ConcreteCategory.congr_hom (homotopyPullbackPath_evalZero f g) z,
    ConcreteCategory.congr_hom (homotopyPullbackPath_evalOne f g) z⟩
  invFun := homotopyPullbackLift (W := .of (pathPullback f g)) f g
    (ofHom ⟨fun w => w.1.1, continuous_subtype_val.fst⟩)
    (ofHom ⟨fun w => w.1.2.1, continuous_subtype_val.snd.fst⟩)
    (ofHom ⟨fun w => w.1.2.2.comp (.ofClass I.homeomorph),
      (ContinuousMap.continuous_precomp _).comp continuous_subtype_val.snd.snd⟩)
    (fun w => w.2.1) fun w => w.2.2
  left_inv z := by
    refine homotopyPullback_point_ext f g (homotopyPullbackLift_left ..)
      (homotopyPullbackLift_right ..) ((homotopyPullbackLift_path ..).trans ?_)
    exact ContinuousMap.ext fun t =>
      congrArg (homotopyPullbackPath f g z) (I.homeomorph.symm_apply_apply t)
  right_inv w := by
    refine Subtype.ext (Prod.ext (homotopyPullbackLift_left ..)
      (Prod.ext (homotopyPullbackLift_right ..) (ContinuousMap.ext fun t => ?_)))
    refine (DFunLike.congr_fun (homotopyPullbackLift_path ..) (I.homeomorph.symm t)).trans ?_
    exact congrArg w.1.2.2 (I.homeomorph.{u}.apply_symm_apply t)
  continuous_toFun := Continuous.subtype_mk
    ((homotopyPullbackLeft f g).hom.continuous.prodMk
      ((homotopyPullbackRight f g).hom.continuous.prodMk
        ((ContinuousMap.continuous_precomp _).comp (homotopyPullbackPath f g).hom.continuous))) _
  continuous_invFun := (homotopyPullbackLift ..).hom.continuous

/-- **Pullbacks of realization fibrations are homotopy pullbacks.** Let `p : E ⟶ B` be a map of
simplicial sets such that, for every simplex `σ` of `B` and every vertex of `σ`, the inclusion of
the part of `E` over the vertex in the part over `σ` realizes to a homotopy equivalence. For every
map `g : A ⟶ B`, the realization of the pullback of `p` and `g` is homotopy equivalent to the
homotopy pullback of the realizations of `p` and `g`, by a homotopy equivalence whose composites
with the projections of the homotopy pullback are homotopic to the realizations of the projections
of the pullback. -/
theorem IsRealizationFibration.exists_homotopyEquiv_homotopyPullback {E A B : SSet.{u}} {p : E ⟶ B}
    (hp : IsRealizationFibration p) (g : A ⟶ B) :
    ∃ e : ContinuousMap.HomotopyEquiv (toTop.obj (pullback p g))
        (homotopyPullback (toTop.map p) (toTop.map g)),
      ((homotopyPullbackLeft (toTop.map p) (toTop.map g)).hom.comp e.toFun).Homotopic
        (toTop.map (pullback.fst p g)).hom ∧
      ((homotopyPullbackRight (toTop.map p) (toTop.map g)).hom.comp e.toFun).Homotopic
        (toTop.map (pullback.snd p g)).hom := by
  let h := homeoPathPullback (toTop.map p) (toTop.map g)
  obtain ⟨e, he⟩ : OverEquiv (pullbackPair p g)
      ((pathPullbackPair (toTop.map p) (toTop.map g)).comp h.toHomotopyEquiv.toFun) :=
    overEquiv_trans (overEquiv_pullback hp g) (overEquiv_symm (.of_eq h.toHomotopyEquiv rfl))
  exact ⟨e, ContinuousMap.Homotopic.comp (.refl .fst) he,
    ContinuousMap.Homotopic.comp (.refl .snd) he⟩

end HomotopyPullback

end SSet
