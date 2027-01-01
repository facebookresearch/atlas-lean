/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.WaldhausenRealizationFibration
public import MathlibExt.AlgebraicGeometry.WaldhausenFlagFunctors
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.PartsEquiv
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.PullbackComparison

/-!
# Homotopy pullback squares of S-constructions

Consider a square of exact functors between abelian categories, commutative up to a natural
isomorphism,

* `F : C ⥤ D₁` and `F' : D₁ ⥤ D₃`,
* `G : C ⥤ D₂` and `G' : D₂ ⥤ D₃`,

which send the objects of `P`, `P₁` and `P₂` to objects of `P₁`, `P₂` and `P₃`. Suppose that `G` and
`F'` satisfy `MathlibExt.ArtinRees.IsArtinReesLocalization` and that `F` induces a homotopy
equivalence between the realizations of the simplicial sets of exact flags of objects killed by `G`
and of objects killed by `F'`. Then the realization of the S-construction for `P` is homotopy
equivalent to the homotopy pullback of the maps induced by `F'` and `G'`, compatibly up to homotopy
with the maps induced by `F` and `G`.

The proof replaces the S-constructions for `P` and `P₁` by the simplicial sets of exact flags with a
family of flags isomorphic to their image under `G` and under `F'`. These are realization fibrations
over the S-constructions for `P₂` and `P₃`, and `F` induces a homotopy equivalence between their
parts over every simplex.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WaldhausenExactFlags.Internal

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open MathlibExt.ArtinRees

universe u v

variable {C D₁ D₂ D₃ : Type u} [Category.{v} C] [Abelian C] [Category.{v} D₁] [Abelian D₁]
  [Category.{v} D₂] [Abelian D₂] [Category.{v} D₃] [Abelian D₃]
  {P : ObjectProperty C} {P₁ : ObjectProperty D₁} {P₂ : ObjectProperty D₂} {P₃ : ObjectProperty D₃}
  {F : C ⥤ D₁} {G : C ⥤ D₂} {F' : D₁ ⥤ D₃} {G' : D₂ ⥤ D₃}
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
  (η : F ⋙ F' ≅ G ⋙ G')
  (hF : ∀ x, P x → P₁ (F.obj x)) (hG : ∀ x, P x → P₂ (G.obj x))
  (hF' : ∀ x, P₁ x → P₃ (F'.obj x)) (hG' : ∀ x, P₂ x → P₃ (G'.obj x))

private lemma inv_comp_map {𝓖 𝓖' : Type*} [Groupoid 𝓖] [Groupoid 𝓖'] (H : 𝓖 ⥤ 𝓖') {X : 𝓖'}
    {a b c : 𝓖} (α : X ⟶ H.obj a) (u : a ⟶ b) (v : a ⟶ c) :
    Groupoid.inv (α ≫ H.map u) ≫ α ≫ H.map v = H.map (Groupoid.inv u ≫ v) := by
  rw [← cancel_epi (α ≫ H.map u), ← Category.assoc, Groupoid.comp_inv, Category.id_comp,
    Category.assoc, ← H.map_comp, ← Category.assoc u, Groupoid.comp_inv, Category.id_comp]

/-- The isomorphism between the images of an exact flag in `D₃` along the two sides of the
square. -/
private def squareIso {k : ℕ} (A : SLevel P k) :
    Core.mk ((mapLevel P₁ P₃ F' hF' k).obj ((mapLevel P P₁ F hF k).obj A)) ⟶
      Core.mk ((mapLevel P₂ P₃ G' hG' k).obj ((mapLevel P P₂ G hG k).obj A)) :=
  coreOf (X := (mapLevel P₁ P₃ F' hF' k).obj ((mapLevel P P₁ F hF k).obj A))
    (Y := (mapLevel P₂ P₃ G' hG' k).obj ((mapLevel P P₂ G hG k).obj A))
    (Functor.isoWhiskerLeft A.obj η)

/-- The map between the simplicial sets of exact flags with a family of flags isomorphic to their
image induced by a square of exact functors. -/
private def liftsSquare : chainLifts P P₂ G hG ⟶ chainLifts P₁ P₃ F' hF' where
  app k := ↾fun (s : ChainLift P P₂ G hG k.unop) =>
    { flag := (mapLevel P P₁ F hF k.unop.len).obj s.flag
      obj := fun j => (mapLevel P₂ P₃ G' hG' k.unop.len).core.obj (s.obj j)
      iso := fun j => squareIso η hF hG hF' hG' s.flag ≫
        (mapLevel P₂ P₃ G' hG' k.unop.len).core.map (s.iso j) }
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    rfl

private lemma liftsSquare_chain :
    liftsSquare η hF hG hF' hG' ≫ chainLiftsChain P₁ P₃ F' hF' =
      chainLiftsChain P P₂ G hG ≫ mapDiagonal P₂ P₃ G' hG' := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun s => ?_)
  let s' : ChainLift P P₂ G hG k.unop := s
  let H := (mapLevel P₂ P₃ G' hG' k.unop.len).core
  let α := squareIso η hF hG hF' hG' s'.flag
  refine CategoryTheory.Functor.ext (fun j => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact inv_comp_map H α (s'.iso i) (s'.iso j)

/-- The map from flags with a family of flags isomorphic to their image under `G` to the pullback of
the corresponding simplicial set for `F'` and the S-construction for `P₂`. -/
private def toPullback : chainLifts P P₂ G hG ⟶
    pullback (chainLiftsChain P₁ P₃ F' hF') (mapDiagonal P₂ P₃ G' hG') :=
  pullback.lift (liftsSquare η hF hG hF' hG') (chainLiftsChain P P₂ G hG)
    (liftsSquare_chain η hF hG hF' hG')

variable (h : IsArtinReesLocalization P P₂ G) (h' : IsArtinReesLocalization P₁ P₃ F')
  (hK : PreservesFlags (killed P G) (killed P₁ F') F)

/-- The flags of killed objects over the first vertex of a chain. -/
private lemma vertexInc_liftsSquare {n : ℕ} (S : Fin (n + 1) ⥤ Core (SLevel P₂ n)) :
    vertexInc (P := P) (F := G) (S.obj 0).of h.zero 0 ≫ partsToLifts hG S ≫
        liftsSquare η hF hG hF' hG' =
      mapFlags F hK ≫ vertexInc (P := P₁) (F := F')
        ((S ⋙ (mapLevel P₂ P₃ G' hG' n).core).obj 0).of h'.zero 0 ≫
          partsToLifts hF' (S ⋙ (mapLevel P₂ P₃ G' hG' n).core) := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun A => ?_)
  let A' : SLevel (killed P G) k.unop.len := A
  let B : SLevel (killed P₁ F') k.unop.len := ⟨A'.obj ⋙ F, hK _ _ A'.property⟩
  refine ChainLift.ext_iso rfl (fun i => rfl) fun i => ?_
  refine Core.hom_ext (ObjectProperty.hom_ext _ ?_)
  ext a
  exact (isZero_killedFlag B a).eq_of_src _ _

include h h' in
/-- The comparison with the pullback is an equivalence over every simplex, hence an equivalence. -/
private theorem realizationEquiv_toPullback (hE : SSet.RealizationEquiv (mapFlags F hK)) :
    SSet.RealizationEquiv (toPullback η hF hG hF' hG') := by
  let p := chainLiftsChain P₁ P₃ F' hF'
  let g := mapDiagonal P₂ P₃ G' hG'
  let c := toPullback η hF hG hF' hG'
  have hc₁ : c ≫ pullback.fst p g = liftsSquare η hF hG hF' hG' := pullback.lift_fst _ _ _
  have hc : c ≫ pullback.snd p g = chainLiftsChain P P₂ G hG := pullback.lift_snd _ _ _
  refine SSet.realizationEquiv_of_parts c (pullback.snd p g) fun n σ => ?_
  obtain ⟨S, rfl⟩ : ∃ S : (diagonal P₂) _⦋n⦌, σ = SSet.yonedaEquiv.symm S :=
    ⟨SSet.yonedaEquiv σ, (Equiv.symm_apply_apply _ _).symm⟩
  let S₂ : Fin (n + 1) ⥤ Core (SLevel P₂ n) := S
  let S₃ : Fin (n + 1) ⥤ Core (SLevel P₃ n) := S₂ ⋙ (mapLevel P₂ P₃ G' hG' n).core
  have hS : SSet.yonedaEquiv.symm S ≫ g = SSet.yonedaEquiv.symm S₃ :=
    SSet.yonedaEquiv_symm_comp _ _
  -- The part over the simplex on the side of `P`.
  have sq : IsPullback (partsToLifts (P := P) (F := G) hG S₂) (flagPartsProj P G (S₂.obj 0).of)
      (c ≫ pullback.snd p g) (SSet.yonedaEquiv.symm S) := by
    rw [hc]; exact isPullback_partsToLifts hG S₂
  -- The part over the simplex on the side of `P₁`.
  have sq₃ := isPullback_partsToLifts (P := P₁) (F := F') hF' S₃
  let b : flagParts P₁ F' (S₃.obj 0).of ⟶ pullback p g :=
    pullback.lift (partsToLifts hF' S₃) (flagPartsProj P₁ F' _ ≫ SSet.yonedaEquiv.symm S)
      (by rw [Category.assoc, hS]; exact sq₃.w)
  have sq' : IsPullback b (flagPartsProj P₁ F' (S₃.obj 0).of) (pullback.snd p g)
      (SSet.yonedaEquiv.symm S) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst p g) (h₂₂ := g) (v₁₃ := p) ?_
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback p g)
    rw [pullback.lift_fst, hS]
    exact sq₃
  let i := vertexInc (P := P) (F := G) (S₂.obj 0).of h.zero 0
  let i' := vertexInc (P := P₁) (F := F') (S₃.obj 0).of h'.zero 0
  have e : (i ≫ sq.isoPullback.hom) ≫ pullback.map (c ≫ pullback.snd p g)
      (SSet.yonedaEquiv.symm S) (pullback.snd p g) (SSet.yonedaEquiv.symm S) c (𝟙 _) (𝟙 _)
        (Category.comp_id _) (by simp) = mapFlags F hK ≫ i' ≫ sq'.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, ← Category.assoc sq.isoPullback.hom,
        sq.isoPullback_hom_fst, Category.assoc, Category.assoc, sq'.isoPullback_hom_fst]
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, hc₁, Category.assoc, Category.assoc, pullback.lift_fst]
        exact vertexInc_liftsSquare η hF hG hF' hG' h h' hK S₂
      · rw [Category.assoc, Category.assoc, hc, Category.assoc, Category.assoc, pullback.lift_snd,
          (isPullback_partsToLifts (P := P) (F := G) hG S₂).w]
        rfl
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc,
        sq.isoPullback_hom_snd, Category.assoc, Category.assoc, sq'.isoPullback_hom_snd]
      rfl
  refine ((realizationEquiv_vertexInc hG h _ 0).comp (.of_isIso sq.isoPullback.hom)).of_comp_left ?_
  rw [e]
  exact hE.comp ((realizationEquiv_vertexInc hF' h' _ 0).comp (.of_isIso _))

include η h h' in
/-- **Homotopy pullback squares of S-constructions.** Consider exact functors `F : C ⥤ D₁`,
`F' : D₁ ⥤ D₃`, `G : C ⥤ D₂` and `G' : D₂ ⥤ D₃` between abelian categories with `F ⋙ F' ≅ G ⋙ G'`,
which send the objects of `P`, `P₁` and `P₂` to objects of `P₁`, `P₂` and `P₃`. Suppose that `G` and
`F'` satisfy `IsArtinReesLocalization` and that the map given by `F`, from the simplicial set of
exact flags of objects killed by `G` to that of exact flags of objects killed by `F'`, realizes to a
homotopy equivalence. Then the realization of the S-construction for `P` is homotopy equivalent to
the homotopy pullback of the maps induced by `F'` and `G'`, by a homotopy equivalence whose
composite with the projections is homotopic to the maps induced by `F` and `G`. -/
theorem overEquiv_pathPullback (hE : SSet.RealizationEquiv (mapFlags F hK)) :
    SSet.OverEquiv ((SSet.toTop.map (mapDiagonal P P₁ F hF)).hom.prodMk
        (SSet.toTop.map (mapDiagonal P P₂ G hG)).hom)
      (SSet.Internal.pathPullbackPair (SSet.toTop.map (mapDiagonal P₁ P₃ F' hF'))
        (SSet.toTop.map (mapDiagonal P₂ P₃ G' hG'))) := by
  let p := chainLiftsChain P₁ P₃ F' hF'
  let g := mapDiagonal P₂ P₃ G' hG'
  let c := toPullback η hF hG hF' hG'
  have hc₁ : c ≫ pullback.fst p g = liftsSquare η hF hG hF' hG' := pullback.lift_fst _ _ _
  have hc₂ : c ≫ pullback.snd p g = chainLiftsChain P P₂ G hG := pullback.lift_snd _ _ _
  let f := mapDiagonal P P₁ F hF
  let a : diagonal P ⟶ chainLifts P P₂ G hG := chainToLift h.iso G hG
  let a' : diagonal P₁ ⟶ chainLifts P₁ P₃ F' hF' := chainToLift h'.iso F' hF'
  have hflag := realizationEquiv_chainLiftsFlag P₁ P₃ F' hF'
  have ha : SSet.RealizationEquiv a := (realizationEquiv_chainLiftsFlag P P₂ G hG).of_comp_right
    (realizationEquiv_rowMap h.iso)
  have ha' : SSet.RealizationEquiv a' := hflag.of_comp_right (realizationEquiv_rowMap h'.iso)
  -- The two ways around the square agree up to homotopy.
  have hsq : (SSet.toTop.map (a ≫ liftsSquare η hF hG hF' hG')).hom.Homotopic
      (SSet.toTop.map (f ≫ a')).hom := by
    refine hflag.homotopic_of_comp_eq ?_
    exact rowMap_mapFlags F hF h.iso h'.iso
  obtain ⟨t, ht⟩ := ha.comp (realizationEquiv_toPullback η hF hG hF' hG' h h' hK hE)
  refine SSet.Internal.overEquiv_of_left ha' (chainToLift_chain h'.iso F' hF') ?_
  refine SSet.Internal.overEquiv_trans ⟨t, ?_⟩
    (SSet.Internal.overEquiv_pullback (isRealizationFibration_chainLiftsChain hF' h') g)
  have e : (SSet.Internal.pullbackPair p g).comp t.toFun =
      (SSet.toTop.map (a ≫ liftsSquare η hF hG hF' hG')).hom.prodMk
        (SSet.toTop.map (mapDiagonal P P₂ G hG)).hom := by
    rw [ht]
    refine ContinuousMap.ext fun z => Prod.ext ?_ ?_
    · change SSet.toTop.map (pullback.fst p g) (SSet.toTop.map (a ≫ c) z) = _
      rw [← SSet.toTop.map_comp_apply, Category.assoc, hc₁]
      rfl
    · change SSet.toTop.map (pullback.snd p g) (SSet.toTop.map (a ≫ c) z) = _
      rw [← SSet.toTop.map_comp_apply, Category.assoc, hc₂, chainToLift_chain]
      rfl
  rw [e]
  refine .prodMk ?_ (.refl _)
  rwa [Functor.map_comp SSet.toTop f, TopCat.hom_comp] at hsq

end MathlibExt.AlgebraicGeometry.WaldhausenExactFlags.Internal
