/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FiniteEtaleFibreFunctor
public import MathlibExt.AlgebraicGeometry.FiniteEtaleLimits
public import MathlibExt.AlgebraicGeometry.FiniteEtalePointsCard
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint

/-!
# The geometric fibre functor reflects isomorphisms

Let `X` be a connected scheme and `x : Spec K ⟶ X` a point of `X` with values in a separably
closed field `K`. A morphism `f` of finite étale coverings of `X` that is bijective on the lifts of
`x` is an isomorphism (`isIso_of_bijective_fibreFunctor_map`). So the fibre functors
`fibreFunctor x` and `fintypeFibreFunctor x` reflect isomorphisms
(`reflectsIsomorphisms_fibreFunctor`, `reflectsIsomorphisms_fintypeFibreFunctor`).

The morphism `f` is finite étale, so its rank `Scheme.Hom.finrank f` is locally constant. At the
image of a lift `s` of `x` to the target, the rank is the number of lifts of `x` to the source that
`f` sends to `s`, which is `1`. The locus where the rank is not `1` is clopen, and so is its image
in the connected `X`; that image would contain the point of `x`, over which every point is the
image of a lift of `x`. So the rank is `1` everywhere, and `f` is an isomorphism.

Source: The Stacks Project, Lemma 58.5.5 ([Tag 0BNB](https://stacks.math.columbia.edu/tag/0BNB)),
the last paragraph of its proof; A. Grothendieck, *Revêtements étales et groupe fondamental*
(SGA 1), Exposé V, §4, axiom (G 6).
-/

public section

open CategoryTheory Limits MonoidalCategory
open _root_.AlgebraicGeometry

universe u

namespace MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius

variable {X : Scheme.{u}} {K : Type u} [Field K]

/-- For a finite étale scheme `F` over a field `K`, the rank of its structure morphism at the point
of `Spec K` is the dimension over `K` of its ring of global sections, for the `K`-algebra structure
`F.hom.sectionsAlgebra ⊤`. -/
private lemma finrank_hom_eq_finrank_sections (F : Over (Spec (.of K))) [IsFinite F.hom]
    [Etale F.hom] (p : Spec (.of K)) :
    letI := F.hom.sectionsAlgebra ⊤
    F.hom.finrank p = Module.finrank K Γ(F.left, ⊤) := by
  let _ := F.hom.sectionsAlgebra ⊤
  have : IsAffine F.left := isAffine_of_isAffineHom F.hom
  have : Module.Finite K Γ(F.left, ⊤) := Scheme.finite_sectionsAlgebra F
  have happ : F.hom.appLE ⊤ ⊤ le_top = F.hom.appTop := by
    simp only [Scheme.Hom.appLE, TopologicalSpace.Opens.map_top, homOfLE_refl, op_id,
      CategoryTheory.Functor.map_id, Scheme.Hom.appTop]
    exact Category.comp_id _
  have hφ : CommRingCat.ofHom (algebraMap K Γ(F.left, ⊤)) =
      (Scheme.ΓSpecIso (.of K)).inv ≫ F.hom.appTop := by
    rw [← happ]
    rfl
  -- `F.hom` is `Spec` of the structure map of the global sections, up to `F.left ≅ Spec Γ(F)`.
  have hfac : F.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K Γ(F.left, ⊤))) =
      F.hom := by
    rw [hφ, Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc,
      Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
  have hg : Spec.map (CommRingCat.ofHom (algebraMap K Γ(F.left, ⊤))) =
      F.left.isoSpec.inv ≫ F.hom := by
    rw [← hfac, Iso.inv_hom_id_assoc]
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K Γ(F.left, ⊤)))) := by
    rw [hg]; infer_instance
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap K Γ(F.left, ⊤)))) := by
    rw [hg]; infer_instance
  -- Rewrite `F.hom` only in the rank, not in the algebra structure of the right-hand side.
  have h1 : F.hom.finrank p =
      (Spec.map (CommRingCat.ofHom (algebraMap K Γ(F.left, ⊤)))).finrank p := by
    conv_lhs => rw [← hfac]
    rw [Scheme.Hom.finrank_comp_left_of_isIso]
  rw [h1]
  refine (Scheme.Hom.finrank_SpecMap_algebraMap K Γ(F.left, ⊤) p).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free]
  rfl

/-- **The geometric fibre functor reflects isomorphisms.** Let `X` be a connected scheme and
`x : Spec K ⟶ X` a point of `X` with values in a separably closed field `K`. A morphism `f` of
finite étale coverings of `X` such that the map `(fibreFunctor x).map f` from the lifts of `x` to
the source to the lifts of `x` to the target is bijective is an isomorphism.

Source: The Stacks Project, Lemma 58.5.5
([Tag 0BNB](https://stacks.math.columbia.edu/tag/0BNB)), the last paragraph of its proof, for a
connected scheme and a geometric point, with values in an algebraically closed field; A.
Grothendieck, SGA 1, Exposé V, §4, axiom (G 6). The statement for a point with values in a
separably closed field, and the computation of the rank of `f` at the lifts of `x` as a number of
lifts, are derived here. -/
theorem isIso_of_bijective_fibreFunctor_map [ConnectedSpace X] [IsSepClosed K]
    (x : Spec (.of K) ⟶ X) {Y Z : FiniteEtaleOver X} (f : Y ⟶ Z)
    (hf : Function.Bijective ((fibreFunctor x).map f)) : IsIso f := by
  have : IsFinite Z.hom := Z.prop.1
  have : Etale Z.hom := Z.prop.2
  have hw : f.left ≫ Z.hom = Y.hom := MorphismProperty.Over.w f
  have hfe : finiteEtale f.left :=
    finiteEtale_hasOfPostcompProperty.of_postcomp f.left Z.hom Z.prop (hw ▸ Y.prop)
  have : IsFinite f.left := hfe.1
  have : Etale f.left := hfe.2
  -- At a lift `s` of `x` to the target, the rank of `f` is the number of lifts of `x` to the
  -- source over `s`, which is `1`.
  have key (s : geometricFibre x Z) : f.left.finrank (s.1 default) = 1 := by
    let F : Over (Spec (.of K)) := Over.mk (pullback.snd f.left s.1)
    have : IsFinite F.hom := inferInstanceAs (IsFinite (pullback.snd f.left s.1))
    have : Etale F.hom := inferInstanceAs (Etale (pullback.snd f.left s.1))
    rw [← Scheme.Hom.finrank_pullback_snd f.left s.1 default]
    change F.hom.finrank default = 1
    rw [finrank_hom_eq_finrank_sections F, ← Scheme.natCard_points_eq_finrank F,
      Nat.card_eq_one_iff_unique]
    have hpt (t : 𝟙_ (Over (Spec (.of K))) ⟶ F) :
        t.left ≫ pullback.snd f.left s.1 = 𝟙 _ := Over.w t
    have hY (t : 𝟙_ (Over (Spec (.of K))) ⟶ F) :
        (t.left ≫ pullback.fst f.left s.1) ≫ Y.hom = x := by
      rw [← hw, Category.assoc, pullback.condition_assoc, reassoc_of% (hpt t), s.2]
    have hmap (t : 𝟙_ (Over (Spec (.of K))) ⟶ F) :
        (fibreFunctor x).map f ⟨_, hY t⟩ = s := by
      apply Subtype.ext
      change (t.left ≫ pullback.fst f.left s.1) ≫ f.left = s.1
      rw [Category.assoc, pullback.condition, reassoc_of% (hpt t)]
    refine ⟨⟨fun t₁ t₂ ↦ ?_⟩, ?_⟩
    · have h := hf.1 ((hmap t₁).trans (hmap t₂).symm)
      ext1
      apply pullback.hom_ext
      · exact congrArg Subtype.val h
      · rw [hpt, hpt]
    · obtain ⟨u, hu⟩ := hf.2 s
      have hu' : u.1 ≫ f.left = s.1 := congrArg Subtype.val hu
      exact ⟨Over.homMk (pullback.lift u.1 (𝟙 _) (by rw [hu', Category.id_comp]))
        (pullback.lift_snd _ _ _)⟩
  -- The locus where the rank is not `1` is clopen, and so is its image in the connected `X`;
  -- that image would contain the point of `x`, over which every point is the image of a lift.
  have hall (z : Z.left) : f.left.finrank z = 1 := by
    by_contra hz
    have : ConnectedSpace ((Functor.fromPUnit X).obj Z.right) := ‹ConnectedSpace X›
    let V : Set Z.left := {z | f.left.finrank z ≠ 1}
    have hV : IsClopen V :=
      ((Scheme.Hom.isLocallyConstant_finrank f.left).isClopen_fiber 1).compl
    have himg : IsClopen (Z.hom '' V) :=
      ⟨Scheme.Hom.isClosedMap Z.hom _ hV.isClosed, Scheme.Hom.isOpenMap Z.hom _ hV.isOpen⟩
    have huniv : Z.hom '' V = Set.univ := himg.eq_univ ⟨_, z, hz, rfl⟩
    obtain ⟨z', hz'V, hz'⟩ : x default ∈ Z.hom '' V := huniv ▸ Set.mem_univ _
    obtain ⟨l, hl, hl'⟩ := Scheme.exists_fac_of_etale_of_isSepClosed Z.hom x z' hz'
    exact hz'V (hl' ▸ key ⟨l, hl⟩)
  have : IsIso f.left := (Scheme.Hom.isIso_iff_finrank_eq f.left).2 (funext hall)
  exact ⟨⟨MorphismProperty.Over.homMk (inv f.left) (by rw [IsIso.inv_comp_eq, hw]) trivial,
    by ext1; simp, by ext1; simp⟩⟩

/-- **The geometric fibre functor reflects isomorphisms**, in functor form. For a connected scheme
`X` and a point `x : Spec K ⟶ X` with values in a separably closed field `K`, the fibre functor
`fibreFunctor x` on finite étale coverings of `X` reflects isomorphisms.

Source: The Stacks Project, Lemma 58.5.5
([Tag 0BNB](https://stacks.math.columbia.edu/tag/0BNB)), the last paragraph of its proof, for a
geometric point, with values in an algebraically closed field; A. Grothendieck, SGA 1, Exposé V,
§4, axiom (G 6). The statement for a separably closed field is derived here. -/
theorem reflectsIsomorphisms_fibreFunctor [ConnectedSpace X] [IsSepClosed K]
    (x : Spec (.of K) ⟶ X) : (fibreFunctor x).ReflectsIsomorphisms :=
  ⟨fun f hf ↦ isIso_of_bijective_fibreFunctor_map x f ((isIso_iff_bijective _).mp hf)⟩

/-- **The geometric fibre functor with values in finite sets reflects isomorphisms.** For a
connected scheme `X` and a point `x : Spec K ⟶ X` with values in a separably closed field `K`, the
fibre functor `fintypeFibreFunctor x` from finite étale coverings of `X` to finite sets reflects
isomorphisms.

Source: The Stacks Project, Lemma 58.5.5
([Tag 0BNB](https://stacks.math.columbia.edu/tag/0BNB)), the last paragraph of its proof, for a
geometric point, with values in an algebraically closed field; A. Grothendieck, SGA 1, Exposé V,
§4, axiom (G 6). The statement for a separably closed field is derived here. -/
theorem reflectsIsomorphisms_fintypeFibreFunctor [ConnectedSpace X] [IsSepClosed K]
    (x : Spec (.of K) ⟶ X) : (fintypeFibreFunctor x).ReflectsIsomorphisms :=
  ⟨fun f _ ↦ isIso_of_bijective_fibreFunctor_map x f ((isIso_iff_bijective _).mp
    (Functor.map_isIso FintypeCat.incl ((fintypeFibreFunctor x).map f)))⟩

end MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius
