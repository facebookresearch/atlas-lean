/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FiniteEtaleLimits
public import MathlibExt.AlgebraicGeometry.FiniteEtaleCoproducts
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Monomorphisms of finite étale coverings

Over a scheme `X`, a morphism `i : Y' ⟶ Y` of finite étale coverings of `X` is a monomorphism of
finite étale coverings exactly when its underlying morphism of schemes is an open immersion with
closed image, that is, an isomorphism of `Y'` onto an open and closed subscheme of `Y`. The open
subscheme of `Y` on the complement of that image is then again finite étale over `X`, and `Y` is
the coproduct of `Y'` and that complement among finite étale coverings of `X`, with coprojections
`i` and the inclusion of the complement (`FiniteEtaleOver.mono_iff_and_isColimit`).

Source: The Stacks Project, the proof of Lemma 58.5.5
([Tag 0BNB](https://stacks.math.columbia.edu/tag/0BNB)), for a monomorphism of finite étale
coverings being the inclusion of an open and closed subscheme.
-/

public section

open CategoryTheory Limits
open _root_.AlgebraicGeometry

universe u

namespace MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius

namespace FiniteEtaleOver

variable {X : Scheme.{u}}

-- The underlying morphism of schemes of a morphism of coverings is finite étale, by cancellation.
private lemma finiteEtale_left {Y' Y : FiniteEtaleOver X} (i : Y' ⟶ Y) : finiteEtale i.left :=
  finiteEtale_hasOfPostcompProperty.of_postcomp i.left Y.hom Y.prop
    ((Over.w ((MorphismProperty.Over.forget finiteEtale ⊤ X).map i)).symm ▸ Y'.prop)

-- A monomorphism of coverings is a monomorphism of schemes: the functor to schemes preserves
-- fibre products.
private lemma mono_left {Y' Y : FiniteEtaleOver X} (i : Y' ⟶ Y) [Mono i] : Mono i.left := by
  have := (finiteLimits X).2
  exact (MorphismProperty.Over.forget finiteEtale ⊤ X ⋙ Over.forget X).map_mono i

-- If `i.left` is a monomorphism (for example an open immersion), `i` is a monomorphism: the
-- functor to schemes is faithful.
private lemma mono_of_isOpenImmersion {Y' Y : FiniteEtaleOver X} (i : Y' ⟶ Y)
    [Mono i.left] : Mono i :=
  (MorphismProperty.Over.forget finiteEtale ⊤ X ⋙ Over.forget X).mono_of_mono_map
    (inferInstanceAs (Mono i.left))

-- An open subscheme of a covering with closed underlying set is finite étale over `X`: its
-- inclusion is a closed immersion, hence finite, and an open immersion, hence étale.
private lemma finiteEtale_ι_comp {Y : FiniteEtaleOver X} (V : Y.left.Opens)
    (hV : IsClosed (V : Set Y.left)) : finiteEtale (V.ι ≫ Y.hom) := by
  have : IsFinite Y.hom := Y.prop.1
  have : Etale Y.hom := Y.prop.2
  have : IsClosedImmersion V.ι := IsClosedImmersion.of_isPreimmersion V.ι (by rwa [V.range_ι])
  exact ⟨inferInstance, inferInstance⟩

/-- **Monomorphisms of finite étale coverings.** Let `X` be a scheme and `i : Y' ⟶ Y` a morphism
of finite étale coverings of `X`, with underlying morphism of schemes `i.left : Y' ⟶ Y`.

* `i` is a monomorphism of finite étale coverings of `X` if and only if `i.left` is an open
  immersion whose image is closed in `Y`, that is, an isomorphism of `Y'` onto an open and closed
  subscheme of `Y`.
* If `i` is a monomorphism, there is an open subscheme `V` of `Y` whose underlying set is the
  complement of the image of `i.left`, such that `V ⟶ Y ⟶ X` is finite étale, and `Y` is the
  coproduct of `Y'` and `V` in the category of finite étale coverings of `X`, with coprojections
  `i` and the inclusion of `V` into `Y`. So `i` induces an isomorphism onto a direct summand of
  `Y`, in the form of the field `monoInducesIsoOnDirectSummand` of
  `CategoryTheory.PreGaloisCategory`.

Source: The Stacks Project, the proof of Lemma 58.5.5
([Tag 0BNB](https://stacks.math.columbia.edu/tag/0BNB)), for one direction of the first item: a
monomorphism of finite étale coverings is the inclusion of an open and closed subscheme. The
converse, the finite étaleness of the complement and the coproduct decomposition are derived here.
-/
theorem mono_iff_and_isColimit {Y' Y : FiniteEtaleOver X} (i : Y' ⟶ Y) :
    (Mono i ↔ IsOpenImmersion i.left ∧ IsClosed (Set.range i.left)) ∧
    (Mono i → ∃ (V : Y.left.Opens) (h : finiteEtale (V.ι ≫ Y.hom)),
      (V : Set Y.left) = (Set.range i.left)ᶜ ∧
      Nonempty (IsColimit (BinaryCofan.mk i
        (MorphismProperty.Over.homMk V.ι rfl trivial :
          MorphismProperty.Over.mk ⊤ (V.ι ≫ Y.hom) h ⟶ Y)))) := by
  -- A monomorphism of coverings is a monomorphism of schemes, which is flat and locally of finite
  -- presentation, hence an open immersion; it is finite, hence closed.
  have key : Mono i → IsOpenImmersion i.left ∧ IsClosed (Set.range i.left) := by
    intro hi
    have := mono_left i
    obtain ⟨hf, he⟩ := finiteEtale_left i
    have : IsOpenImmersion i.left := IsOpenImmersion.of_flat_of_mono i.left
    exact ⟨this, Set.image_univ (f := i.left) ▸ i.left.isClosedMap _ isClosed_univ⟩
  refine ⟨⟨key, fun ⟨_, _⟩ ↦ mono_of_isOpenImmersion i⟩, fun hi ↦ ?_⟩
  obtain ⟨hopen, hclosed⟩ := key hi
  -- The complement of the open and closed image is open and closed.
  let V : Y.left.Opens := ⟨(Set.range i.left)ᶜ, hclosed.isOpen_compl⟩
  have hV : IsClosed (V : Set Y.left) := i.left.isOpenEmbedding.isOpen_range.isClosed_compl
  refine ⟨V, finiteEtale_ι_comp V hV, rfl, ?_⟩
  -- The two open immersions have complementary images, so they make `Y` a coproduct of schemes;
  -- the functor to schemes reflects this colimit.
  have hc : IsCompl i.left.opensRange V.ι.opensRange := by
    rw [V.opensRange_ι]
    constructor
    · rw [disjoint_iff]
      ext x
      simp [V, Scheme.Hom.opensRange]
    · rw [codisjoint_iff]
      ext x
      simp [V, Scheme.Hom.opensRange]
  obtain ⟨hS⟩ := nonempty_isColimit_binaryCofanMk_of_isCompl i.left V.ι hc
  exact ⟨isColimitOfReflects (MorphismProperty.Over.forget finiteEtale ⊤ X ⋙ Over.forget X)
    (BinaryCofan.isColimitMapCoconeEquiv.symm hS)⟩

end FiniteEtaleOver

end MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius
