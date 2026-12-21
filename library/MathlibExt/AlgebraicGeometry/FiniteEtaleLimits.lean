/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius
public import Mathlib.CategoryTheory.Limits.MorphismProperty

/-!
# Finite limits of finite étale coverings

Over a scheme `X`, the category of finite étale coverings of `X` has finite limits, and the
inclusion into schemes over `X` preserves them: the terminal object is `𝟙 X`, and the fibre product
of coverings is the fibre product of schemes. This rests on three properties of finite étale
morphisms, stated here as named theorems: stability under base change, stability under composition
together with the identities, and cancellation.

Source: The Stacks Project, [Tag 0BN9](https://stacks.math.columbia.edu/tag/0BN9) (Lemma 58.5.2,
finite limits) and [Tag 0BNA](https://stacks.math.columbia.edu/tag/0BNA) (Remark 58.5.3, item 2,
the functor to schemes over `X` commutes with finite limits).
-/

public section

open CategoryTheory Limits
open _root_.AlgebraicGeometry

universe u

namespace MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius

/-- Finite étale morphisms of schemes are stable under base change.
Named form of the instance fact, for local use with `have` or `haveI`. -/
theorem finiteEtale_isStableUnderBaseChange :
    (finiteEtale : MorphismProperty Scheme.{u}).IsStableUnderBaseChange :=
  MorphismProperty.IsStableUnderBaseChange.inf

/-- Finite étale morphisms of schemes contain the identities and are stable under composition.
Named form of the instance fact, for local use with `have` or `haveI`. -/
theorem finiteEtale_isMultiplicative :
    (finiteEtale : MorphismProperty Scheme.{u}).IsMultiplicative :=
  MorphismProperty.IsMultiplicative.inf

/-- Cancellation for finite étale morphisms: if `g` and `f ≫ g` are finite étale, so is `f`. -/
theorem finiteEtale_hasOfPostcompProperty :
    (finiteEtale : MorphismProperty Scheme.{u}).HasOfPostcompProperty finiteEtale where
  of_postcomp f g hg hfg := by
    have : IsFinite g := hg.1
    have : Etale g := hg.2
    have : IsFinite (f ≫ g) := hfg.1
    have : Etale (f ≫ g) := hfg.2
    exact ⟨IsFinite.of_comp f g, Etale.of_comp f g⟩

namespace FiniteEtaleOver

/-- **FÉt_X has finite limits, preserved by the inclusion.** The category of finite étale coverings
of `X` has finite limits, and the inclusion into schemes over `X` preserves them. -/
theorem finiteLimits (X : Scheme.{u}) :
    HasFiniteLimits (FiniteEtaleOver X) ∧
      PreservesFiniteLimits (MorphismProperty.Over.forget finiteEtale ⊤ X) := by
  have := finiteEtale_isStableUnderBaseChange.{u}
  have := finiteEtale_isMultiplicative.{u}
  have := finiteEtale_hasOfPostcompProperty.{u}
  exact ⟨MorphismProperty.Over.hasFiniteLimits finiteEtale X, inferInstance⟩

/-- **Finite limits of finite étale coverings.** Let `X` be a scheme and `FiniteEtaleOver X` the
category of finite étale morphisms `Y ⟶ X`, with morphisms over `X`.

* The identity `𝟙 X` is finite étale, and as an object of `FiniteEtaleOver X` it is terminal.
* For morphisms `f : Y ⟶ Z` and `g : Y' ⟶ Z` of finite étale coverings of `X`, the fibre product
  of schemes `Y ×_Z Y'` (`pullback f.left g.left`), with the morphism `Y ×_Z Y' ⟶ Y ⟶ X`, is finite
  étale over `X`; its two projections are morphisms of coverings `p₁` to `Y` and `p₂` to `Y'` with
  `p₁ ≫ f = p₂ ≫ g`, and the square they form is a fibre product of `f` and `g` in
  `FiniteEtaleOver X`.
* Hence `FiniteEtaleOver X` has all finite limits, and the inclusion of `FiniteEtaleOver X` into
  the category of schemes over `X` preserves them.

Source: The Stacks Project, Lemma 58.5.2 ([Tag 0BN9](https://stacks.math.columbia.edu/tag/0BN9)),
the finite limits and their proof (the final object `X` and fibre products of schemes finite étale
over `X`), and Remark 58.5.3 ([Tag 0BNA](https://stacks.math.columbia.edu/tag/0BNA)), item 2 (the
functor to schemes over `X` commutes with finite limits). -/
theorem finiteLimits_terminal_pullback (X : Scheme.{u}) :
    (∃ h : finiteEtale (𝟙 X),
      Nonempty (IsTerminal (MorphismProperty.Over.mk ⊤ (𝟙 X) h : FiniteEtaleOver X))) ∧
    (∀ {Y Y' Z : FiniteEtaleOver X} (f : Y ⟶ Z) (g : Y' ⟶ Z),
      ∃ h : finiteEtale (pullback.fst f.left g.left ≫ Y.hom),
        ∃ (p₁ : (MorphismProperty.Over.mk ⊤ _ h : FiniteEtaleOver X) ⟶ Y)
          (p₂ : (MorphismProperty.Over.mk ⊤ _ h : FiniteEtaleOver X) ⟶ Y'),
          p₁.left = pullback.fst f.left g.left ∧ p₂.left = pullback.snd f.left g.left ∧
          ∃ w : p₁ ≫ f = p₂ ≫ g, Nonempty (IsLimit (PullbackCone.mk p₁ p₂ w))) ∧
    HasFiniteLimits (FiniteEtaleOver X) ∧
      PreservesFiniteLimits (MorphismProperty.Over.forget finiteEtale ⊤ X) := by
  have := finiteEtale_isStableUnderBaseChange.{u}
  have := finiteEtale_isMultiplicative.{u}
  refine ⟨⟨MorphismProperty.id_mem _ X, ⟨MorphismProperty.Over.mkIdTerminal _ X⟩⟩,
    fun {Y Y' Z} f g ↦ ?_, finiteLimits X⟩
  -- The first projection is a base change of `g.left`, finite étale by cancellation, so its
  -- composite with `Y ⟶ X` is finite étale.
  have hf' : f.left ≫ Z.hom = Y.hom :=
    Over.w ((MorphismProperty.Over.forget finiteEtale ⊤ X).map f)
  have hg' : g.left ≫ Z.hom = Y'.hom :=
    Over.w ((MorphismProperty.Over.forget finiteEtale ⊤ X).map g)
  have hg : finiteEtale g.left :=
    finiteEtale_hasOfPostcompProperty.of_postcomp g.left Z.hom Z.prop (hg' ▸ Y'.prop)
  have h : finiteEtale (pullback.fst f.left g.left ≫ Y.hom) :=
    MorphismProperty.comp_mem _ _ _ (MorphismProperty.pullback_fst f.left g.left hg) Y.prop
  have hw : pullback.snd f.left g.left ≫ Y'.hom = pullback.fst f.left g.left ≫ Y.hom := by
    rw [← hf', ← hg', pullback.condition_assoc]
  let p₁ : (MorphismProperty.Over.mk ⊤ _ h : FiniteEtaleOver X) ⟶ Y :=
    MorphismProperty.Over.homMk (pullback.fst f.left g.left) rfl trivial
  let p₂ : (MorphismProperty.Over.mk ⊤ _ h : FiniteEtaleOver X) ⟶ Y' :=
    MorphismProperty.Over.homMk (pullback.snd f.left g.left) hw trivial
  have w : p₁ ≫ f = p₂ ≫ g := by
    ext
    exact pullback.condition
  -- The functor to schemes maps the square to the fibre product of schemes and reflects limits
  -- of cospans.
  exact ⟨h, p₁, p₂, rfl, rfl, w, ⟨isLimitOfReflects
    (MorphismProperty.Over.forget finiteEtale ⊤ X ⋙ Over.forget X)
    ((PullbackCone.isLimitMapConeEquiv _ _).symm (pullbackIsPullback f.left g.left))⟩⟩

end FiniteEtaleOver

end MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius
