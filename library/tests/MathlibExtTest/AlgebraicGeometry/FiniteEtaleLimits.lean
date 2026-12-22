/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FiniteEtaleLimits

/-! # Tests for finite limits of finite étale coverings -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius

universe u

local instance (X : Scheme.{u}) : HasFiniteLimits (FiniteEtaleOver X) :=
  (FiniteEtaleOver.finiteLimits X).1

local instance (X : Scheme.{u}) :
    PreservesFiniteLimits (MorphismProperty.Over.forget finiteEtale ⊤ X) :=
  (FiniteEtaleOver.finiteLimits X).2

variable {X : Scheme.{u}}

-- The fibre product of coverings is the fibre product of the underlying schemes over `X`.
example {Y Y' Z : FiniteEtaleOver X} (f : Y ⟶ Z) (g : Y' ⟶ Z) :
    (MorphismProperty.Over.forget finiteEtale ⊤ X).obj (pullback f g) ≅
      pullback ((MorphismProperty.Over.forget finiteEtale ⊤ X).map f)
        ((MorphismProperty.Over.forget finiteEtale ⊤ X).map g) :=
  PreservesPullback.iso _ f g

-- Equalizers of two morphisms of coverings exist.
example {Y Z : FiniteEtaleOver X} (f g : Y ⟶ Z) : HasEqualizer f g := inferInstance

-- The identity of `X` is a terminal covering.
example (X : Scheme.{u}) : IsTerminal (MorphismProperty.Over.mk (P := finiteEtale) ⊤ (𝟙 X)
    ⟨inferInstanceAs (IsFinite (𝟙 X)), inferInstanceAs (Etale (𝟙 X))⟩) :=
  haveI : (finiteEtale : MorphismProperty Scheme.{u}).IsMultiplicative :=
    MorphismProperty.IsMultiplicative.inf
  MorphismProperty.Over.mkIdTerminal _ X

-- The second projection of a fibre product along a finite étale morphism is finite étale.
example {A B C : Scheme.{u}} (f : A ⟶ C) (g : B ⟶ C) (hf : finiteEtale f) :
    finiteEtale (pullback.snd f g) :=
  haveI : (finiteEtale : MorphismProperty Scheme.{u}).IsStableUnderBaseChange :=
    MorphismProperty.IsStableUnderBaseChange.inf
  MorphismProperty.pullback_snd f g hf

-- A morphism of coverings is itself finite étale on the underlying schemes.
example {Y Z : FiniteEtaleOver X} (f : Y ⟶ Z) : finiteEtale f.left :=
  finiteEtale_hasOfPostcompProperty.of_postcomp f.left Z.hom Z.prop
    ((Over.w f.hom).symm ▸ Y.prop)

-- The terminal covering and the fibre product of two coverings, from the whole-page statement.
example (X : Scheme.{u}) : ∃ h : finiteEtale (𝟙 X),
    Nonempty (IsTerminal (MorphismProperty.Over.mk ⊤ (𝟙 X) h : FiniteEtaleOver X)) :=
  (FiniteEtaleOver.finiteLimits_terminal_pullback X).1

-- The explicit fibre-product square shows that every cospan of coverings has a fibre product.
example {Y Y' Z : FiniteEtaleOver X} (f : Y ⟶ Z) (g : Y' ⟶ Z) : HasPullback f g := by
  obtain ⟨_h, p₁, p₂, -, -, w, ⟨hl⟩⟩ :=
    (FiniteEtaleOver.finiteLimits_terminal_pullback X).2.1 f g
  exact ⟨⟨⟨_, hl⟩⟩⟩
