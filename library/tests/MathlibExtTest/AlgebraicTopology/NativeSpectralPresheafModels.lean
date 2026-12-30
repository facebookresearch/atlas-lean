/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.NativeSpectralPresheafModels

open CategoryTheory CategoryTheory.MonoidalCategory
open MathlibExt.SpectraSource MathlibExt.AlgebraicTopology.NativeSpectralPresheafModels

variable {C : Type} [EnrichedCategory SymmetricSpectrum C] {E F : RawPresheaf C}

/-- Every family compatible with the source actions gives a presheaf morphism. -/
example (u : ∀ c, value C E c ⟶ value C F c)
    (hu : ∀ c d, action C E c d ≫ u c = (u d ▷ (c ⟶[SymmetricSpectrum] d)) ≫ action C F c d) :
    ∃ f : E ⟶ F, ∀ c, mapComponent C f c = u c :=
  ⟨⟨u, hu⟩, fun _ => rfl⟩

/-- Failure of the action equation at one pair rules out the whole family. -/
example (u : ∀ c, value C E c ⟶ value C F c) (c d : C)
    (h : action C E c d ≫ u c ≠ (u d ▷ (c ⟶[SymmetricSpectrum] d)) ≫ action C F c d) :
    ¬ ∃ f : E ⟶ F, ∀ c, mapComponent C f c = u c := by
  rintro ⟨f, hf⟩
  apply h
  simpa only [hf] using mapComponent_naturality C f c d
