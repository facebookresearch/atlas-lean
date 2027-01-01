/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.FiniteImage

open MetaMathlibExt.RegularOverpartitionDyadicDensity UpperHalfPlane CongruenceSubgroup
open ModularForm PowerSeries

-- All integral weight-two expansions of the character given by the four-factor
-- product for regularity six share a degree bound.
example : ∃ (ε : DirichletCharacter ℤ 96) (n : ℕ),
    ∀ (f : ModularForm (Gamma1 96) 2) (a : PowerSeries ℤ),
      HasNebentypus (ε.ringHomComp (Int.castRingHom ℂ)) f →
      qExpansion 1 f = PowerSeries.map (Int.castRingHom ℂ) a →
      PowerSeries.map (Int.castRingHom (ZMod 2)) a ∈ powerSpan levelThreeSeries n := by
  obtain ⟨ε, F, hF, hA⟩ := signedProduct_form (N := 96) (α := 1) (m := 1) (s := 2)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨ε, uniform_character_span (M := 32) (k := 2) ⟨5, by decide⟩ ε F hF _ hA
    (signedProduct_unit _ _ _).2⟩
