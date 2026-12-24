/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FreeAbelianComplexCharacterGroupNotLocallyCompact

open MetaMathlibExt

example : let G := Multiplicative (ℕ →₀ ℤ); letI : TopologicalSpace G := ⊥
    ¬LocallyCompactSpace (G →ₜ* ℂˣ) := by
  obtain ⟨_,_,_,h⟩ := free_abelian_complex_character_group_not_locally_compact
  exact h
