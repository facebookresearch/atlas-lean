/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.MetricWuPlanesSymmetricLine

open WuPlane

variable {Pt Ln : Type*} {S : WuStructure Pt Ln} (hS : S.IsMetricWuPlane)

-- The image contains every reflected point, and containment alone determines the line.
example {ℓ : Ln} (hℓ : ¬ S.IsIsotropic ℓ) (u : Ln) :
    ∃! v, ∀ A B, S.Inc A u → S.Sym B ℓ A → S.Inc B v := by
  obtain ⟨v, -, hv⟩ := hS.exists_isSymmetricLine hℓ u
  exact ⟨v, (hv v).mpr rfl, fun m hm ↦ (hv m).mp hm⟩

-- When the input is the mirror itself, two distinct fixed points determine the image.
example {ℓ : Ln} (hℓ : ¬ S.IsIsotropic ℓ) : S.IsSymmetricLine ℓ ℓ ℓ := by
  obtain ⟨v, hv⟩ := hS.exists_isSymmetricLine hℓ ℓ
  obtain ⟨A, B, hAB, hA, hB⟩ := hS.exists_two_points ℓ
  have contains := (hv.2 v).mpr rfl
  have e : v = ℓ := (hS.exists_unique_line A B hAB).unique
    ⟨contains A A hA (Or.inr ⟨rfl, hA⟩), contains B B hB (Or.inr ⟨rfl, hB⟩)⟩ ⟨hA, hB⟩
  exact e ▸ hv

-- A perpendicular line is preserved as a line, not necessarily pointwise.
example {ℓ u : Ln} (hℓ : ¬ S.IsIsotropic ℓ) (hu : S.Perp ℓ u) : S.IsSymmetricLine u ℓ u := by
  obtain ⟨v, hv⟩ := hS.exists_isSymmetricLine hℓ u
  suffices h : u = v by exact h ▸ hv
  apply (hv.2 u).mp
  rintro A B hAu (⟨-, M, k, -, hBk, hAk, -, hk⟩ | ⟨rfl, -⟩)
  · exact (hS.exists_unique_perp A ℓ).unique ⟨(hS.perp_comm _ _).mp hk, hAk⟩ ⟨hu, hAu⟩ ▸ hBk
  · exact hAu
