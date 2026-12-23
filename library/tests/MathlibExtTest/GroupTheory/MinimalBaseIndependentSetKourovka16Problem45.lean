/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MinimalBaseIndependentSetKourovka16Problem45

/-!
# Tests for minimal bases and independent sets
-/

open MathlibExt.GroupTheory.MinimalBaseIndependentSetKourovka16Problem45Wanted

variable {G Ω : Type} [Group G] [MulAction G Ω]

-- Only faithful actions have bases.
example {g : G} (hg : g ≠ 1) (h : ∀ ω : Ω, g • ω = ω) (B : Finset Ω) : ¬ IsBase G Ω B :=
  fun hB ↦ hg (hB g fun ω _ ↦ h ω)

-- In the regular action of a nontrivial group, each point is a minimal base.
example [Nontrivial G] (x : G) : IsMinimalBase G G {x} := by
  refine ⟨fun g hg ↦ by simpa using hg x, fun y hy hB ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain rfl := Finset.mem_singleton.1 hy
  exact hg (hB g (by simp))

-- A single element is independent exactly when it is not the identity.
example (g : G) : IsIndependent ({g} : Finset G) ↔ g ≠ 1 := by
  simp [IsIndependent]

-- The refutation gives a finite group with different maxima.
example : ∃ (G : Type) (_ : Group G) (_ : Finite G),
    maxMinimalBaseSize G ≠ maxIndependentSize G := by
  by_contra! h
  exact maxMinimalBaseSizeEqMaxIndependentSize_refuted fun G _ hG ↦ h G _ hG
