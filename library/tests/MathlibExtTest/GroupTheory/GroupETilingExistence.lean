/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupETilingExistence
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Int.Basic

/-! # Tests for existence of E-tilings -/

open MetaMathlibExt
open scoped Pointwise

-- The theorem needs no finiteness or countability assumption on the ambient group.
example {G : Type*} [Group G] (E : Finset G) (hE : E.Nonempty) :
    ∃ T : Set G, IsETiling E T ∧
      T * ((E : Set G) * (E : Set G)⁻¹) = Set.univ :=
  exists_isETiling hE

-- A prescribed center survives extension, even for a nonsymmetric shape in the infinite group ℤ.
example (g : Multiplicative ℤ) :
    ∃ T : Set (Multiplicative ℤ), g ∈ T ∧
      IsETiling ({1, Multiplicative.ofAdd 1} : Finset (Multiplicative ℤ)) T := by
  obtain ⟨T, hT, ht, _⟩ := exists_isETiling_superset
    (E := ({1, Multiplicative.ofAdd 1} : Finset (Multiplicative ℤ)))
    (by simp) (T₀ := {g}) (by simp [Set.PairwiseDisjoint, Set.Pairwise])
  exact ⟨T, hT (by simp), ht⟩

-- For singleton shapes the enlarged shape is the identity, so the centers cover the group.
example {G : Type*} [Group G] : IsETiling ({1} : Finset G) (Set.univ : Set G) := by
  obtain ⟨T, ht, hc⟩ := exists_isETiling (E := ({1} : Finset G)) (by simp)
  have hT : T = Set.univ := by simpa using hc
  exact hT ▸ ht
