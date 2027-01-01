/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VeryGeneralPoints
import Mathlib.Analysis.Complex.Cardinality

/-!
# Tests for very general points

Countably many closed subsets of an irreducible scheme, locally of finite type over an uncountable
field and different from the scheme, do not contain all its closed points. So if every closed point
of a complex variety lies in one of the closed subsets of a sequence, one of them is the whole
variety.
-/

@[expose] public section

open AlgebraicGeometry

universe u

-- Countably many proper closed subsets do not contain all closed points.
example {k : Type u} [Field k] [Uncountable k] {X : Scheme.{u}} [IrreducibleSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {𝒞 : Set (Set X)} (h𝒞 : 𝒞.Countable)
    (h : ∀ C ∈ 𝒞, IsClosed C ∧ C ≠ Set.univ) : ¬closedPoints X ⊆ ⋃₀ 𝒞 := fun h₁ ↦ by
  obtain ⟨x, hx₁, hx⟩ := (dense_setOf_isClosed_and_forall_notMem f h𝒞 h).nonempty
  obtain ⟨C, hC, hxC⟩ := h₁ hx₁
  exact hx C hC hxC

-- If every closed point of a complex variety lies in some `C n`, then some `C n` is the variety.
example {X : Scheme.{0}} [IrreducibleSpace X] (f : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType f]
    (C : ℕ → Set X) (hC : ∀ n, IsClosed (C n)) (h : closedPoints X ⊆ ⋃ n, C n) :
    ∃ n, C n = Set.univ := by
  have : Uncountable ℂ := Set.not_countable_univ_iff.1 not_countable_complex
  by_contra! h₁
  obtain ⟨x, hx₁, hx⟩ := (dense_setOf_isClosed_and_forall_notMem f (Set.countable_range C) (by
    rintro _ ⟨n, rfl⟩
    exact ⟨hC n, h₁ n⟩)).nonempty
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (h hx₁)
  exact hx _ ⟨n, rfl⟩ hn
