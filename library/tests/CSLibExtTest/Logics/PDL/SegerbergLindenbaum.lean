/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.PDL.SegerbergLindenbaum

/-!
# Tests for Lindenbaum's lemma for Segerberg's calculus

The set $\{\bot\}$ is not Segerberg-consistent, since $\neg(\bot \land \top)$ is a substitution
instance of a tautology. Consistency passes to subsets, and a maximal consistent set from
Lindenbaum's lemma contains every formula whose addition keeps it consistent.
-/

open Cslib.PDL

namespace CSLibExtTest.Logics.PDL.SegerbergLindenbaum

-- `{⊥}` is not Segerberg-consistent: `(⊥ ∧ ⊤) → ⊥` is an instance of a tautology.
example : ¬SegerbergConsistent ({.bot} : Set (Formula Unit Unit)) := by
  intro h
  refine segerbergConsistent_iff.mp h [.bot] (by simp) ?_
  exact .tautology (Var := Unit)
    (.imp (.and .falsum (.imp .falsum .falsum)) .falsum) (fun _ ↦ .bot)
    (fun v ↦ by simp [Cslib.Logic.PL.Proposition.heytingEval])

-- Subsets of Segerberg-consistent sets are Segerberg-consistent.
example {Γ Δ : Set (Formula Unit Unit)} (hΓΔ : Γ ⊆ Δ) (hΔ : SegerbergConsistent Δ) :
    SegerbergConsistent Γ :=
  segerbergConsistent_iff.mpr fun l hl ↦ segerbergConsistent_iff.mp hΔ l fun φ hφ ↦ hΓΔ (hl φ hφ)

-- A maximal consistent superset contains every formula whose addition keeps it consistent.
example {Γ : Set (Formula Unit Unit)} (hΓ : SegerbergConsistent Γ) :
    ∃ Δ, Γ ⊆ Δ ∧ SegerbergConsistent Δ ∧
      ∀ φ, SegerbergConsistent (insert φ Δ) → φ ∈ Δ := by
  obtain ⟨Δ, hΓΔ, hΔ, hmax⟩ := hΓ.exists_maximal
  refine ⟨Δ, hΓΔ, hΔ, fun φ hφ ↦ ?_⟩
  rw [← hmax (insert φ Δ) (Set.subset_insert φ Δ) hφ]
  exact Set.mem_insert φ Δ

end CSLibExtTest.Logics.PDL.SegerbergLindenbaum
