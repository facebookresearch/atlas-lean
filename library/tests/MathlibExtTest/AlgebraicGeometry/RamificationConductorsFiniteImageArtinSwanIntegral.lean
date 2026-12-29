/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.RamificationConductorsExistsLowerGroupEqBot
public import MathlibExt.AlgebraicGeometry.RamificationConductorsFiniteImageArtinSwanIntegral

@[expose] public section

/-!
# Tests for the integrality of the Artin and Swan conductors

One pair of natural numbers gives the Artin and Swan conductors of a representation for every
ramification bound, and the Swan conductor is at most the Artin conductor.
-/

namespace MathlibExtTest.AlgebraicGeometry.RamificationConductorsFiniteImageArtinSwanIntegral

open ValuativeRel MathlibExt.NumberTheory.FiniteRamificationConductors
open WantedExt.AlgebraicGeometry.RamificationConductors

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Module.Finite K L] [IsGalois K L]
  (ell : ℕ) [Fact ell.Prime]
  (V : Type*) [AddCommGroup V] [Module ℚ_[ell] V] [Module.Finite ℚ_[ell] V]
  (ρ : Representation ℚ_[ell] (DecompositionGroup K L) V)

-- A bound exists, and the two natural numbers do not depend on it.
example : ∃ a s : ℕ, s ≤ a ∧ ∀ N : {N : ℕ // lowerGroup K L N = ⊥},
    artinConductor K L ell V ρ N = a ∧ swanConductor K L ell V ρ N = s := by
  obtain ⟨N, hN⟩ := exists_lowerGroup_eq_bot K L
  obtain ⟨⟨a, ha⟩, s, hs⟩ := finiteImage_artin_swan_integral K L ell V ρ N hN
  refine ⟨a, s, ?_, fun M => ⟨?_, ?_⟩⟩
  · have h := artinConductor_eq_swanConductor_add K L ell V ρ ⟨N, hN⟩
    rw [ha, hs] at h
    have h' : a = s + invariantCodimension K L ell V ρ (lowerGroup K L 0) := by exact_mod_cast h
    omega
  · rw [artinConductor_eq K L ell V ρ M ⟨N, hN⟩, ha]
  · rw [swanConductor_eq K L ell V ρ M ⟨N, hN⟩, hs]

end MathlibExtTest.AlgebraicGeometry.RamificationConductorsFiniteImageArtinSwanIntegral
