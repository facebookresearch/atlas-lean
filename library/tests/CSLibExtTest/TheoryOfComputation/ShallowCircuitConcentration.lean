/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.ShallowCircuitConcentration

/-!
# Tests for the shallow-circuit two-set concentration bound
-/

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates
open Cslib.ShallowCircuitConcentrationWanted

set_option autoImplicit false

/-- One gate can entangle the measured qubit with a discarded ancilla.
The two singleton outcomes have Hamming distance one in every product basis. -/
example :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (g : TwoQubitGate 2) (B : Fin 1 → Matrix.unitaryGroup (Fin 2) ℂ),
        let ρ := reducedState 1 1 (g.apply (zeroState 2))
        productBasisMass ρ B {0} * productBasisMass ρ B {1} ≤
          4 * Real.exp (-1 / (C * Real.rpow 2 c)) := by
  obtain ⟨C, c, hC, hc, h⟩ := shallow_circuit_two_set_bound
  refine ⟨C, c, hC, hc, fun g B => ?_⟩
  have hp : IsPreparedInDepth 1 (reducedState 1 1 (g.apply (zeroState 2))) 1 :=
    ⟨1, [[g]], by simp, by simp [IsLayer], rfl⟩
  have hs : ∀ x ∈ ({0} : Set (Fin 1 → Fin 2)), ∀ y ∈ ({1} : Set (Fin 1 → Fin 2)),
      (1 : ℝ) ≤ hammingDist x y := by
    intro x hx y hy
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
    have hn : 1 ≤ hammingDist (0 : Fin 1 → Fin 2) 1 :=
      hammingDist_pos.mpr (by decide)
    exact_mod_cast hn
  simpa using h 1 (by decide) 1 _ hp B {0} {1} 1 zero_le_one hs

/-- At zero separation, both sets can be the entire outcome space. -/
example (B : Fin 2 → Matrix.unitaryGroup (Fin 2) ℂ) :
    productBasisMass (reducedState 2 0 (zeroState 2)) B Set.univ ^ 2 ≤ 4 := by
  obtain ⟨C, c, _, _, h⟩ := shallow_circuit_two_set_bound
  have hp : IsPreparedInDepth 2 (reducedState 2 0 (zeroState 2)) 0 :=
    (isPreparedInDepth_zero_iff _).mpr ⟨0, rfl⟩
  simpa [pow_two] using h 2 (by decide) 0 _ hp B Set.univ Set.univ 0 le_rfl
    (fun _ _ _ _ => Nat.cast_nonneg _)

/-- Empty outcome sets allow an arbitrary separation bound, in either order. -/
example (B : Fin 1 → Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 ≤ D →
      let ρ := reducedState 1 0 (zeroState 1)
      productBasisMass ρ B ∅ * productBasisMass ρ B Set.univ ≤
          4 * Real.exp (-(D ^ 2) / C) ∧
      productBasisMass ρ B Set.univ * productBasisMass ρ B ∅ ≤
          4 * Real.exp (-(D ^ 2) / C) := by
  obtain ⟨C, c, hC, _, h⟩ := shallow_circuit_two_set_bound
  have hp : IsPreparedInDepth 1 (reducedState 1 0 (zeroState 1)) 0 :=
    (isPreparedInDepth_zero_iff _).mpr ⟨0, rfl⟩
  refine ⟨C, hC, fun D hD => ⟨?_, ?_⟩⟩
  · simpa using h 1 (by decide) 0 _ hp B ∅ Set.univ D hD (by simp)
  · simpa using h 1 (by decide) 0 _ hp B Set.univ ∅ D hD (by simp)
