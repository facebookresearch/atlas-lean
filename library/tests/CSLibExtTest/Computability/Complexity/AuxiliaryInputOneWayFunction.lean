/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.AuxiliaryInputOneWayFunction
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# Tests for auxiliary-input one-way functions

These examples test the empty-input, empty-output family against the empty class (positive) and
the singleton class containing `emptyAdversary` (negative).
-/

namespace CSLibExtTest.Computability.Complexity.AuxiliaryInputOneWayFunction

open Cslib.Complexity Cslib.Complexity.Classes

/-- The adversary with no coins that outputs the empty bitstring. -/
private def emptyAdversary : (ℕ → ℕ) × (List Bool × List Bool × List Bool → List Bool) :=
  (fun _ => 0, fun _ => [])

/-- Against the empty class, the constant family is an auxiliary-input one-way function. -/
example : IsAuxiliaryInputOneWayFunction 0 (fun _ _ => []) ∅ :=
  ⟨⟨fun _ => [], isPolyTime_const [], fun _ _ => rfl⟩, fun _ hA => (Set.notMem_empty _ hA).elim⟩

/-- Against a class containing an adversary, the constant family is not an auxiliary-input one-way
function. -/
example : ¬ IsAuxiliaryInputOneWayFunction 0 (fun _ _ => []) {emptyAdversary} := by
  rintro ⟨-, h⟩
  obtain ⟨ε, hε, N, hN⟩ := h emptyAdversary rfl
  obtain ⟨N', hN'⟩ := hε 1
  obtain ⟨n, hNn, hN'n, h2n⟩ : ∃ n, N ≤ n ∧ N' ≤ n ∧ 2 ≤ n :=
    ⟨max (max N N') 2, by omega, by omega, by omega⟩
  obtain ⟨z, -, hlt⟩ := hN n hNn
  have hle := hN' n hN'n
  have h2 : (2 : ℚ) ≤ n := by exact_mod_cast h2n
  simp [emptyAdversary, Set.ncard_univ] at hlt
  have : (1 : ℚ) / (n : ℚ) ^ 1 < 1 := by
    rw [pow_one, div_lt_one (by linarith)]
    linarith
  linarith

end CSLibExtTest.Computability.Complexity.AuxiliaryInputOneWayFunction
