/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.InverseChordReturns
import Mathlib.Tactic

/-! # Ramification, splitting, and the duplicate shift at two

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §4.3.1, Construction 4.26, p. 104. These finite enumerations
and checks of the moment formulas are supplied here; they do not test global expansion. -/

open MathlibExt.Combinatorics.InverseChord Finset Matrix

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

-- At two the translations have the same neighbor, but they are different return ports.
example : (graph 2).rot (0, some true) = (1, some false) ∧
    (graph 2).rot (0, some false) = (1, some true) ∧ (graph 2).rot (0, none) = (0, none) := by
  decide +kernel

-- Directly enumerate every length-three labeled walk over the exceptional two residues.
example : (∑ x : ZMod 2,
    (univ.filter fun w : Fin 3 → Option Bool ↦ follow 2 x 3 w = x).card) = 26 := by
  decide +kernel

-- At five there is exactly one plus-shift/inverse coincidence and one minus-shift coincidence.
example : (univ.filter fun x : ZMod 5 ↦ x⁻¹ = x + 1) = {2} ∧
    (univ.filter fun x : ZMod 5 ↦ x⁻¹ = x - 1) = {3} := by decide +kernel

example : (((graph 5).adjMatrix ^ 2) 2 2 = 5) ∧ (((graph 5).adjMatrix ^ 2) 0 0 = 3) := by
  have same : (2 : ZMod 5)⁻¹ = 2 + 1 := by decide +kernel
  have nz : (2 : ZMod 5) ≠ 0 := by decide +kernel
  have z1 : (0 : ZMod 5)⁻¹ ≠ 0 + 1 := by decide +kernel
  have z2 : (0 : ZMod 5)⁻¹ ≠ 0 - 1 := by decide +kernel
  rw [local_second, local_second]
  simp only [nz, same, z1, z2, ↓reduceIte]; norm_num; decide +kernel

example : ((graph 5).adjMatrix ^ 2).trace = 19 ∧ ((graph 7).adjMatrix ^ 2).trace = 21 ∧
    ((graph 11).adjMatrix ^ 2).trace = 41 := by
  rw [second_by_residue 5 (by decide), second_by_residue 7 (by decide),
    second_by_residue 11 (by decide)]; norm_num

-- Wraparound matters at three; changing the prime changes the discriminant-eight character.
example : ((graph 3).adjMatrix ^ 3).trace = 27 ∧ ((graph 5).adjMatrix ^ 3).trace = 21 ∧
    ((graph 7).adjMatrix ^ 3).trace = 33 := by
  rw [third 3 (by decide), third 5 (by decide), third 7 (by decide)]; norm_num

example : (((1 / 3 : ℝ) • (graph 5).adjMatrix) ^ 2).trace / 5 = 19 / 45 := by
  rw [smul_pow, trace_smul, smul_eq_mul, second_by_residue 5 (by decide)]; norm_num
