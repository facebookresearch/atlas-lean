/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.CircuitBranchingProgram

/-!
# Tests for small branching programs for bounded-fan-in circuits

* One-gate circuits: at `s = 1` the size bound `2 ^ (k * sqrt 1 * (log 1) ^ k)` collapses to `1`
  because `k ≥ 1`, so every one-gate circuit has an equivalent program with at most one query.
* A six-gate circuit on two inputs over NOT, OR, AND and a constant computes `x₀ → x₁`; the
  theorem yields a branching program agreeing with it on every assignment, of size at most
  `2 ^ (k * sqrt 6 * (log 6) ^ k)`.
-/

namespace CSLibExtTest.TheoryOfComputation.CircuitBranchingProgram

open Cslib.Complexity.Classes Cslib.CircuitBranchingProgramWanted

/-- At `s = 1` the theorem's size bound is exactly one query entry. -/
example (g : ACGate 1) (hwf : WellFormedCircuit [g]) (hmf : IsModFree [g])
    (hfan : IsFanInLeTwo [g]) :
    ∃ P : BranchingProgram 1, P.size ≤ 1 ∧ ∀ a, P.eval a = gateValue [] a g := by
  obtain ⟨k, hk, h⟩ := circuit_branching_program_size_bound
  obtain ⟨P, hsize, hc⟩ := h 1 1 [g] le_rfl rfl (by simp) hwf hmf hfan
  have hb : Real.rpow 2 ((k : ℝ) * Real.sqrt ((1 : ℕ) : ℝ) * Real.log ((1 : ℕ) : ℝ) ^ k) = 1 := by
    simp [zero_pow (Nat.one_le_iff_ne_zero.mp hk)]
  refine ⟨P, by exact_mod_cast hsize.trans hb.le, fun a => ?_⟩
  have := hc a
  exact (Option.some.inj this).symm

/-- The implication `x₀ → x₁` as `(¬x₀ ∨ x₁) ∧ true`, with six gates. -/
abbrev implCircuit : List (ACGate 2) :=
  [.var 0, .var 1, .notGate 0, .orGate [2, 1], .const true, .andGate [3, 4]]

theorem implCircuit_wellFormed : WellFormedCircuit implCircuit := by
  intro j hj a ha
  simp only [List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [gateInputs] at ha <;> omega

theorem implCircuit_modFree : IsModFree implCircuit := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

theorem implCircuit_fanIn : IsFanInLeTwo implCircuit := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem implCircuit_eval (a : Fin 2 → Bool) :
    (circuitEval implCircuit a).getLast? = some (!a 0 || a 1) := by
  cases h0 : a 0 <;> cases h1 : a 1 <;> simp [circuitEval, gateValue, h0, h1]

/-- The theorem gives a branching program for `x₀ → x₁` within its size bound. -/
example : ∃ k : ℕ, 1 ≤ k ∧ ∃ P : BranchingProgram 2,
    (P.size : ℝ) ≤ Real.rpow 2 ((k : ℝ) * Real.sqrt 6 * Real.log 6 ^ k) ∧
    ∀ a : Fin 2 → Bool, P.eval a = (!a 0 || a 1) := by
  obtain ⟨k, hk, h⟩ := circuit_branching_program_size_bound
  obtain ⟨P, hsize, hc⟩ := h 2 6 implCircuit (by norm_num) rfl (by simp)
    implCircuit_wellFormed implCircuit_modFree implCircuit_fanIn
  refine ⟨k, hk, P, by exact_mod_cast hsize, fun a => ?_⟩
  have := hc a
  rw [implCircuit_eval] at this
  exact (Option.some.inj this).symm

/-- On the concrete assignment `x₀ = true, x₁ = false` the program rejects. -/
example : ∃ P : BranchingProgram 2, P.eval ![true, false] = false ∧
    P.eval ![false, false] = true := by
  obtain ⟨_, _, h⟩ := circuit_branching_program_size_bound
  obtain ⟨P, _, hc⟩ := h 2 6 implCircuit (by norm_num) rfl (by simp)
    implCircuit_wellFormed implCircuit_modFree implCircuit_fanIn
  refine ⟨P, ?_, ?_⟩
  · have := hc ![true, false]
    rw [implCircuit_eval] at this
    simpa using this.symm
  · have := hc ![false, false]
    rw [implCircuit_eval] at this
    simpa using this.symm

end CSLibExtTest.TheoryOfComputation.CircuitBranchingProgram
