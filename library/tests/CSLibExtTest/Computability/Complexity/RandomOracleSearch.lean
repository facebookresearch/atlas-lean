/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.QuantumGates.CircuitSemantics
import CSLibExt.Computability.Complexity.RandomOracleSearch

/-!
# Tests for search problems relative to a random oracle

Three search problems that ignore the oracle exercise each notion both ways. In the first the only
solution of every input is the empty bitstring: it is an NP search problem, the empty circuit
finds the solution with probability one, and the algorithm that outputs the empty bitstring
without a query shows that it is not classically hard. The second has no solutions: it is an NP
search problem and classically hard, and no quantum algorithm finds a solution. In the third every
bitstring solves every input, so its solutions have unbounded length and it is not an NP search
problem.
-/

namespace CSLibExtTest.Computability.Complexity.RandomOracleSearch

open MeasureTheory Cslib.RandomOracleSearch Cslib.Complexity.Classes Cslib.SearchProblemsWanted
  Cslib.Crypto.Framework MetaMathlibExt.ComplexityTheory
open scoped ENNReal

-- The search problem whose only solution is the empty bitstring, whatever the oracle.
def emptyWitness : (List Bool → Bool) → SearchRel := fun _ _ w => w.isEmpty

-- The search problem with no solutions.
def noWitness : (List Bool → Bool) → SearchRel := fun _ _ _ => false

-- The search problem in which every bitstring solves every input.
def anyWitness : (List Bool → Bool) → SearchRel := fun _ _ _ => true

-- The first two are NP search problems relative to the oracle, decided without a query.
theorem isNPSearchProblem_emptyWitness : IsNPSearchProblem emptyWitness := by
  rw [isNPSearchProblem_iff]
  refine ⟨0, 0, fun _ => [], fun _ => true, PolyTime.const _, PolyTime.const _,
    fun H x w => ?_⟩
  simp [emptyWitness, evalOracle]

theorem isNPSearchProblem_noWitness : IsNPSearchProblem noWitness := by
  rw [isNPSearchProblem_iff]
  refine ⟨0, 0, fun _ => [], fun _ => false, PolyTime.const _, PolyTime.const _,
    fun H x w => ?_⟩
  simp [noWitness, evalOracle]

-- The third is not: its solutions are not bounded in length.
theorem not_isNPSearchProblem_anyWitness : ¬ IsNPSearchProblem anyWitness := by
  rw [isNPSearchProblem_iff]
  rintro ⟨p, q, nextQ, final, -, -, h⟩
  have hlen := ((h (fun _ => false) [] (List.replicate (p.eval 0 + 1) true)).1 rfl).1
  simp at hlen

-- The empty circuit, whose output is read as the empty bitstring, solves the first problem with
-- probability one.
theorem isQuantumlyEasy_emptyWitness : IsQuantumlyEasy emptyWitness := by
  rw [isQuantumlyEasy_iff]
  refine ⟨0, 0, fun _ => [], fun _ => [], PolyTime.const _, PolyTime.const _,
    fun x => by simp, fun x g hg => by simp at hg, fun x => ?_⟩
  have hsum : ∀ H : List Bool → Bool,
      (∑ t : Fin (2 ^ (x.length + (0 : Polynomial ℕ).eval x.length)),
        if emptyWitness H x [] = true then
          (starRingEnd ℂ (applyOracleCircuit H (x.length + (0 : Polynomial ℕ).eval x.length) []
              (bqpInitState x ((0 : Polynomial ℕ).eval x.length)) t) *
            applyOracleCircuit H (x.length + (0 : Polynomial ℕ).eval x.length) []
              (bqpInitState x ((0 : Polynomial ℕ).eval x.length)) t).re
        else 0) = 1 := by
    intro H
    simp only [emptyWitness, List.isEmpty_nil, ite_true]
    exact sqNorm_bqpInitState x _
  simp only [hsum, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one]
  exact ENNReal.div_le_of_le_mul (by norm_num)

-- Outputting the empty bitstring without a query always succeeds, so the first problem is not
-- classically hard.
theorem not_isClassicallyHard_emptyWitness : ¬ IsClassicallyHard emptyWitness := by
  rw [isClassicallyHard_iff]
  intro h
  obtain ⟨ε, hε, hle⟩ := h 0 (fun _ => PMF.pure (OracleComp.done []))
    (fun x c hc => by
      rw [PMF.support_pure, Set.mem_singleton_iff] at hc
      subst hc
      exact FreeM.isQueryBounded_pure _ _)
  have hone : ∀ x : List Bool, (1 : ℝ) ≤ ε x.length := by
    intro x
    have hmem : ∀ H : List Bool → Bool,
        (OracleComp.done [] : OracleComp (List Bool) Bool (List Bool)) ∈
          {c | emptyWitness H x (OracleComp.run H c) = true} := fun H => by
      simp [emptyWitness, OracleComp.run]
    have hint : ∫⁻ H, (PMF.pure (OracleComp.done [] : OracleComp (List Bool) Bool (List Bool))
        ).toOuterMeasure {c | emptyWitness H x (OracleComp.run H c) = true} ∂uniformOracle = 1 := by
      simp only [PMF.toOuterMeasure_pure_apply, hmem, ite_true, lintegral_const, measure_univ,
        mul_one]
    have := hle x
    rwa [hint, ENNReal.toReal_one] at this
  obtain ⟨M, hM⟩ := hε.eventually_le 1
  have h1 := hone (List.replicate (M + 2) true)
  rw [List.length_replicate] at h1
  have h2 := hM (M + 2) (by omega)
  have h3 : 1 / ((M + 2 : ℕ) : ℝ) ^ 1 < 1 := by
    rw [pow_one, div_lt_one (by positivity)]
    push_cast
    linarith
  linarith

-- Nothing solves the second problem: it is classically hard, and not quantumly easy.
theorem isClassicallyHard_noWitness : IsClassicallyHard noWitness := by
  rw [isClassicallyHard_iff]
  intro q A _
  refine ⟨fun _ => 0, negligibleAdv_zero, fun x => ?_⟩
  simp [noWitness]

theorem not_isQuantumlyEasy_noWitness : ¬ IsQuantumlyEasy noWitness := by
  rw [isQuantumlyEasy_iff]
  rintro ⟨a, s, gates, decodeOut, -, -, -, -, h⟩
  have := h []
  simp [noWitness] at this

end CSLibExtTest.Computability.Complexity.RandomOracleSearch
