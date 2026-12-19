/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.VerifiedRestart
import CSLibExt.Algorithms.Lean.Random.DecisionAmplification

/-! # Boundary cases for timeout, retry and amplification -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open Cslib.Algorithms.Lean.RandomizedConversion
open Cslib.Algorithms.Lean.Sampling (DDGTree)

namespace CslibTest.RandomizedConversion

-- One clock tick of deterministic work, even though the available coin is ignored.
private def tick : DDGTree Bool where
  eval w := if w = [] then none else some true
  absorbing := by
    intro w u a ha
    cases w <;> simp_all

example (bits : ℕ → Bool) :
    timeout tick 0 false bits = false ∧ timeout tick 1 false bits = true := by
  simp [timeout, DDGTree.evalPrefix, tick]

-- With the correct default a timeout cannot create a false negative on this input.
example (bits : ℕ → Bool) (k : ℕ) : timeout tick k true bits = true := by
  apply timeout_oneSided
  intro w b hw
  cases w <;> simp_all [tick]

-- The first verified proposal is tried as well as every failing one before it.
example : let path := fun n : ℕ ↦ decide (2 ≤ n)
    path ∈ retryPrefix {true} 2 ∧ path ∉ retryPrefix {true} 3 := by
  constructor
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_range] at hi
    simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using (not_le.mpr hi)
  · intro h
    exact (h 2 (by decide)) (by decide)

-- Two independent fair trials miss twice with probability 1/4, not 1/2 as with seed reuse.
example : let μ := (PMF.uniformFintype Bool).toMeasure
    Measure.infinitePi (fun _ : ℕ ↦ μ) (retryPrefix {true} 2) = 1 / 4 := by
  dsimp only
  rw [retryPrefix_mass _ (measurableSet_singleton _)]
  norm_num [PMF.toMeasure_apply_singleton, PMF.uniformFintype_apply, Fintype.card_bool]
  rw [← ENNReal.inv_pow]
  norm_num

-- One fair proposal per round; verification succeeds on `true`. With two units to propose
-- and one to verify, the expected total charge is at most six, counting the successful trial.
example : let μ := (PMF.uniformFintype Bool).toMeasure
    (∫⁻ b, retryWork {true} (fun _ : Bool ↦ 3) b ∂Measure.infinitePi (fun _ : ℕ ↦ μ)) ≤ 6 := by
  dsimp only
  have h := expected_retryWork_le (PMF.uniformFintype Bool).toMeasure (measurableSet_singleton true)
    (fun _ ↦ 3) 2 1 (1 / 2) (by norm_num) (by
      norm_num [PMF.toMeasure_apply_singleton, PMF.uniformFintype_apply, Fintype.card_bool])
    (fun _ ↦ by norm_num)
  convert h using 1
  norm_num [div_eq_mul_inv]

-- The tie convention is strict majority, not weak majority.
example : Cslib.Complexity.BPPAmplification.majority (fun i : Fin 2 ↦ decide (i = 0)) = false := by
  decide

end CslibTest.RandomizedConversion
