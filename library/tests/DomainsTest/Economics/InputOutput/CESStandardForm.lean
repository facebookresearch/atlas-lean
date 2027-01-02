/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.InputOutput.CESStandardForm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for CES economies in standard form -/

namespace DomainsTest.Economics.InputOutput.CESStandardForm

open Domains.Economics.InputOutput.CESStandardForm

-- Final demand `0` buys only good `1`, and producer `1` uses only the factor `2`; every
-- elasticity is `2` and every normalizing constant is `1`.
private noncomputable def economy : Economy 1 1 where
  weight := ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
  elasticity _ := 2
  outputScale _ := 1
  inputScale _ _ := 1
  aggregateScale := 1
  weight_mem_Icc i j := by fin_cases i <;> fin_cases j <;> simp
  sum_weight i hi := by
    fin_cases i <;> simp_all [Fin.sum_univ_two]
  weight_factor f j hf := by
    fin_cases f <;> fin_cases j <;> simp_all
  weight_zero_factor f hf := by fin_cases f <;> simp_all
  weight_final i := by fin_cases i <;> simp
  elasticity_pos _ _ := by norm_num
  elasticity_ne_one _ _ := by norm_num
  outputScale_ne_zero _ _ := one_ne_zero
  aggregateScale_ne_zero := one_ne_zero

-- With technology `3`, one unit of the factor makes three units of good `1`.
example : economy.output (fun _ => 3) 1 (by decide) ![0, 0, 1] = 3 := by
  simp [Economy.output, economy, Fin.sum_univ_two]

-- Aggregate output is final demand's output, both normalizing constants being `1`.
example : economy.aggregateOutput ![5, 1, 1] = 5 := by
  simp [Economy.aggregateOutput, economy]

-- With technologies `1`, the allocation in which producer `1` turns the unit of the factor
-- into a unit of good `1`, bought by final demand, is feasible.
example : economy.IsFeasible (fun _ => 1) ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]] ![1, 1, 1] := by
  refine ⟨fun f hf => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · fin_cases f <;> simp_all [economy]
  · fin_cases i
    · simp [Economy.output, economy, Fin.sum_univ_two]
    · simp [Economy.output, economy, Fin.sum_univ_two]
    · exact absurd hi (by decide)
  · fin_cases i <;> simp_all [Fin.sum_univ_two]

-- At unit prices, final demand spends its whole sales on good `1`.
example : inputOutputMatrix (N := 1) (F := 1) (fun _ => 1) ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
    ![1, 1, 1] 0 1 = 1 := by
  simp [inputOutputMatrix]

-- Without intermediate inputs the Leontief inverse is the identity.
example (p y : Fin 3 → ℝ) : leontiefInverse (N := 1) (F := 1) p 0 y = 1 := by
  have h : inputOutputMatrix (N := 1) (F := 1) p 0 y = 0 := by
    ext i j
    simp [inputOutputMatrix]
  simp [leontiefInverse, h]

-- When producer `k`'s row of the input-output matrix sums to `1`, a constant vector has
-- input-output variance `0`.
example {N F : ℕ} (p y : Fin (N + F + 1) → ℝ) (x : Fin (N + F + 1) → Fin (N + F + 1) → ℝ)
    (k : Fin (N + F + 1)) (hk : (k : ℕ) ≤ N) (c : ℝ)
    (h : ∑ l, inputOutputMatrix p x y k l = 1) :
    ioVariance p x y k hk (fun _ => c) = 0 := by
  simp only [ioVariance, ioCovariance, ← Finset.sum_mul, h]
  ring

-- In every economy a producer's output satisfies the page's ratio equation
-- y_i / ȳ_i = A_i (…), its output constant being nonzero.
example {N F : ℕ} (E : Economy N F) (A : Fin (N + F + 1) → ℝ) (i : Fin (N + F + 1))
    (hi : (i : ℕ) ≤ N) (x : Fin (N + F + 1) → ℝ) :
    E.output A i hi x / E.outputScale i =
      A i * (∑ j : Fin (N + F), E.weight i j.succ *
        (x j.succ / E.inputScale i j.succ) ^ ((E.elasticity i - 1) / E.elasticity i)) ^
          (E.elasticity i / (E.elasticity i - 1)) := by
  rw [Economy.output, mul_div_cancel_left₀ _ (E.outputScale_ne_zero i hi)]

-- In every economy aggregate output satisfies the page's ratio equation Y / Ȳ = y_0 / ȳ_0, the
-- aggregate constant being nonzero.
example {N F : ℕ} (E : Economy N F) (y : Fin (N + F + 1) → ℝ) :
    E.aggregateOutput y / E.aggregateScale = y 0 / E.outputScale 0 := by
  rw [Economy.aggregateOutput, mul_div_cancel_left₀ _ E.aggregateScale_ne_zero]

end DomainsTest.Economics.InputOutput.CESStandardForm
