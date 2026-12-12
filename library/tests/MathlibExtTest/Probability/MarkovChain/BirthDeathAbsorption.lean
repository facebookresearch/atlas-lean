/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.BirthDeathAbsorption

/-! Tests for absorbing birth–death chains: the symmetric chain on `{0, 1, 2}`, which from `1`
moves to `0` or to `2` with probability `1/2` each, as a non-vacuity witness for
`IsAbsorbingBirthDeath`, with its ratio products, scale function, potentials, absorption
probability and mean (conditional) absorption times. The same step probabilities also witness
the chain as a matrix: `Matrix.of (prob half half 2)` is row-stochastic, the interior state
reaches the top state, and the probability of being at the top state converges to `1/2`. -/

open Filter Finset
open scoped Topology

namespace MathlibExtTest.Probability.MarkovChain.BirthDeathAbsorption

open MathlibExt.Probability.BirthDeathChain

/-- Up- and down-step probabilities `1/2` at the interior state `1`, `0` at the endpoints. -/
noncomputable def half (i : ℕ) : ℝ := if i = 1 then 1 / 2 else 0

/-- The symmetric birth–death chain on `{0, 1, 2}`. -/
noncomputable def sym : StochasticMatrix 2 where
  prob := prob half half 2
  nonneg i j := by
    fin_cases i <;> fin_cases j <;> norm_num [prob, half]
  row_sum i := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    fin_cases i <;> norm_num [prob, half]

theorem sym_isAbsorbing_zero : sym.IsAbsorbing 0 := fun j => by
  fin_cases j <;> norm_num [sym, prob, half]

theorem sym_isAbsorbing_two : sym.IsAbsorbing 2 := fun j => by
  fin_cases j <;> norm_num [sym, prob, half]

/-- From an endpoint the chain stays put. -/
theorem sym_matPow_add (t : ℕ) (i : Fin 3) (hi : i = 0 ∨ i = 2) :
    sym.matPow t i 0 + sym.matPow t i 2 = 1 := by
  rcases hi with rfl | rfl
  · rw [sym.matPow_of_isAbsorbing sym_isAbsorbing_zero,
      sym.matPow_of_isAbsorbing sym_isAbsorbing_zero]
    norm_num
  · rw [sym.matPow_of_isAbsorbing sym_isAbsorbing_two,
      sym.matPow_of_isAbsorbing sym_isAbsorbing_two]
    norm_num

/-- From `1` the chain is absorbed after one step. -/
theorem sym_matPow_succ_one (t : ℕ) : sym.matPow (t + 1) 1 0 + sym.matPow (t + 1) 1 2 = 1 := by
  simp only [StochasticMatrix.matPow, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  rw [sym.matPow_of_isAbsorbing sym_isAbsorbing_zero, sym.matPow_of_isAbsorbing
    sym_isAbsorbing_zero, sym.matPow_of_isAbsorbing sym_isAbsorbing_two,
    sym.matPow_of_isAbsorbing sym_isAbsorbing_two]
  norm_num [sym, prob, half]

/-- Non-vacuity witness: the symmetric chain is an absorbing birth–death chain. -/
theorem sym_isAbsorbingBirthDeath : IsAbsorbingBirthDeath sym half half where
  prob_eq := rfl
  pos m hm0 hm2 := by
    have : m = 1 := by omega
    subst this; norm_num [half]
  a_zero := by norm_num [half]
  b_zero := by norm_num [half]
  a_last := by norm_num [half]
  b_last := by norm_num [half]
  absorption i := by
    have key : ∀ᶠ t in atTop, sym.matPow t i 0 + sym.matPow t i 2 = 1 := by
      fin_cases i
      · exact Eventually.of_forall fun t => sym_matPow_add t 0 (Or.inl rfl)
      · filter_upwards [eventually_ge_atTop 1] with t ht
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        exact sym_matPow_succ_one s
      · exact Eventually.of_forall fun t => sym_matPow_add t 2 (Or.inr rfl)
    exact tendsto_const_nhds.congr' (key.mono fun t ht => ht.symm)

/-! ### Ratio products, scale function and potentials -/

/-- `ρ 1 = b 1 / a 1 = 1`, and the scale function is `S i = i` for `i ≤ 2`. -/
example : rho half half 1 = 1 := by norm_num [rho, half]

example : scale half half 2 = 2 := by
  norm_num [scale, rho, half, Finset.sum_range_succ]

/-- The mean absorption time from `1` is the potential of the reward `1`, here `1`. -/
example : potential half half 2 (fun _ => 1) 1 = 1 := by
  norm_num [potential, scale, rho, half, Finset.sum_range_succ]

/-! ### Absorption probability and mean absorption times -/

/-- From `1`, the chain is absorbed at `2` with probability `S 1 / S 2 = 1/2`. -/
example : Tendsto (fun t => sym.matPow t 1 (Fin.last 2)) atTop (𝓝 (1 / 2)) := by
  have h := tendsto_matPow_last (by norm_num) sym_isAbsorbingBirthDeath 1
  have hS : scale half half ((1 : Fin 3) : ℕ) / scale half half 2 = 1 / 2 := by
    norm_num [scale, rho, half, Finset.sum_range_succ]
  rwa [hS] at h

/-- From `1`, absorption takes one step. -/
example : sym.meanAbsorptionTime 1 = 1 := by
  rw [meanAbsorptionTime_eq_potential (by norm_num) sym_isAbsorbingBirthDeath]
  norm_num [potential, scale, rho, half, Finset.sum_range_succ]

/-- Conditioned on absorption at `2`, absorption from `1` also takes one step. -/
example : sym.condMeanAbsorptionTime 1 (Fin.last 2) = 1 := by
  rw [condMeanAbsorptionTime_last_eq (by norm_num) sym_isAbsorbingBirthDeath (by decide)]
  norm_num [potential, scale, rho, half, Finset.sum_range_succ]

/-- The symmetry `t^N_1 = t^0_{N-1}` of conditional absorption times. -/
example :
    sym.condMeanAbsorptionTime 1 (Fin.last 2) = sym.condMeanAbsorptionTime ⟨2 - 1, by omega⟩ 0 :=
  condMeanAbsorptionTime_one_last_eq le_rfl sym_isAbsorbingBirthDeath

/-! ### The chain as a matrix -/

-- The step probabilities are nonnegative, sum to at most `1`, vanish at the endpoints and are
-- positive at the interior state `1`.
private theorem half_le : ∀ i ≤ 2, 0 ≤ half i ∧ 0 ≤ half i ∧ half i + half i ≤ 1 := by
  intro i _
  unfold half
  split_ifs <;> norm_num

private theorem half_interior_pos : ∀ m, 0 < m → m < 2 → 0 < half m ∧ 0 < half m := by
  intro m hm0 hm2
  obtain rfl : m = 1 := by omega
  norm_num [half]

/-- The chain's matrix is row-stochastic. -/
example : Matrix.of (prob half half 2) ∈ Matrix.rowStochastic ℝ (Fin 3) :=
  of_prob_mem_rowStochastic half_le (by norm_num [half]) (by norm_num [half])
    (by norm_num [half]) (by norm_num [half])

/-- The interior state reaches the top state. -/
example : ∃ n, 0 < (Matrix.of (prob half half 2) ^ n) 1 (Fin.last 2) :=
  exists_pow_apply_pos_last half_le (fun m hm0 hm2 => (half_interior_pos m hm0 hm2).1) 1
    (by norm_num)

/-- From the interior state the chain is absorbed at the top state with probability `1/2`. -/
example : Tendsto (fun n => (Matrix.of (prob half half 2) ^ n) 1 (Fin.last 2)) atTop
    (𝓝 (1 / 2)) := by
  have h := tendsto_pow_apply_last (a := half) (b := half) (N := 2) (by norm_num) half_le
    half_interior_pos
    (by norm_num [half]) (by norm_num [half]) (by norm_num [half]) (by norm_num [half]) 1
  norm_num [scale, rho, half, Finset.sum_range_succ, Finset.prod_range_succ] at h
  simpa using h

end MathlibExtTest.Probability.MarkovChain.BirthDeathAbsorption
