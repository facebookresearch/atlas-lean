/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MarkovChain.TotalVariationMixingTime
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Two-state chains for the distance to stationarity and the mixing time -/

open MathlibExt.Probability.MarkovMixing MathlibExt.Probability.TotalVariationMixing
open Matrix

namespace MathlibExtTest.Probability.TotalVariationMixingTime

-- The uniform vector and the point mass at `0` on two states.
private noncomputable def unif : Fin 2 → ℝ := fun _ => 1 / 2
private noncomputable def atZero : Fin 2 → ℝ := fun y => if y = 0 then 1 else 0

-- The total variation distance of the point mass at `0` from uniform is `1/2`, the largest gap
-- over events.
example : tvDist atZero unif = 1 / 2 := by
  norm_num [tvDist, atZero, unif, Fin.sum_univ_two]

example : ⨆ A : Finset (Fin 2), |∑ x ∈ A, atZero x - ∑ x ∈ A, unif x| = 1 / 2 := by
  rw [← tvDist_eq_iSup_abs_sum_sub (by norm_num [atZero, unif, Fin.sum_univ_two])]
  norm_num [tvDist, atZero, unif, Fin.sum_univ_two]

-- The gap on the set where `unif ≤ atZero` is the total variation distance.
example :
    ∑ x ∈ Finset.univ.filter (fun x => unif x ≤ atZero x), (atZero x - unif x) = 1 / 2 := by
  rw [← tvDist_eq_sum_filter_le_sub (by norm_num [atZero, unif, Fin.sum_univ_two])]
  norm_num [tvDist, atZero, unif, Fin.sum_univ_two]

/-! ### The chain that never moves: infinite mixing time (no irreducibility) -/

private theorem tvDist_one_row (x : Fin 2) :
    tvDist ((1 : Matrix (Fin 2) (Fin 2) ℝ) x) unif = 1 / 2 := by
  fin_cases x <;> norm_num [tvDist, unif, Fin.sum_univ_two, Matrix.one_apply]

private theorem dist_one (t : ℕ) :
    distToStationarity (1 : Matrix (Fin 2) (Fin 2) ℝ) unif t = 1 / 2 := by
  simp only [distToStationarity, one_pow, tvDist_one_row, ciSup_const]

example : mixingTime (1 : Matrix (Fin 2) (Fin 2) ℝ) unif (1 / 4) = ⊤ :=
  mixingTime_eq_top_iff.mpr fun t => by rw [dist_one]; norm_num

example : mixingTime (1 : Matrix (Fin 2) (Fin 2) ℝ) unif (1 / 2) = 0 := by
  have h := (mixingTime_eq_natCast_iff (P := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (π := unif)
    (ε := 1 / 2) (t := 0)).mpr ⟨(dist_one 0).le, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
  simpa using h

example (t : ℕ) : ¬ IsMixedAt (1 : Matrix (Fin 2) (Fin 2) ℝ) unif t := by
  rw [isMixedAt_iff_distToStationarity_le, dist_one]
  norm_num

-- The two rows of the identity are point masses at different states.
example : distBetweenRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 3 = 1 := by
  refine le_antisymm ((distBetweenRows_le_iff zero_le_one).mpr fun x y => ?_) ?_
  · fin_cases x <;> fin_cases y <;> norm_num [tvDist, Fin.sum_univ_two, Matrix.one_apply]
  · refine le_of_eq_of_le ?_ (tvDist_le_distBetweenRows _ 3 0 1)
    norm_num [tvDist, Fin.sum_univ_two, Matrix.one_apply]

/-! ### The swap chain: irreducible and periodic, infinite mixing time (no aperiodicity) -/

private noncomputable def swapChain : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private theorem swap_mul_swap : swapChain * swapChain = 1 := by
  rw [swapChain, Matrix.mul_fin_two, Matrix.one_fin_two]
  norm_num

private theorem swap_pow (k : ℕ) :
    swapChain ^ (2 * k) = 1 ∧ swapChain ^ (2 * k + 1) = swapChain := by
  have h : swapChain ^ (2 * k) = 1 := by rw [pow_mul, sq, swap_mul_swap, one_pow]
  exact ⟨h, by rw [pow_succ, h, one_mul]⟩

private theorem tvDist_swap_row (x : Fin 2) : tvDist (swapChain x) unif = 1 / 2 := by
  fin_cases x <;> norm_num [tvDist, unif, swapChain, Fin.sum_univ_two]

private theorem dist_swap (t : ℕ) : distToStationarity swapChain unif t = 1 / 2 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' t
  · simp only [distToStationarity, (swap_pow k).1, tvDist_one_row, ciSup_const]
  · simp only [distToStationarity, (swap_pow k).2, tvDist_swap_row, ciSup_const]

-- The uniform vector is stationary for the swap, yet no time is within `1/4` of it.
example : unif ᵥ* swapChain = unif := by
  ext y
  fin_cases y <;> norm_num [vecMul, dotProduct, unif, swapChain, Fin.sum_univ_two]

example : mixingTime swapChain unif (1 / 4) = ⊤ :=
  mixingTime_eq_top_iff.mpr fun t => by rw [dist_swap]; norm_num

/-! ### The chain that jumps to uniform: mixing time `1` -/

private noncomputable def jumpChain : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1 / 2

private theorem jump_mem : jumpChain ∈ rowStochastic ℝ (Fin 2) := by
  refine mem_rowStochastic_iff_sum.mpr ⟨fun _ _ => by norm_num [jumpChain], fun _ => ?_⟩
  norm_num [jumpChain, Fin.sum_univ_two]

private theorem jump_idem : IsIdempotentElem jumpChain := by
  unfold IsIdempotentElem
  ext i j
  norm_num [jumpChain, Matrix.mul_apply, Fin.sum_univ_two]

private theorem dist_jump_zero : distToStationarity jumpChain unif 0 = 1 / 2 := by
  simp only [distToStationarity, pow_zero, tvDist_one_row, ciSup_const]

private theorem dist_jump_succ (t : ℕ) : distToStationarity jumpChain unif (t + 1) = 0 := by
  have h (x : Fin 2) : tvDist (jumpChain x) unif = 0 := by norm_num [tvDist, jumpChain, unif]
  simp only [distToStationarity, jump_idem.pow_succ_eq, h, ciSup_const]

example : mixingTime jumpChain unif (1 / 4) = 1 := by
  have h := (mixingTime_eq_natCast_iff (P := jumpChain) (π := unif) (ε := 1 / 4) (t := 1)).mpr
    ⟨by rw [dist_jump_succ 0]; norm_num, fun s hs => by
      obtain rfl : s = 0 := by omega
      rw [dist_jump_zero]; norm_num⟩
  simpa using h

example : IsMixedAt jumpChain unif 1 := by
  rw [isMixedAt_iff_distToStationarity_le, dist_jump_succ 0]
  norm_num

-- Read over events, as for a stochastic matrix and a probability vector.
example (t : ℕ) : distToStationarity jumpChain unif t =
    ⨆ x, ⨆ A : Finset (Fin 2), |∑ y ∈ A, (jumpChain ^ t) x y - ∑ y ∈ A, unif y| :=
  distToStationarity_eq_iSup_abs_sum_sub jump_mem (by norm_num [unif, Fin.sum_univ_two]) t

/-! ### `π` need not be stationary -/

-- The point mass at `0` is not stationary for the jump chain.
example : atZero ᵥ* jumpChain ≠ atZero := by
  intro h
  have h0 := congrFun h 0
  norm_num [vecMul, dotProduct, atZero, jumpChain, Fin.sum_univ_two] at h0

-- After one step the rows are `1/2` from it, although the two rows already agree.
example : distToStationarity jumpChain atZero 1 = 1 / 2 ∧ distBetweenRows jumpChain 1 = 0 := by
  have h1 (x : Fin 2) : tvDist ((jumpChain ^ 1) x) atZero = 1 / 2 := by
    rw [pow_one]
    norm_num [tvDist, jumpChain, atZero, Fin.sum_univ_two]
  have h2 (x y : Fin 2) : tvDist ((jumpChain ^ 1) x) ((jumpChain ^ 1) y) = 0 := by
    rw [pow_one]
    norm_num [tvDist, jumpChain]
  refine ⟨?_, ?_⟩
  · simp only [distToStationarity, h1, ciSup_const]
  · simp only [distBetweenRows, h2, ciSup_const]

/-! ### No states -/

example (P : Matrix (Fin 0) (Fin 0) ℝ) (π : Fin 0 → ℝ) (t : ℕ) :
    distToStationarity P π t = 0 ∧ distBetweenRows P t = 0 :=
  ⟨Real.iSup_of_isEmpty _, Real.iSup_of_isEmpty _⟩

example (P : Matrix (Fin 0) (Fin 0) ℝ) (π : Fin 0 → ℝ) : mixingTime P π 0 = 0 := by
  have h := (mixingTime_eq_natCast_iff (P := P) (π := π) (ε := 0) (t := 0)).mpr
    ⟨le_of_eq (Real.iSup_of_isEmpty _), fun s hs => absurd hs (Nat.not_lt_zero s)⟩
  simpa using h

example (P : Matrix (Fin 0) (Fin 0) ℝ) (π : Fin 0 → ℝ) : mixingTime P π (-1) = ⊤ :=
  mixingTime_eq_top_of_neg (by norm_num)

end MathlibExtTest.Probability.TotalVariationMixingTime
