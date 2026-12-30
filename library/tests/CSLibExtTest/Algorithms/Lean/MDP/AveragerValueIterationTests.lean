/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.AveragerValueIteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases

/-! # Tests for `CSLibExt.Algorithms.Lean.MDP.AveragerValueIteration` -/

namespace CSLibExtTest.Algorithms.Lean.MDP.AveragerValueIteration

open Cslib.Algorithms.Lean.MarkovDecision Matrix

-- Test section: an averager `V ↦ D V + c`, with `D` nonnegative with row sums at most `1`, is
-- non-expansive in the sup norm.
private theorem lipschitzWith_mulVec_add {n : Type*} [Fintype n] (D : Matrix n n ℝ)
    (hD : ∀ i j, 0 ≤ D i j) (hrow : ∀ i, ∑ j, D i j ≤ 1) (c : n → ℝ) :
    LipschitzWith 1 fun V : n → ℝ => D *ᵥ V + c := by
  refine LipschitzWith.of_dist_le_mul fun U V => ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  have e : (D *ᵥ U + c) i - (D *ᵥ V + c) i = ∑ j, D i j * (U j - V j) := by
    simp [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  rw [Real.dist_eq, e]
  calc |∑ j, D i j * (U j - V j)| ≤ ∑ j, |D i j * (U j - V j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, D i j * dist U V := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_nonneg (hD i j), ← Real.dist_eq]
        exact mul_le_mul_of_nonneg_left (dist_le_pi_dist U V j) (hD i j)
    _ = (∑ j, D i j) * dist U V := by rw [Finset.sum_mul]
    _ ≤ 1 * dist U V := mul_le_mul_of_nonneg_right (hrow i) dist_nonneg
    _ = dist U V := one_mul _

-- Test section: with the identity as averager, the fixed point is the optimal value, so a policy
-- greedy for the optimal value is optimal: `policyValue_greedy`.
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    policyValue M γ hM hγ0 hγ1 (greedy M γ (optimalValue M γ hM hγ0 hγ1)) =
      optimalValue M γ hM hγ0 hγ1 := by
  have h := dist_optimalValue_le_of_averager hM hγ0 hγ1 LipschitzWith.id (by simpa using hγ1)
    (W := optimalValue M γ hM hγ0 hγ1) (bellman_optimalValue hM hγ0 hγ1)
  have h0 := (h.2.2 _ (policyBellman_greedy _)).1
  simp only [id, dist_self, mul_zero, zero_div] at h0
  exact (dist_le_zero.1 h0).symm

/-! ### Two absorbing states and their average -/

-- State `0` pays `1` and state `1` pays `0`; each state stays where it is.
private def M2 : MDP (Fin 2) Unit ℝ := ⟨fun s _ => if s = 0 then 1 else 0,
  fun s _ s' => if s' = s then 1 else 0⟩

private theorem M2_stochastic : M2.Stochastic :=
  ⟨fun s _ s' => by simp only [M2]; split_ifs <;> norm_num, fun s _ => by simp [M2]⟩

-- The averager replaces a value function by the constant equal to its mean.
private noncomputable def avg (V : Fin 2 → ℝ) : Fin 2 → ℝ := fun _ => (V 0 + V 1) / 2

private theorem avg_lipschitz : LipschitzWith 1 avg := by
  have h := lipschitzWith_mulVec_add (Matrix.of fun _ _ => (1 / 2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
    (fun _ _ => by norm_num) (fun _ => by norm_num) 0
  convert h using 1
  funext V s
  simp [avg, mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem bellman_M2 (V : Fin 2 → ℝ) :
    bellman M2 (1 / 2) V = ![1 + V 0 / 2, V 1 / 2] := by
  funext s
  fin_cases s <;> simp [bellman, qValue, M2] <;> ring

-- Test section: with `γ = 1/2`, the fixed point of the averaged iteration is `W = (1, 1)`, the
-- optimal value is `V* = (2, 0)`, `‖V* - W‖ = 1`, and the bound `‖V* - F V*‖ / (1 - γ)` is `2`.
example : optimalValue M2 (1 / 2) M2_stochastic (by norm_num) (by norm_num) = ![2, 0] ∧
    avg (bellman M2 (1 / 2) ![1, 1]) = ![1, 1] ∧
    dist (![2, 0] : Fin 2 → ℝ) ![1, 1] = 1 ∧
    dist (![2, 0] : Fin 2 → ℝ) (avg ![2, 0]) / (1 - 1 / 2) = 2 := by
  have hV : optimalValue M2 (1 / 2) M2_stochastic (by norm_num) (by norm_num) = ![2, 0] := by
    refine (eq_optimalValue_of_bellman_eq M2_stochastic (by norm_num) (by norm_num) ?_).symm
    rw [bellman_M2]
    funext s
    fin_cases s <;> norm_num
  have hd : dist (![2, 0] : Fin 2 → ℝ) ![1, 1] = 1 := by
    refine le_antisymm ((dist_pi_le_iff zero_le_one).2 fun s => ?_) ?_
    · fin_cases s <;> norm_num [Real.dist_eq]
    · have := dist_le_pi_dist (![2, 0] : Fin 2 → ℝ) ![1, 1] 0
      norm_num [Real.dist_eq] at this
      exact this
  refine ⟨hV, ?_, hd, ?_⟩
  · rw [bellman_M2]
    funext s
    fin_cases s <;> norm_num [avg]
  · have : avg ![2, 0] = ![1, 1] := by
      funext s
      fin_cases s <;> norm_num [avg]
    rw [this, hd]
    norm_num

/-! ### Least squares: a Lipschitz approximation that is not an averager -/

-- Both states move to state `1`, with reward `0`.
private def M3 : MDP (Fin 2) Unit ℝ := ⟨fun _ _ => 0, fun _ _ s' => if s' = 1 then 1 else 0⟩

private theorem M3_stochastic : M3.Stochastic :=
  ⟨fun _ _ s' => by simp only [M3]; split_ifs <;> norm_num, fun _ _ => by simp [M3]⟩

-- The least-squares projection onto the multiples of the feature vector `φ = (1, 2)`.
private noncomputable def proj (V : Fin 2 → ℝ) : Fin 2 → ℝ := ((V 0 + 2 * V 1) / 5) • ![1, 2]

-- The projection is `6/5`-Lipschitz in the sup norm.
private theorem proj_lipschitz : LipschitzWith (6 / 5) proj := by
  refine LipschitzWith.of_dist_le_mul fun U V => ?_
  have h0 : |U 0 - V 0| ≤ dist U V := by rw [← Real.dist_eq]; exact dist_le_pi_dist U V 0
  have h1 : |U 1 - V 1| ≤ dist U V := by rw [← Real.dist_eq]; exact dist_le_pi_dist U V 1
  have hc : ((6 / 5 : NNReal) : ℝ) = 6 / 5 := by norm_num
  rw [hc]
  refine (dist_pi_le_iff (by positivity)).2 fun s => ?_
  have key : |(U 0 + 2 * U 1) / 5 - (V 0 + 2 * V 1) / 5| ≤ 3 / 5 * dist U V := by
    have e : (U 0 + 2 * U 1) / 5 - (V 0 + 2 * V 1) / 5 = ((U 0 - V 0) + 2 * (U 1 - V 1)) / 5 := by
      ring
    have ha := abs_add_le (U 0 - V 0) (2 * (U 1 - V 1))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5), div_le_iff₀ (by norm_num)]
    linarith
  have hφ : |(![1, 2] : Fin 2 → ℝ) s| ≤ 2 := by fin_cases s <;> norm_num
  have e : proj U s - proj V s =
      ((U 0 + 2 * U 1) / 5 - (V 0 + 2 * V 1) / 5) * (![1, 2] : Fin 2 → ℝ) s := by
    simp only [proj, Pi.smul_apply, smul_eq_mul]
    ring
  rw [Real.dist_eq, e, abs_mul]
  calc |(U 0 + 2 * U 1) / 5 - (V 0 + 2 * V 1) / 5| * |(![1, 2] : Fin 2 → ℝ) s|
      ≤ 3 / 5 * dist U V * 2 := mul_le_mul key hφ (abs_nonneg _) (by positivity)
    _ = 6 / 5 * dist U V := by ring

-- From `φ`, the projected iteration multiplies `φ` by `6 γ / 5` at each step.
private theorem iterate_proj (γ : ℝ) (k : ℕ) :
    (proj ∘ bellman M3 γ)^[k] ![1, 2] = (6 / 5 * γ) ^ k • ![1, 2] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext s
    fin_cases s <;> simp [proj, bellman, qValue, M3, pow_succ] <;> ring

-- Test section: the projection is not non-expansive in the sup norm, and with `γ = 9/10` the
-- projected iteration from `φ` gives `(27/25)^k φ`, which diverges: `27/25 = 6/5 · 9/10`.
example : ¬ LipschitzWith 1 proj := by
  intro h
  have := h.dist_le_mul ![1, 1] 0
  have h1 : dist (proj ![1, 1]) (proj 0) = 6 / 5 := by
    refine le_antisymm ((dist_pi_le_iff (by norm_num)).2 fun s => ?_) ?_
    · fin_cases s <;> norm_num [proj, Real.dist_eq, abs_of_nonneg]
    · have := dist_le_pi_dist (proj ![1, 1]) (proj 0) 1
      have h1 : proj ![1, 1] 1 = 6 / 5 := by norm_num [proj]
      have h0 : proj 0 1 = 0 := by simp [proj]
      rw [Real.dist_eq, h1, h0] at this
      norm_num at this
      exact this
  have h2 : dist (![1, 1] : Fin 2 → ℝ) 0 = 1 := by
    refine le_antisymm ((dist_pi_le_iff zero_le_one).2 fun s => ?_) ?_
    · fin_cases s <;> norm_num [Real.dist_eq]
    · have := dist_le_pi_dist (![1, 1] : Fin 2 → ℝ) 0 0
      norm_num [Real.dist_eq] at this
      exact this
  rw [h1, h2] at this
  norm_num at this

example (k : ℕ) : (proj ∘ bellman M3 (9 / 10))^[k] ![1, 2] = (27 / 25 : ℝ) ^ k • ![1, 2] := by
  rw [iterate_proj]
  norm_num

-- Test section: with `γ = 4/5 < 5/6`, `L γ = 24/25 < 1`, so the theorem applies: the projected
-- iteration converges to its fixed point `0` at the rate `(24/25)^k`, which the iterates from `φ`,
-- `(24/25)^k φ`, attain.
example : (∀ V : Fin 2 → ℝ, ∀ k : ℕ,
      dist ((proj ∘ bellman M3 (4 / 5))^[k] V) 0 ≤ (24 / 25) ^ k * dist V 0) ∧
    ∀ k : ℕ, (proj ∘ bellman M3 (4 / 5))^[k] ![1, 2] = (24 / 25 : ℝ) ^ k • ![1, 2] := by
  obtain ⟨W, -, huniq, hconv⟩ := averagerValueIteration M3_stochastic (γ := 4 / 5)
    (by norm_num) (by norm_num) proj_lipschitz (by norm_num)
  have h0 : (0 : Fin 2 → ℝ) = W := huniq 0 (by
    funext s
    fin_cases s <;> simp [proj, bellman, qValue, M3])
  subst h0
  refine ⟨fun V k => ?_, fun k => ?_⟩
  · have := (hconv V).1 k
    norm_num at this
    exact this
  · rw [iterate_proj]
    norm_num

end CSLibExtTest.Algorithms.Lean.MDP.AveragerValueIteration
