/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.StationaryAggregationLoss
import CSLibExt.Algorithms.Lean.MDP.GreedyPolicyBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for the average loss under an invariant law

* State aggregation: averaging over each cell with nonnegative weights that sum to `1` in each
  cell and are proportional to `d` inside cells of positive `d`-weight does not increase sup-norm
  distances, keeps `d`-averages, and fixes the functions that are constant on cells.
* The bounds are all attained: two states, state `0` absorbing with reward `1`, state `1` with
  reward `0` and two actions (move to `0`, or stay), `γ = 1/2`, one cell weighted by `d = (0, 1)`,
  `W = 0` and the policy that stays. Then `V* = (2, 1)`, `V^π = (2, 0)`, the `d`-average loss is
  `1`, and `γ max (V* - W)`, `γ / (1 - γ) ‖V* - F V*‖∞` and `2 γ / (1 - γ) ‖V* - f‖∞` with `f = 3/2`
  all equal `1`.
* In every state the loss is at most `2 γ ‖V* - F V*‖∞ / (1 - γ)²`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.StationaryAggregationLoss

open Cslib.Algorithms.Lean.MarkovDecision

/-- **State aggregation.** For cells given by `φ : S → K` and weights `w ≥ 0` that sum to `1` over
each cell and satisfy `w(x) D(φ x) = d(x)`, where `D(k)` is the `d`-weight of the cell `k`, the map
`(F U)(s) = ∑_{x : φ x = φ s} w(x) U(x)` does not increase sup-norm distances, keeps `d`-averages
and fixes the functions that are constant on cells. Inside a cell of positive weight, `w` is the
`d`-weighted mean; in a cell of weight `0`, `w` is any choice of weights summing to `1`. -/
theorem aggregation_spec {S K : Type*} [Fintype S] [DecidableEq K] (φ : S → K) (d w : S → ℝ)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ s, ∑ x, (if φ x = φ s then w x else 0) = 1)
    (hwd : ∀ x, w x * ∑ y, (if φ y = φ x then d y else 0) = d x) :
    let F := fun (U : S → ℝ) (s : S) => ∑ x, if φ x = φ s then w x * U x else 0
    (∀ U V : S → ℝ, ‖F U - F V‖ ≤ ‖U - V‖) ∧
    (∀ U : S → ℝ, ∑ s, d s * F U s = ∑ s, d s * U s) ∧
    ∀ U : S → ℝ, (∀ x y, φ x = φ y → U x = U y) → F U = U := by
  intro F
  refine ⟨fun U V => ?_, fun U => ?_, fun U hU => funext fun s => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun s => ?_
    have e : (F U - F V) s = ∑ x, if φ x = φ s then w x * (U x - V x) else 0 := by
      simp only [Pi.sub_apply, F, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [e, Real.norm_eq_abs]
    calc |∑ x, if φ x = φ s then w x * (U x - V x) else 0|
        ≤ ∑ x, |if φ x = φ s then w x * (U x - V x) else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, (if φ x = φ s then w x else 0) * ‖U - V‖ := Finset.sum_le_sum fun x _ => by
          split_ifs
          · rw [abs_mul, abs_of_nonneg (hw0 x)]
            refine mul_le_mul_of_nonneg_left ?_ (hw0 x)
            have := norm_le_pi_norm (U - V) x
            rwa [Pi.sub_apply, Real.norm_eq_abs] at this
          · simp
      _ = ‖U - V‖ := by rw [← Finset.sum_mul, hw1 s, one_mul]
  · simp only [F, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hwd x, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : φ x = φ y
    · simp only [h, ↓reduceIte]; ring
    · simp only [h, Ne.symm h, ↓reduceIte]; ring
  · simp only [F]
    calc ∑ x, (if φ x = φ s then w x * U x else 0) = ∑ x, (if φ x = φ s then w x else 0) * U s :=
          Finset.sum_congr rfl fun x _ => by
            by_cases h : φ x = φ s
            · simp only [h, ↓reduceIte, hU x s h]
            · simp only [h, ↓reduceIte, zero_mul]
      _ = U s := by rw [← Finset.sum_mul, hw1 s, one_mul]

/-- **In every state.** Under the hypotheses of the theorem, with at least one state, the loss is at
most `2 γ ‖V* - F V*‖∞ / (1 - γ)²` in every state. -/
example {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (F : (S → ℝ) → S → ℝ) (d : S → ℝ)
    (hF : ∀ U V : S → ℝ, ‖F U - F V‖ ≤ ‖U - V‖) (hFd : ∀ U, ∑ s, d s * F U s = ∑ s, d s * U s)
    {W : S → ℝ} (hW : F (bellman M γ W) = W) {π : S → A}
    (hgreedy : policyBellman M γ π W = bellman M γ W)
    (hd : ∀ y, ∑ s, d s * M.prob s (π s) y = d y) :
    dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 π) ≤
      2 * γ / (1 - γ) ^ 2 *
        ‖optimalValue M γ hM hγ0 hγ1 - F (optimalValue M γ hM hγ0 hγ1)‖ := by
  have h1γ : 0 < 1 - γ := by linarith
  have h2 := (sum_mul_optimalValue_sub_policyValue_le_of_averagePreserving hM hγ0 hγ1 F d hF hFd
    hW hgreedy hd).2.1
  have h := dist_optimalValue_policyValue_le_of_greedy hM hγ0 hγ1 W π hgreedy
  rw [dist_eq_norm] at h
  calc _ ≤ 2 * γ / (1 - γ) * ‖optimalValue M γ hM hγ0 hγ1 - W‖ := h
    _ ≤ 2 * γ / (1 - γ) *
        (‖optimalValue M γ hM hγ0 hγ1 - F (optimalValue M γ hM hγ0 hγ1)‖ / (1 - γ)) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg (by linarith) h1γ.le)
    _ = _ := by rw [sq]; field_simp

/-! ### An example where every bound is attained -/

/-- State `0` is absorbing with reward `1`; in state `1`, with reward `0`, action `true` moves to
`0` and action `false` stays. -/
noncomputable def ex : MDP (Fin 2) Bool ℝ where
  reward s _ := if s = 0 then 1 else 0
  prob s a s' := if s' = (if s = 0 then 0 else if a then 0 else 1) then 1 else 0

theorem ex_stochastic : ex.Stochastic :=
  ⟨fun _ _ _ => by simp only [ex]; split_ifs <;> norm_num, fun s a => by simp [ex]⟩

theorem qValue_ex (V : Fin 2 → ℝ) (s : Fin 2) (a : Bool) :
    qValue ex (1 / 2) V s a = (if s = 0 then 1 else 0) +
      1 / 2 * V (if s = 0 then 0 else if a then 0 else 1) := by
  simp [qValue, ex]

theorem optimalValue_ex :
    optimalValue ex (1 / 2) ex_stochastic (by norm_num) (by norm_num) = ![2, 1] := by
  refine (eq_optimalValue_of_bellman_eq ex_stochastic (by norm_num) (by norm_num)
    (funext fun s => ?_)).symm
  simp only [bellman]
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_
  · rw [qValue_ex]; fin_cases s <;> cases a <;> norm_num
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ true))
    rw [qValue_ex]; fin_cases s <;> norm_num

theorem policyValue_ex :
    policyValue ex (1 / 2) ex_stochastic (by norm_num) (by norm_num) (fun _ => false) =
      ![2, 0] := by
  refine (eq_policyValue_of_policyBellman_eq ex_stochastic (by norm_num) (by norm_num) _
    (funext fun s => ?_)).symm
  simp only [policyBellman, qValue_ex]
  fin_cases s <;> norm_num

theorem bellman_ex_zero : bellman ex (1 / 2) 0 = ![1, 0] := by
  funext s
  simp only [bellman]
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_
  · rw [qValue_ex]; fin_cases s <;> cases a <;> norm_num
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ true))
    rw [qValue_ex]; fin_cases s <;> norm_num

-- The sup norm of a vector with two coordinates.
theorem norm_two {a b : ℝ} : ‖![a, b]‖ = max |a| |b| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg a))).2
    fun i => ?_) (max_le ?_ ?_)
  · fin_cases i <;> simp [Real.norm_eq_abs]
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm ![a, b] 0
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm ![a, b] 1

/-- The hypotheses hold for the map `F U = U(1)` (one cell weighted by `d = (0, 1)`), `W = 0` and
the policy that stays, and the loss `1` equals each bound: `γ max (V* - W) = 1/2 · 2`,
`γ / (1 - γ) ‖V* - F V*‖∞` and `2 γ / (1 - γ) ‖V* - f‖∞` with `f = 3/2`. -/
example :
    let F := fun (U : Fin 2 → ℝ) (_ : Fin 2) => U 1
    let d : Fin 2 → ℝ := ![0, 1]
    let Vs := optimalValue ex (1 / 2) ex_stochastic (by norm_num) (by norm_num)
    let Vp := policyValue ex (1 / 2) ex_stochastic (by norm_num) (by norm_num) (fun _ => false)
    (∀ U V : Fin 2 → ℝ, ‖F U - F V‖ ≤ ‖U - V‖) ∧
    (∀ U, ∑ s, d s * F U s = ∑ s, d s * U s) ∧
    F (bellman ex (1 / 2) 0) = 0 ∧
    policyBellman ex (1 / 2) (fun _ => false) 0 = bellman ex (1 / 2) 0 ∧
    (∀ y, ∑ s, d s * ex.prob s false y = d y) ∧
    ∑ s, d s * (Vs s - Vp s) = 1 ∧
    (∀ s, Vs s - 0 ≤ 2) ∧ 1 / 2 * (2 : ℝ) = 1 ∧
    1 / 2 / (1 - 1 / 2) * ‖Vs - F Vs‖ = 1 ∧
    F (fun _ => 3 / 2) = (fun _ => 3 / 2) ∧
    2 * (1 / 2) / (1 - 1 / 2) * ‖Vs - fun _ => 3 / 2‖ = 1 := by
  intro F d Vs Vp
  have hVs : Vs = ![2, 1] := optimalValue_ex
  have hVp : Vp = ![2, 0] := policyValue_ex
  refine ⟨fun U V => ?_, fun U => ?_, ?_, ?_, fun y => ?_, ?_, fun s => ?_, by norm_num, ?_, rfl,
    ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun s => ?_
    simpa [F] using norm_le_pi_norm (U - V) 1
  · simp [F, d, Fin.sum_univ_two]
  · rw [bellman_ex_zero]; funext s; simp [F]
  · funext s
    rw [bellman_ex_zero]
    simp only [policyBellman, qValue_ex]
    fin_cases s <;> norm_num
  · fin_cases y <;> simp [d, ex, Fin.sum_univ_two]
  · simp [hVs, hVp, d, Fin.sum_univ_two]
  · rw [hVs]; fin_cases s <;> norm_num
  · have e : Vs - F Vs = ![1, 0] := by
      rw [hVs]; funext s; fin_cases s <;> norm_num [F]
    rw [e, norm_two]; norm_num
  · have e : (Vs - fun _ => 3 / 2) = ![1 / 2, -1 / 2] := by
      rw [hVs]; funext s; fin_cases s <;> norm_num
    rw [e, norm_two]; norm_num [abs_of_pos]

end CSLibExtTest.Algorithms.Lean.MDP.StationaryAggregationLoss
