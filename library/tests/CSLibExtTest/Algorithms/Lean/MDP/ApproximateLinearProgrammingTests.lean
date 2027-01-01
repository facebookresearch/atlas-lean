/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.ApproximateLinearProgramming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for approximate linear programming

* With `0 ≤ γ < 1`, `c ≥ 0`, `ξ = 1` and `β = γ`, the `c`-weighted error of a solution is at most `2
  ε / (1 - γ) ∑ c` when the set contains a function within `ε` of `V*` in every state and its shift
  by `(1 + γ) ε / (1 - γ)`.
* Under the Lyapunov approximation and shift hypotheses with `c ≥ 0` and `0 ≤ γ < 1`, if `ν ≥ 0` and
  `ν d ≤ c` for the discounted state distribution `d` of a deterministic policy greedy for the
  solution, its `ν`-weighted loss is at most `2 ε / ((1 - β)(1 - γ)) ∑ c ξ`.
* One feature: two states, state `0` absorbing with reward `0`, state `1` with reward `3` moving to
  state `0`, `γ = 1/2`, so `V* = (0, 3)`. The program over `U = {v ξ}` with `ξ = (1, 2)` and
  `c = (1, 0)` is solved by `Ṽ = 2 ξ = (2, 4)`, with error `2`. The weights `ξ` satisfy the
  Lyapunov condition with `β = 1/2`; with `u = (3/4) ξ` and `ε = 3/4` the bound of the first
  theorem is `3`. The bound with `ξ = 1` does not apply, since `U` contains no nonzero constant.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.ApproximateLinearProgramming

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-- **The bound with `ξ = 1`.** -/
example {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (U : Set (S → ℝ)) (c : S → ℝ) (hc : ∀ s, 0 ≤ c s) {ε : ℝ} {u : S → ℝ} (hu : u ∈ U)
    (hε : ∀ s, |optimalValue M γ hM hγ0 hγ1 s - u s| ≤ ε)
    (hk : (fun s => u s + (1 + γ) * ε / (1 - γ)) ∈ U) {Vt : S → ℝ}
    (hVt : bellman M γ Vt ≤ Vt)
    (hmin : ∀ W ∈ U, bellman M γ W ≤ W → ∑ s, c s * Vt s ≤ ∑ s, c s * W s) :
    ∑ s, c s * |Vt s - optimalValue M γ hM hγ0 hγ1 s| ≤ 2 * ε / (1 - γ) * ∑ s, c s := by
  have h := ((approximateLinearProgram_spec hM hγ0 hγ1 U c hc).2 (fun _ => 1) γ ε
    (fun _ => one_pos) hγ1 (fun s a => by rw [← Finset.sum_mul, hM.2 s a]; simp) u hu
    (fun s => by simpa using hε s) (by simpa using hk)).2 Vt hVt hmin
  simpa using h

/-- **The policy of a solution.** Under the Lyapunov approximation and shift hypotheses with `c ≥ 0`
and `0 ≤ γ < 1`, if `ν ≥ 0` and `ν d ≤ c` for the discounted state distribution `d` of a
deterministic policy greedy for a solution, its `ν`-weighted loss is at most `2 ε / ((1 - β)(1 - γ))
∑ c ξ`. -/
example {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (U : Set (S → ℝ)) (c : S → ℝ) (hc : ∀ s, 0 ≤ c s) {ξ : S → ℝ} {β ε : ℝ} (hξ : ∀ s, 0 < ξ s)
    (hβ : β < 1) (hlyap : ∀ s a, γ * ∑ y, M.prob s a y * ξ y ≤ β * ξ s) {u : S → ℝ} (hu : u ∈ U)
    (hε : ∀ s, |optimalValue M γ hM hγ0 hγ1 s - u s| ≤ ε * ξ s)
    (hk : (fun s => u s + (1 + β) * ε / (1 - β) * ξ s) ∈ U) {Vt : S → ℝ}
    (hVt : bellman M γ Vt ≤ Vt)
    (hmin : ∀ W ∈ U, bellman M γ W ≤ W → ∑ s, c s * Vt s ≤ ∑ s, c s * W s) {π : S → A}
    (hπ : policyBellman M γ π Vt = bellman M γ Vt) {ν : S → ℝ} (hν : ∀ s, 0 ≤ ν s)
    (hνc : ∀ x, ∑ s, ν s * visitation (transitionMatrix_mem_rowStochastic hM π) hγ0 hγ1 s x ≤
      c x) :
    ∑ s, ν s * (optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s) ≤
      2 * ε / ((1 - β) * (1 - γ)) * ∑ s, c s * ξ s := by
  have h1γ : 0 < 1 - γ := by linarith
  have h1β : 0 < 1 - β := by linarith
  obtain ⟨-, h2⟩ := approximateLinearProgram_spec hM hγ0 hγ1 U c hc
  have hle : optimalValue M γ hM hγ0 hγ1 ≤ Vt :=
    (DiscountedLP.isLeast_primalFeasible hM hγ0 hγ1).2 fun s a =>
      (Finset.le_sup' (qValue M γ Vt s) (Finset.mem_univ a)).trans (hVt s)
  have herr := (h2 ξ β ε hξ hβ hlyap u hu hε hk).2 Vt hVt hmin
  have hpol := (optimalValue_sub_policyValue_le_of_optimalValue_le hM hγ0 hγ1 hle hπ).2.2 ν c hν
    hνc
  have hsum : ∑ x, c x * (Vt x - optimalValue M γ hM hγ0 hγ1 x) =
      ∑ s, c s * |Vt s - optimalValue M γ hM hγ0 hγ1 s| :=
    Finset.sum_congr rfl fun x _ => by rw [abs_of_nonneg (sub_nonneg.2 (hle x))]
  rw [hsum] at hpol
  calc _ ≤ _ := hpol
    _ ≤ (2 * ε / (1 - β) * ∑ s, c s * ξ s) / (1 - γ) := div_le_div_of_nonneg_right herr h1γ.le
    _ = _ := by rw [div_mul_eq_mul_div, div_div, ← div_mul_eq_mul_div]

/-! ### One feature -/

/-- State `0` is absorbing with reward `0`; state `1` has reward `3` and moves to state `0`. -/
noncomputable def ex : MDP (Fin 2) Unit ℝ where
  reward s _ := if s = 1 then 3 else 0
  prob _ _ s' := if s' = 0 then 1 else 0

theorem ex_stochastic : ex.Stochastic :=
  ⟨fun _ _ _ => by simp only [ex]; split_ifs <;> norm_num, fun _ _ => by simp [ex]⟩

theorem qValue_ex (V : Fin 2 → ℝ) (s : Fin 2) (a : Unit) :
    qValue ex (1 / 2) V s a = (if s = 1 then 3 else 0) + 1 / 2 * V 0 := by
  simp [qValue, ex]

theorem bellman_ex (V : Fin 2 → ℝ) (s : Fin 2) :
    bellman ex (1 / 2) V s = (if s = 1 then 3 else 0) + 1 / 2 * V 0 := by
  simp only [bellman]
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => (qValue_ex V s a).le) ?_
  exact (qValue_ex V s ()).symm.le.trans (Finset.le_sup' _ (Finset.mem_univ ()))

theorem optimalValue_ex :
    optimalValue ex (1 / 2) ex_stochastic (by norm_num) (by norm_num) = ![0, 3] := by
  refine (eq_optimalValue_of_bellman_eq ex_stochastic (by norm_num) (by norm_num)
    (funext fun s => ?_)).symm
  rw [bellman_ex]
  fin_cases s <;> norm_num

/-- The weights `ξ = (1, 2)` satisfy `γ ∑ y, p(s, a, y) ξ(y) ≤ β ξ(s)` with `β = 1/2`. -/
theorem lyapunov_ex (s : Fin 2) (a : Unit) :
    1 / 2 * ∑ y, ex.prob s a y * ![(1 : ℝ), 2] y ≤ 1 / 2 * ![(1 : ℝ), 2] s := by
  fin_cases s <;> norm_num [ex, Fin.sum_univ_two]

/-- The program over `U = {v ξ}`, `ξ = (1, 2)`, with `c = (1, 0)`: `Ṽ = (2, 4)` is feasible and
minimal, its error is `2`, and the bound of the first theorem with `u = (3/4) ξ`, `ε = 3/4` and
`β = 1/2` is `3`. -/
example :
    let U : Set (Fin 2 → ℝ) := Set.range fun v : ℝ => fun s => v * ![(1 : ℝ), 2] s
    let c : Fin 2 → ℝ := ![1, 0]
    let Vs := optimalValue ex (1 / 2) ex_stochastic (by norm_num) (by norm_num)
    let Vt : Fin 2 → ℝ := ![2, 4]
    Vt ∈ U ∧ bellman ex (1 / 2) Vt ≤ Vt ∧
    (∀ W ∈ U, bellman ex (1 / 2) W ≤ W → ∑ s, c s * Vt s ≤ ∑ s, c s * W s) ∧
    ∑ s, c s * |Vt s - Vs s| = 2 ∧
    (fun s => 3 / 4 * ![(1 : ℝ), 2] s) ∈ U ∧
    (∀ s, |Vs s - 3 / 4 * ![(1 : ℝ), 2] s| ≤ 3 / 4 * ![(1 : ℝ), 2] s) ∧
    (fun s => 3 / 4 * ![(1 : ℝ), 2] s + (1 + 1 / 2) * (3 / 4) / (1 - 1 / 2) * ![(1 : ℝ), 2] s) ∈
      U ∧
    2 * (3 / 4) / (1 - 1 / 2) * ∑ s, c s * ![(1 : ℝ), 2] s = 3 := by
  intro U c Vs Vt
  have hVs : Vs = ![0, 3] := optimalValue_ex
  refine ⟨⟨2, funext fun s => ?_⟩, fun s => ?_, ?_, ?_, ⟨3 / 4, rfl⟩, fun s => ?_,
    ⟨3, funext fun s => ?_⟩, ?_⟩
  · fin_cases s <;> norm_num [Vt]
  · rw [bellman_ex]; fin_cases s <;> norm_num [Vt]
  · rintro W ⟨v, rfl⟩ hW
    have h1 := hW 1
    rw [bellman_ex] at h1
    norm_num at h1
    simp [c, Vt, Fin.sum_univ_two]
    linarith
  · simp [c, Vt, hVs, Fin.sum_univ_two]
  · rw [hVs]; fin_cases s <;> norm_num
  · simp only; ring
  · simp [c, Fin.sum_univ_two]; norm_num

end CSLibExtTest.Algorithms.Lean.MDP.ApproximateLinearProgramming
