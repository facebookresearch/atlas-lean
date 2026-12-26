/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.AuxiliaryBellmanResidual
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for Bellman residual minimisation with an auxiliary function

* The naive one-sample residual is biased, the corrected loss is not: two states, one action,
  next state uniform, rewards `(1, -1)`, `γ = 1/2`, `μ` uniform. The value is `V = (1, -1)`. Over
  the class `{V, (4/5) V}` the naive loss `E (f(X) - r(X) - γ f(Y))²` is `1/4` at `V` and `1/5`
  at `(4/5) V`, so it picks `(4/5) V`; the largest auxiliary-function loss over the class is `0`
  at `V` and `1/25` at `(4/5) V`, so it picks `V`.
* When the class contains every image `T f_j`, the guarantee reads
  `‖f̂ - T f̂‖² ≤ ‖f_j - T f_j‖² + 2 ε` for every `j`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.AuxiliaryBellmanResidual

open Cslib.Algorithms.Lean.MarkovDecision

/-- Two states, one action, next state uniform, rewards `1` and `-1`. -/
noncomputable def ex : MDP (Fin 2) Unit ℝ where
  reward s _ := if s = 0 then 1 else -1
  prob _ _ _ := 1 / 2

theorem ex_stochastic : ex.Stochastic :=
  ⟨fun _ _ _ => by norm_num [ex], fun _ _ => by simp [ex]⟩

/-- The value of the only policy is `(1, -1)`. -/
theorem policyValue_ex :
    policyValue ex (1 / 2) ex_stochastic (by norm_num) (by norm_num) (fun _ => ()) = ![1, -1] := by
  refine (eq_policyValue_of_policyBellman_eq ex_stochastic (by norm_num) (by norm_num) _
    (funext fun s => ?_)).symm
  fin_cases s <;> norm_num [policyBellman, qValue, ex, Fin.sum_univ_two]

/-- The naive loss `E (f(X) - r(X) - γ f(Y))²`. -/
noncomputable def naive (f : Fin 2 → ℝ) : ℝ :=
  ∑ x, ∑ y, (1 / 2 : ℝ) * (1 / 2) * (f x - ex.reward x () - 1 / 2 * f y) ^ 2

/-- The auxiliary-function loss `E ℓ_{f,h}(X, Y)`. -/
noncomputable def aux (f h : Fin 2 → ℝ) : ℝ :=
  ∑ x, ∑ y, (1 / 2 : ℝ) * (1 / 2) *
    ((f x - ex.reward x () - 1 / 2 * f y) ^ 2 - (h x - ex.reward x () - 1 / 2 * f y) ^ 2)

/-- The naive loss prefers `(4/5) V` to the value `V`. -/
example : naive ![1, -1] = 1 / 4 ∧ naive ![4 / 5, -4 / 5] = 1 / 5 := by
  constructor <;> norm_num [naive, ex, Fin.sum_univ_two]

/-- The largest auxiliary-function loss over `{V, (4/5) V}` is `0` at `V` and `1/25` at
`(4/5) V`. -/
example : aux ![1, -1] ![1, -1] = 0 ∧ aux ![1, -1] ![4 / 5, -4 / 5] = -1 / 25 ∧
    aux ![4 / 5, -4 / 5] ![1, -1] = 1 / 25 ∧ aux ![4 / 5, -4 / 5] ![4 / 5, -4 / 5] = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [aux, ex, Fin.sum_univ_two]

/-- When the class contains every image `T f_j`, every minimiser of the empirical maximum has
`‖f̂ - T f̂‖² ≤ ‖f_j - T f_j‖² + 2 ε` on the event of the theorem. -/
example {S A : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (σ : S → A) (μ : S → ℝ) {J : Type*} [Fintype J] (f : J → S → ℝ) {B : ℝ}
    (hB : ∀ j k x y, |f k x - M.reward x (σ x) - γ * f j y| ≤ B)
    (hclosed : ∀ j, ∃ k, f k = policyBellman M γ σ (f j)) {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {N : ℕ}
    {Z : Fin N → Ω → S × S} (hZ : ∀ i, Measurable (Z i)) (hind : ProbabilityTheory.iIndepFun Z P)
    (hlaw : ∀ i x y, P.real (Z i ⁻¹' {(x, y)}) = μ x * M.prob x (σ x) y) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ E : Set Ω, MeasurableSet E ∧
      1 - 2 * Fintype.card J ^ 2 * Real.exp (-(N * ε ^ 2) / (2 * B ^ 4)) ≤ P.real E ∧
      ∀ ω ∈ E, ∀ khat, (∀ j k, ∃ k', (1 / N : ℝ) * ∑ i,
          ((f khat (Z i ω).1 - M.reward (Z i ω).1 (σ (Z i ω).1) - γ * f khat (Z i ω).2) ^ 2 -
            (f k (Z i ω).1 - M.reward (Z i ω).1 (σ (Z i ω).1) - γ * f khat (Z i ω).2) ^ 2) ≤
          (1 / N : ℝ) * ∑ i,
          ((f j (Z i ω).1 - M.reward (Z i ω).1 (σ (Z i ω).1) - γ * f j (Z i ω).2) ^ 2 -
            (f k' (Z i ω).1 - M.reward (Z i ω).1 (σ (Z i ω).1) - γ * f j (Z i ω).2) ^ 2)) →
        ∀ j, ∑ x, μ x * (f khat x - policyBellman M γ σ (f khat) x) ^ 2 ≤
          ∑ x, μ x * (f j x - policyBellman M γ σ (f j) x) ^ 2 + 2 * ε := by
  obtain ⟨E, hE, hPE, hmin⟩ :=
    auxiliaryBellmanResidual_finiteClass hM hγ0 hγ1 σ μ f hB hZ hind hlaw ε hε
  refine ⟨E, hE, hPE, fun ω hω khat hk j => ?_⟩
  obtain ⟨k, hkeq⟩ := hclosed khat
  have h := (hmin ω hω khat hk j k).1
  simp only [hkeq, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Finset.sum_const_zero, add_zero] at h
  exact h

end CSLibExtTest.Algorithms.Lean.MDP.AuxiliaryBellmanResidual
