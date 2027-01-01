/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.DoubleSampleBellmanResidual

/-!
# Tests for Bellman residual minimisation from double samples

* A law `μ` invariant under the policy gives the concentration constant `C = 1` with `ν = μ`.
* Without a concentration hypothesis the residual in `L²(μ)` does not control the value error:
  with two states that both move to state `1`, rewards `(0, 1/2)`, `γ = 1/2`, `μ = ν` the point
  mass at state `0` and `f = 0`, the residual is `0` in `L²(μ)` while `V^σ = (1/2, 1)`, so the
  value error in `L²(ν)` is `1/2` and no constant `C` works.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.DoubleSampleBellmanResidual

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex

variable {S A : Type*} [Fintype S] [DecidableEq S]

/-- For a law `μ` invariant under the policy, the discounted state distribution from `μ` is `μ`,
so the concentration hypothesis holds with `ν = μ` and `C = 1`. -/
theorem sum_mul_visitation_of_invariant {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (σ : S → A)
    {μ : S → ℝ} (hstat : ∀ y, ∑ x, μ x * M.prob x (σ x) y = μ y) (x : S) :
    ∑ s, μ s * visitation (transitionMatrix_mem_rowStochastic hM σ) hγ0 hγ1 s x = μ x := by
  have h1γ : 0 < 1 - γ := by linarith
  set hP := transitionMatrix_mem_rowStochastic hM σ
  set g : S → ℝ := fun s => if s = x then 1 else 0
  set R := mrpValue (transitionMatrix M σ) hP hγ0 hγ1 g
  have hvis : ∀ s, visitation hP hγ0 hγ1 s x = (1 - γ) * R s := fun s => by
    rw [← sum_visitation_mul hP hγ0 hγ1 g s]
    simp [g]
  have hR : ∀ s, R s = g s + γ * ∑ y, M.prob s (σ s) y * R y := fun s =>
    mrpValue_eq hP hγ0 hγ1 g s
  have hm : ∑ s, μ s * R s = μ x + γ * ∑ s, μ s * R s := by
    calc ∑ s, μ s * R s = ∑ s, μ s * (g s + γ * ∑ y, M.prob s (σ s) y * R y) :=
          Finset.sum_congr rfl fun s _ => by rw [← hR s]
      _ = μ x + γ * ∑ y, (∑ s, μ s * M.prob s (σ s) y) * R y := by
          simp only [mul_add, Finset.sum_add_distrib, g, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          congr 1
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => by ring
      _ = μ x + γ * ∑ s, μ s * R s := by simp only [hstat]
  have hm' : ∑ s, μ s * R s = μ x / (1 - γ) := by
    rw [eq_div_iff h1γ.ne']
    linarith
  simp only [hvis]
  calc ∑ s, μ s * ((1 - γ) * R s) = (1 - γ) * ∑ s, μ s * R s := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = μ x := by
        rw [hm']
        field_simp

/-- With a law invariant under the policy, on the event of `doubleSampleBellmanResidual_spec`
every empirical minimiser `f_k` satisfies `‖V^σ - f_k‖_{2,μ} ≤ (ρ(f_j) + 2 ε)^{1/2} / (1 - γ)`
for every `j`. -/
example [MeasurableSpace S] [MeasurableSingletonClass S] {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : S → A) (μ : S → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hstat : ∀ y, ∑ x, μ x * M.prob x (σ x) y = μ y) {J : Type*}
    [Fintype J] (f : J → S → ℝ) {B R : ℝ}
    (hB : ∀ j x y, |M.reward x (σ x) + γ * f j y - f j x| ≤ B)
    (hR : ∀ j x y, f j x - f j y ≤ R) {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {N : ℕ}
    {T : Fin N → Ω → S × S × S} (hT : ∀ i, Measurable (T i))
    (hind : ProbabilityTheory.iIndepFun T P)
    (hlaw : ∀ i x y y', P.real (T i ⁻¹' {(x, y, y')}) =
      μ x * M.prob x (σ x) y * M.prob x (σ x) y') {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ E : Set Ω, MeasurableSet E ∧
      1 - 2 * Fintype.card J * Real.exp (-2 * N * ε ^ 2 / (B ^ 2 + γ ^ 2 * R ^ 2 / 4) ^ 2) ≤
        P.real E ∧
      ∀ ω ∈ E, ∀ k, (∀ j, (1 / N : ℝ) * ∑ i,
          (M.reward (T i ω).1 (σ (T i ω).1) + γ * f k (T i ω).2.1 - f k (T i ω).1) *
          (M.reward (T i ω).1 (σ (T i ω).1) + γ * f k (T i ω).2.2 - f k (T i ω).1) ≤
        (1 / N : ℝ) * ∑ i,
          (M.reward (T i ω).1 (σ (T i ω).1) + γ * f j (T i ω).2.1 - f j (T i ω).1) *
          (M.reward (T i ω).1 (σ (T i ω).1) + γ * f j (T i ω).2.2 - f j (T i ω).1)) →
        ∀ j, √(∑ s, μ s * (policyValue M γ hM hγ0 hγ1 σ s - f k s) ^ 2) ≤
          1 / (1 - γ) * √(∑ x, μ x * (policyBellman M γ σ (f j) x - f j x) ^ 2 + 2 * ε) := by
  obtain ⟨-, -, h⟩ := doubleSampleBellmanResidual_spec hM hγ0 hγ1 σ μ f hB hR hT hind hlaw
  obtain ⟨E, hE, hPE, hmin⟩ := h ε hε
  refine ⟨E, hE, hPE, fun ω hω k hk j => ?_⟩
  have h1 := (hmin ω hω k hk j).2 μ 1 hμ fun x =>
    (sum_mul_visitation_of_invariant hM hγ0 hγ1 σ hstat x).trans_le (by rw [one_mul])
  simpa only [Real.sqrt_one] using h1

/-- Two states that both move to state `1`, with rewards `0` and `1/2`. -/
noncomputable def cx : MDP (Fin 2) Unit ℝ where
  reward s _ := if s = 1 then 1 / 2 else 0
  prob _ _ s' := if s' = 1 then 1 else 0

theorem cx_stochastic : cx.Stochastic :=
  ⟨fun _ _ _ => by simp only [cx]; split_ifs <;> norm_num, fun _ _ => by simp [cx]⟩

theorem policyValue_cx :
    policyValue cx (1 / 2) cx_stochastic (by norm_num) (by norm_num) (fun _ => ()) =
      ![1 / 2, 1] := by
  refine (eq_policyValue_of_policyBellman_eq cx_stochastic (by norm_num) (by norm_num) _
    (funext fun s => ?_)).symm
  fin_cases s <;> norm_num [policyBellman, qValue, cx]

/-- The residual of `f = 0` vanishes in `L²(μ)` for the point mass `μ` at state `0`, while the
value error in `L²(ν)`, `ν = μ`, is `1/2`: no constant `C` gives
`‖V^σ - f‖_{2,ν} ≤ √C / (1 - γ) ‖T_σ f - f‖_{2,μ}`. -/
example : (∑ x, ![1, 0] x * (policyBellman cx (1 / 2) (fun _ => ()) 0 x - 0) ^ 2 = 0) ∧
    √(∑ s, ![1, 0] s * (policyValue cx (1 / 2) cx_stochastic (by norm_num) (by norm_num)
      (fun _ => ()) s - 0) ^ 2) = 1 / 2 ∧
    ∀ C : ℝ, ¬ √(∑ s, ![1, 0] s * (policyValue cx (1 / 2) cx_stochastic (by norm_num)
      (by norm_num) (fun _ => ()) s - 0) ^ 2) ≤ √C / (1 - 1 / 2) *
        √(∑ x, ![1, 0] x * (policyBellman cx (1 / 2) (fun _ => ()) 0 x - 0) ^ 2) := by
  have h1 : (∑ x, ![1, 0] x * (policyBellman cx (1 / 2) (fun _ => ()) 0 x - 0) ^ 2 : ℝ) = 0 := by
    simp [policyBellman, qValue, cx]
  have h2 : √(∑ s, ![1, 0] s * (policyValue cx (1 / 2) cx_stochastic (by norm_num) (by norm_num)
      (fun _ => ()) s - 0) ^ 2) = 1 / 2 := by
    rw [policyValue_cx, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    simp [Fin.sum_univ_two]
    norm_num
  refine ⟨h1, h2, fun C h => ?_⟩
  rw [h1, h2, Real.sqrt_zero, mul_zero] at h
  norm_num at h

end CSLibExtTest.Algorithms.Lean.MDP.DoubleSampleBellmanResidual
