/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ObliqueProjection
import Mathlib.Tactic

/-!
# Tests for temporal-difference solutions and Bellman-residual minimisers

Two states, `γ = 1/2`, a one-dimensional subspace `U` and a reward with value `V`:

* From either state the chain moves to the second state, the weights are `(1/2, 1/2)`,
  `U = span {(1, 2)}` and the reward is `(1, 0)`, so `V = (1, 0)`. The residual minimiser is `0`,
  with error `1/2`; the temporal-difference solution is `(1/2, 1)`, with error `5/8`; the best
  error over `U` is `2/5`. The residual minimiser is better.
* The chain swaps the two states, the weights are `(1/3, 2/3)`, `U = span {(2, 1)}` and the
  reward is `(0, 1)`, so `V = (2/3, 4/3)`. The temporal-difference solution is `(4/3, 2/3)`, with
  the best error `4/9`; the residual minimiser is `0`, with error `4/3`. Temporal differences are
  better.
* With `∑ₛ d s P s t ≤ d t`, a temporal-difference solution is within `1 / (1 - γ)` of the best
  approximation, the bound of TD(λ) at `λ = 0`.

In both examples all errors are squared weighted norms.
-/

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Matrix Finset

namespace CSLibExtTest.Algorithms.Lean.MDP.ObliqueProjectionTests

private theorem half_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
private theorem half_lt_one : (1 / 2 : ℝ) < 1 := by norm_num

/-! ### The residual minimiser is better -/

/-- From either state, move to the second state. -/
noncomputable def toSecond : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 1]

theorem toSecond_mem : toSecond ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩ <;> fin_cases i <;> try fin_cases j
  all_goals simp [toSecond, Fin.sum_univ_two]

theorem toSecond_value :
    mrpValue toSecond toSecond_mem half_nonneg half_lt_one ![1, 0] = ![1, 0] :=
  (eq_mrpValue toSecond_mem half_nonneg half_lt_one fun s => by
    fin_cases s <;> simp [toSecond, Fin.sum_univ_two]).symm

example :
    let d : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let U := Submodule.span ℝ {(![1, 2] : Fin 2 → ℝ)}
    let r : Fin 2 → ℝ := ![1, 0]
    let V := mrpValue toSecond toSecond_mem half_nonneg half_lt_one r
    let res : (Fin 2 → ℝ) → Fin 2 → ℝ := fun w s => r s + 1 / 2 * (toSecond *ᵥ w) s - w s
    -- `0` minimises the residual, and the temporal-difference solution is `(1/2, 1)`, uniquely
    (∀ u ∈ U, ∑ s, d s * res 0 s ^ 2 ≤ ∑ s, d s * res u s ^ 2) ∧
    (∀ w ∈ U, (∀ v ∈ U, ∑ s, d s * res w s * v s = 0) ↔ w = ![1 / 2, 1]) ∧
    -- the errors
    ∑ s, d s * (V s - 0) ^ 2 = 1 / 2 ∧ ∑ s, d s * (V s - ![1 / 2, 1] s) ^ 2 = 5 / 8 ∧
    ∀ u ∈ U, 2 / 5 ≤ ∑ s, d s * (V s - u s) ^ 2 := by
  intro d U r V res
  have hd : ∀ s, 0 < d s := fun s => by fin_cases s <;> norm_num [d]
  have hV : V = ![1, 0] := toSecond_value
  have hU : ∀ v, v ∈ U ↔ ∃ c : ℝ, c • (![1, 2] : Fin 2 → ℝ) = v := fun v =>
    Submodule.mem_span_singleton
  obtain ⟨hA, -, hB, -⟩ :=
    tdSolution_bellmanResidual_obliqueProjection toSecond_mem half_nonneg half_lt_one hd U
  refine ⟨?_, fun w hw => ?_, ?_, ?_, fun u hu => ?_⟩
  · -- the normal equations hold at `0`
    refine (hB r 0 U.zero_mem).2 fun v hv => ?_
    obtain ⟨c, rfl⟩ := (hU v).1 hv
    simp [d, r, toSecond, Fin.sum_univ_two, mulVec, dotProduct]
    ring
  · -- temporal differences: `M` is the identity
    have hinj : ∀ u ∈ U, (∀ v ∈ U, ∑ s, d s * (u s - 1 / 2 * (toSecond *ᵥ u) s) *
        (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) v s = 0) → u = 0 := by
      intro u hu h
      obtain ⟨c, rfl⟩ := (hU u).1 hu
      have h1 := h _ hu
      simp [d, toSecond, Fin.sum_univ_two, mulVec, dotProduct] at h1
      have hc : c = 0 := by nlinarith
      simp [hc]
    obtain ⟨Q, -, -, hQ, -⟩ := hA LinearMap.id hinj
    have hsol : ∀ w, (w ∈ U ∧ ∀ v ∈ U, ∑ s, d s * res w s * v s = 0) ↔ w = Q V := hQ r
    have h0 : (![1 / 2, 1] : Fin 2 → ℝ) = Q V := by
      refine (hsol _).1 ⟨(hU _).2 ⟨1 / 2, by ext s; fin_cases s <;> norm_num⟩, fun v hv => ?_⟩
      obtain ⟨c, rfl⟩ := (hU v).1 hv
      simp [res, r, d, toSecond, Fin.sum_univ_two, mulVec, dotProduct]
      ring
    rw [h0]
    exact ⟨fun h => (hsol w).1 ⟨hw, h⟩, fun h => ((hsol w).2 h).2⟩
  · simp [hV, d, Fin.sum_univ_two]
  · simp [hV, d, Fin.sum_univ_two]
    norm_num
  · obtain ⟨c, rfl⟩ := (hU u).1 hu
    simp [hV, d, Fin.sum_univ_two]
    nlinarith [sq_nonneg (5 * c - 1)]

/-! ### Temporal differences are better -/

/-- The chain that swaps the two states. -/
noncomputable def swap : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem swap_mem : swap ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩ <;> fin_cases i <;> try fin_cases j
  all_goals simp [swap, Fin.sum_univ_two]

theorem swap_value :
    mrpValue swap swap_mem half_nonneg half_lt_one ![0, 1] = ![2 / 3, 4 / 3] :=
  (eq_mrpValue swap_mem half_nonneg half_lt_one fun s => by
    fin_cases s <;> norm_num [swap, Fin.sum_univ_two]).symm

example :
    let d : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let U := Submodule.span ℝ {(![2, 1] : Fin 2 → ℝ)}
    let r : Fin 2 → ℝ := ![0, 1]
    let V := mrpValue swap swap_mem half_nonneg half_lt_one r
    let res : (Fin 2 → ℝ) → Fin 2 → ℝ := fun w s => r s + 1 / 2 * (swap *ᵥ w) s - w s
    -- `0` minimises the residual, and the temporal-difference solution is `(4/3, 2/3)`, uniquely
    (∀ u ∈ U, ∑ s, d s * res 0 s ^ 2 ≤ ∑ s, d s * res u s ^ 2) ∧
    (∀ w ∈ U, (∀ v ∈ U, ∑ s, d s * res w s * v s = 0) ↔ w = ![4 / 3, 2 / 3]) ∧
    -- the errors
    ∑ s, d s * (V s - 0) ^ 2 = 4 / 3 ∧ ∑ s, d s * (V s - ![4 / 3, 2 / 3] s) ^ 2 = 4 / 9 ∧
    ∀ u ∈ U, 4 / 9 ≤ ∑ s, d s * (V s - u s) ^ 2 := by
  intro d U r V res
  have hd : ∀ s, 0 < d s := fun s => by fin_cases s <;> norm_num [d]
  have hV : V = ![2 / 3, 4 / 3] := swap_value
  have hU : ∀ v, v ∈ U ↔ ∃ c : ℝ, c • (![2, 1] : Fin 2 → ℝ) = v := fun v =>
    Submodule.mem_span_singleton
  obtain ⟨hA, -, hB, -⟩ :=
    tdSolution_bellmanResidual_obliqueProjection swap_mem half_nonneg half_lt_one hd U
  refine ⟨?_, fun w hw => ?_, ?_, ?_, fun u hu => ?_⟩
  · refine (hB r 0 U.zero_mem).2 fun v hv => ?_
    obtain ⟨c, rfl⟩ := (hU v).1 hv
    simp [d, r, swap, Fin.sum_univ_two, mulVec, dotProduct]
    ring
  · have hinj : ∀ u ∈ U, (∀ v ∈ U, ∑ s, d s * (u s - 1 / 2 * (swap *ᵥ u) s) *
        (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) v s = 0) → u = 0 := by
      intro u hu h
      obtain ⟨c, rfl⟩ := (hU u).1 hu
      have h1 := h _ hu
      simp [d, swap, Fin.sum_univ_two, mulVec, dotProduct] at h1
      have hc : c = 0 := by nlinarith
      simp [hc]
    obtain ⟨Q, -, -, hQ, -⟩ := hA LinearMap.id hinj
    have hsol : ∀ w, (w ∈ U ∧ ∀ v ∈ U, ∑ s, d s * res w s * v s = 0) ↔ w = Q V := hQ r
    have h0 : (![4 / 3, 2 / 3] : Fin 2 → ℝ) = Q V := by
      refine (hsol _).1 ⟨(hU _).2 ⟨2 / 3, by ext s; fin_cases s <;> norm_num⟩, fun v hv => ?_⟩
      obtain ⟨c, rfl⟩ := (hU v).1 hv
      simp [res, r, d, swap, Fin.sum_univ_two, mulVec, dotProduct]
      ring
    rw [h0]
    exact ⟨fun h => (hsol w).1 ⟨hw, h⟩, fun h => ((hsol w).2 h).2⟩
  · simp [hV, d, Fin.sum_univ_two]
    norm_num
  · simp [hV, d, Fin.sum_univ_two]
    norm_num
  · obtain ⟨c, rfl⟩ := (hU u).1 hu
    simp [hV, d, Fin.sum_univ_two]
    nlinarith [sq_nonneg (3 * c - 2)]

/-! ### The bound of TD(λ) at `λ = 0` -/

-- With `∑ₛ d s P s t ≤ d t`, a temporal-difference solution is within `1 / (1 - γ)` of every
-- `u ∈ U`, in squared weighted norm.
example {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {d : S → ℝ} (hd : ∀ s, 0 < d s)
    (hdP : ∀ t, ∑ s, d s * P s t ≤ d t) (U : Submodule ℝ (S → ℝ)) (r : S → ℝ) {w : S → ℝ}
    (hw : w ∈ U) (htd : ∀ v ∈ U, ∑ s, d s * (r s + γ * (P *ᵥ w) s - w s) * v s = 0)
    {u : S → ℝ} (hu : u ∈ U) :
    (1 - γ) ^ 2 * ∑ s, d s * (mrpValue P hP hγ0 hγ1 r s - w s) ^ 2 ≤
      ∑ s, d s * (mrpValue P hP hγ0 hγ1 r s - u s) ^ 2 := by
  have h := ((tdSolution_bellmanResidual_obliqueProjection hP hγ0 hγ1 hd U).2.2.2 hdP).2.1 r w hw
    htd u hu
  have hS : 0 ≤ ∑ s, d s * (mrpValue P hP hγ0 hγ1 r s - w s) ^ 2 :=
    sum_nonneg fun s _ => mul_nonneg (hd s).le (sq_nonneg _)
  nlinarith [mul_nonneg (mul_nonneg hγ0 (sub_nonneg.2 hγ1.le)) hS]

end CSLibExtTest.Algorithms.Lean.MDP.ObliqueProjectionTests
