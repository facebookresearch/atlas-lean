/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.KLControl
import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
import MathlibExt.Probability.FiniteExponentialFamily

/-!
# Tests for Kullback–Leibler control

* The Gibbs variational bound `∑ₓ q x (⟪φ x, θ⟫ - log q x) ≤ log ∑ₓ exp ⟪φ x, θ⟫`
  (`FiniteExponentialFamily.sum_mul_inner_sub_log_le`) is the horizon-one case of the first
  theorem, with `B x y = exp ⟪φ y, θ⟫`.
* Horizon one from state `0`, with weights `1` and `2`: `Z = 3`, and the uniform Markov law has
  objective `(3/2) log 2 = log 3 - KL`, below `log 3`.
* The long-run case for `B = !![2, 1; 1, 2]`: `ρ = 3`, `v = (1, 1)`, the optimal matrix has rows
  `(2/3, 1/3)` and `(1/3, 2/3)`, and the uniform matrix with its uniform stationary law has
  long-run objective `(3/2) log 2 = log 3 - (1/2) log (9/8)`.
* For an irreducible `B`, the Perron–Frobenius theorem gives the `ρ` and `v` of the second theorem.
-/

open Finset Real Matrix Cslib.Algorithms.Lean.MarkovDecision.KLControl

namespace CSLibExtTest.Algorithms.Lean.MDP.KLControl

/-! ### The Gibbs variational bound as the horizon-one case -/

/-- The Gibbs variational bound for finite exponential families follows from the first theorem
with one step and `B x y = exp ⟪φ y, θ⟫`. -/
example {X E : Type*} [Fintype X] [Nonempty X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : X → E) (θ : E) {q : X → ℝ} (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1) :
    ∑ x, q x * (inner ℝ (φ x) θ - log (q x)) ≤
      MathlibExt.Probability.FiniteExponentialFamily.logPartition φ θ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  set e : (Fin 1 → X) ≃ X := Equiv.funUnique (Fin 1) X
  have hw : ∀ p : Fin 1 → X, ∏ t, (fun _ y ↦ exp (inner ℝ (φ y) θ) : X → X → ℝ)
      (vecCons x₀ p t.castSucc) (p t) = exp (inner ℝ (φ (e p)) θ) := fun p ↦ by
    simp [e, Equiv.funUnique]
  have hZ : ∑ p : Fin 1 → X, exp (inner ℝ (φ (e p)) θ) =
      MathlibExt.Probability.FiniteExponentialFamily.partitionSum φ θ := by
    rw [e.sum_comp (fun x ↦ exp (inner ℝ (φ x) θ))]
    rfl
  have h := klControl_finiteHorizon (B := fun _ y ↦ exp (inner ℝ (φ y) θ))
    (fun _ _ ↦ (exp_pos _).le) 1 x₀
  simp only [hw, hZ] at h
  have hZpos := MathlibExt.Probability.FiniteExponentialFamily.partitionSum_pos φ θ
  have h1 := ((h hZpos).1 (fun p ↦ q (e p)) (fun p ↦ hq0 _)
    (by rw [e.sum_comp q, hq1]) fun p _ ↦ exp_pos _).2.1
  rw [e.sum_comp (fun x ↦ q x * log (exp (inner ℝ (φ x) θ) / q x))] at h1
  have hterm : ∀ x, q x * (inner ℝ (φ x) θ - log (q x)) =
      q x * log (exp (inner ℝ (φ x) θ) / q x) := by
    intro x
    rcases (hq0 x).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · rw [log_div (exp_pos _).ne' h0.ne', log_exp]
  rw [sum_congr rfl fun x _ ↦ hterm x]
  exact h1

/-! ### Horizon one, exact numbers -/

/-- Weights `1` and `2` from state `0`; the weights from state `1` play no role. -/
def B₁ : Fin 2 → Fin 2 → ℝ := fun x y ↦ if x = 0 ∧ y = 1 then 2 else 1

theorem sum_fin_one {f : (Fin 1 → Fin 2) → ℝ} : ∑ p, f p = f ![0] + f ![1] := by
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
  congr 1 <;> exact congrArg f (funext fun i ↦ by fin_cases i; rfl)

theorem log_two_mul_two : log (2 * 2) = 2 * log 2 := by
  rw [log_mul two_ne_zero two_ne_zero]
  ring

/-- The uniform Markov law has objective `(3/2) log 2`, its path law is `(1/2, 1/2)`, and the
theorem gives `(3/2) log 2 = log 3 - KL((1/2, 1/2) ‖ (1/3, 2/3))` and `(3/2) log 2 ≤ log 3`. -/
example : (3 / 2 : ℝ) * log 2 = log 3 - ((1 / 2) * log (3 / 2) + (1 / 2) * log (3 / 4)) ∧
    (3 / 2 : ℝ) * log 2 ≤ log 3 := by
  have h := klControl_finiteHorizon (B := B₁) (fun x y ↦ by unfold B₁; split_ifs <;> norm_num)
    1 0
  have hZ : ∑ p : Fin 1 → Fin 2, ∏ t, B₁ (vecCons 0 p t.castSucc) (p t) = 3 := by
    rw [sum_fin_one]
    simp [B₁]
    norm_num
  simp only [hZ] at h
  obtain ⟨-, h2, -⟩ := h (by norm_num)
  have hu := h2 (fun _ _ _ ↦ 1 / 2) (fun _ _ _ ↦ by norm_num)
    (fun _ _ ↦ by rw [Fin.sum_univ_two]; norm_num) fun p _ ↦ by
      rw [Fin.prod_univ_one]
      unfold B₁
      split_ifs <;> norm_num
  obtain ⟨-, hJ, hle, -⟩ := hu
  have e1 : ∑ p : Fin 1 → Fin 2, (∏ t : Fin 1, (fun _ _ _ ↦ (1 / 2 : ℝ)) t
      (vecCons 0 p t.castSucc) (p t)) * ∑ t : Fin 1, log (B₁ (vecCons 0 p t.castSucc) (p t) /
        (fun _ _ _ ↦ (1 / 2 : ℝ)) t (vecCons 0 p t.castSucc) (p t)) = 3 / 2 * log 2 := by
    rw [sum_fin_one]
    simp [B₁]
    rw [log_two_mul_two]
    ring
  have e2 : ∑ p : Fin 1 → Fin 2, (∏ t : Fin 1, (fun _ _ _ ↦ (1 / 2 : ℝ)) t
      (vecCons 0 p t.castSucc) (p t)) * log ((∏ t : Fin 1, (fun _ _ _ ↦ (1 / 2 : ℝ)) t
        (vecCons 0 p t.castSucc) (p t)) / ((∏ t, B₁ (vecCons 0 p t.castSucc) (p t)) / 3)) =
      (1 / 2) * log (3 / 2) + (1 / 2) * log (3 / 4) := by
    rw [sum_fin_one]
    simp [B₁]
    norm_num
  rw [e1, e2] at hJ
  rw [e1] at hle
  exact ⟨hJ, hle⟩

/-! ### The long-run case, exact numbers -/

/-- `B = !![2, 1; 1, 2]`. -/
def B₂ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

/-- The uniform transition matrix. -/
noncomputable def U : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

/-- With `ρ = 3` and `v = (1, 1)`: the optimal matrix has rows `(2/3, 1/3)` and `(1/3, 2/3)`, and
the uniform matrix, with its uniform stationary law, has long-run objective
`(3/2) log 2 = log 3 - (1/2) log (9/8)`, below `log 3`. -/
example : (∀ x y, B₂ x y * 1 / (3 * 1) = !![2 / 3, 1 / 3; 1 / 3, 2 / 3] x y) ∧
    (3 / 2 : ℝ) * log 2 = log 3 - (1 / 2) * log (9 / 8) ∧ (3 / 2 : ℝ) * log 2 ≤ log 3 := by
  have hBv : B₂ *ᵥ (fun _ ↦ (1 : ℝ)) = (3 : ℝ) • fun _ ↦ (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [B₂, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have h := klControl_stationary (B := B₂) (v := fun _ ↦ 1)
    (fun x y ↦ by fin_cases x <;> fin_cases y <;> simp [B₂]) (fun _ ↦ one_pos) (by norm_num) hBv
  obtain ⟨-, -, hmain, -⟩ := h
  have hν : (fun _ ↦ (1 / 2 : ℝ)) ᵥ* U = fun _ ↦ 1 / 2 := by
    ext j
    fin_cases j <;> simp [U, vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  obtain ⟨hid, hle, -⟩ := hmain U (fun _ ↦ 1 / 2)
    (fun x y ↦ by fin_cases x <;> fin_cases y <;> simp [U])
    (fun x ↦ by fin_cases x <;> simp [U, Fin.sum_univ_two] <;> norm_num)
    (fun x y _ ↦ by fin_cases x <;> fin_cases y <;> simp [B₂])
    (fun _ ↦ by norm_num) (by simp) hν
  have hJ : ∑ x : Fin 2, (1 / 2 : ℝ) * ∑ y, U x y * log (B₂ x y / U x y) = 3 / 2 * log 2 := by
    simp [U, B₂, Fin.sum_univ_two]
    rw [log_two_mul_two]
    ring
  have hK : ∑ x : Fin 2, (1 / 2 : ℝ) * ∑ y, U x y * log (U x y /
      (Matrix.of fun x y ↦ B₂ x y * (fun _ ↦ (1 : ℝ)) y / (3 * (fun _ ↦ (1 : ℝ)) x)) x y) =
      (1 / 2) * log (9 / 8) := by
    have e1 : log (9 / 8 : ℝ) = log (3 / 4) + log (3 / 2) := by
      rw [← log_mul (by norm_num) (by norm_num)]
      norm_num
    simp [U, B₂, Fin.sum_univ_two, e1]
    norm_num
    ring
  rw [hJ, hK] at hid
  rw [hJ] at hle
  refine ⟨fun x y ↦ ?_, hid, hle⟩
  fin_cases x <;> fin_cases y <;> simp [B₂]

/-! ### Irreducible matrices -/

/-- For an irreducible `B`, the Perron–Frobenius theorem gives `ρ > 0` and `v > 0` with
`B v = ρ v`, and the long-run objective of every admissible transition matrix with a stationary
law is at most `log ρ`, with equality for the optimal matrix and a stationary law of it. -/
example {S : Type*} [Fintype S] [Nonempty S] {B : Matrix S S ℝ} (hB : B.IsIrreducible) :
    ∃ ρ > 0, (∀ (u : Matrix S S ℝ) (ν : S → ℝ), (∀ x y, 0 ≤ u x y) → (∀ x, ∑ y, u x y = 1) →
      (∀ x y, 0 < u x y → 0 < B x y) → (∀ x, 0 ≤ ν x) → ∑ x, ν x = 1 → ν ᵥ* u = ν →
      ∑ x, ν x * ∑ y, u x y * log (B x y / u x y) ≤ log ρ) ∧
    ∃ (u : Matrix S S ℝ) (ν : S → ℝ), (∀ x, ∑ y, u x y = 1) ∧ (∀ x y, 0 < u x y → 0 < B x y) ∧
      (∀ x, 0 ≤ ν x) ∧ ∑ x, ν x = 1 ∧ ν ᵥ* u = ν ∧
      ∑ x, ν x * ∑ y, u x y * log (B x y / u x y) = log ρ := by
  classical
  obtain ⟨ρ, v, hρ, hv, hBv, -⟩ := hB.perron_frobenius
  obtain ⟨h1, h2, h3, ν, hν0, hν1, hν, hval⟩ := klControl_stationary hB.nonneg hv hρ hBv
  exact ⟨ρ, hρ, fun u ν' hu0 hu1 hs hν0' hν1' hν' ↦ (h3 u ν' hu0 hu1 hs hν0' hν1' hν').2.1,
    _, ν, h1, fun x y h ↦ (h2 x y).1 h, hν0, hν1, hν, hval⟩

end CSLibExtTest.Algorithms.Lean.MDP.KLControl
