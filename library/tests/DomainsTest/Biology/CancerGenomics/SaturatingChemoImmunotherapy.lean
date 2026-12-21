/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SaturatingChemoImmunotherapy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for three-regime optimal dosing in chemo-immunotherapy

The source's parameter values as a witness of the model, concrete values of the vector field and
the switching potentials, the three regimes of the pointwise minimizers with positive and negative
examples, the strict Legendre condition, and the sign rule of the log-kill model, including its
singular case.
-/

open Set Real
open Domains.Biology.CancerGenomics.SaturatingChemoImmunotherapy

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.SaturatingChemoImmunotherapy

/-- The parameter values of the source's Table 1 (a witness of `Params`). -/
noncomputable def tableOne : Params where
  ξ := 0.5618
  xInf := 780
  θ := 1
  α := 1
  a := 0.00726
  b := 0.00264
  γ := 0.1181
  δ := 0.3745
  κ := 2
  ν := 1
  σ := 0.1
  ψ := 2
  μ := 0.45

/-- The source's running state cost `ℓ₁ x + ℓ₂ y + ℓ₃ z + C`. -/
def linearStateCost (ℓ₁ ℓ₂ ℓ₃ C : ℝ) (w : Fin 3 → ℝ) : ℝ :=
  ℓ₁ * w 0 + ℓ₂ * w 1 + ℓ₃ * w 2 + C

/-- Proposition 1 applies to the source's Case A: Table 1, `ℓ₁ = ℓ₂ = ℓ₃ = 0` and `C = 1` (so
`ℓ(w) = 1`), `(A, B) = (1, 0.3)` and unit dose bounds, at the initial state `(650, 0.1, 400)` and
any costate. -/
example (p : Fin 3 → ℝ) :=
  hamiltonian_pointwise_minimizers tableOne (linearStateCost 0 0 0 1) (A := 1) (B := 0.3)
    (uMax := 1) (vMax := 1) one_pos (by norm_num) zero_le_one zero_le_one ![650, 0.1, 400] p

/-- Unit parameters, with carrying capacity `2`. -/
def P₁ : Params where
  ξ := 1
  xInf := 2
  θ := 1
  α := 1
  a := 1
  b := 1
  γ := 1
  δ := 1
  κ := 1
  ν := 1
  σ := 1
  ψ := 1
  μ := 1

/-- The state `x = y = z = 1`. -/
def w₁ : Fin 3 → ℝ := ![1, 1, 1]

/-- The vector field of `P₁` at `w₁` with `u = v = 1`:
`(1 · (1 - 1/2) - 1 - 1/2, 0 + 1 - 1 - 1/2 + 1/2, 1 + 1/2 - 1) = (-1, 0, 1/2)`. -/
example : field P₁ w₁ 1 1 = ![-1, 0, 1 / 2] := by
  ext i
  fin_cases i <;> norm_num [field, P₁, w₁]

/-- The log-kill vector field of `P₁` at `w₁` with `u = v = 1`: `(-3/2, 0, 1)`. -/
example : logKillField P₁ w₁ 1 1 = ![-3 / 2, 0, 1] := by
  ext i
  fin_cases i <;> norm_num [logKillField, P₁, w₁]

/-- A costate `(λ_x, λ_y, λ_z) = (9/4, 0, 0)`. -/
noncomputable def p₁ : Fin 3 → ℝ := ![9 / 4, 0, 0]

/-- The switching potentials of `P₁` at `w₁` and `p₁`: `Φ_u = -9/4`, `Φ_v = 0`. -/
theorem switchingPotentials_p₁ :
    switchingPotentialU P₁ w₁ p₁ = -9 / 4 ∧ switchingPotentialV P₁ w₁ p₁ = 0 := by
  norm_num [switchingPotentialU, switchingPotentialV, P₁, w₁, p₁]

/-- `√(9 / 4) = 3 / 2`. -/
theorem sqrt_nine_quarters : √(9 / 4 : ℝ) = 3 / 2 := by
  rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- With `A = B = 1` and unit dose bounds: the chemotherapy channel is in the interior regime
(`-4 < -9/4 < -1`), with `u* = -1 + √(9/4) = 1/2`, and the immunotherapy channel is in the regime
of `0` (`Φ_v = 0 ≥ -1`). -/
theorem optimalDoses_p₁ :
    saturatingArgmin 1 (switchingPotentialU P₁ w₁ p₁) 1 = 1 / 2 ∧
      saturatingArgmin 1 (switchingPotentialV P₁ w₁ p₁) 1 = 0 := by
  rw [switchingPotentials_p₁.1, switchingPotentials_p₁.2]
  refine ⟨?_, saturatingArgmin_of_neg_le (by norm_num)⟩
  rw [saturatingArgmin_of_lt_of_lt (by norm_num) (by norm_num),
    show -(-9 / 4 : ℝ) / 1 = 9 / 4 by norm_num, sqrt_nine_quarters]
  norm_num

/-- `(1/2, 0)` minimizes the Hamiltonian over `[0, 1] × [0, 1]`. -/
example : IsMinOn (fun q : ℝ × ℝ ↦ hamiltonian P₁ (fun _ ↦ 0) 1 1 w₁ p₁ q.1 q.2)
    (Icc 0 1 ×ˢ Icc 0 1) (1 / 2, 0) :=
  ((hamiltonian_pointwise_minimizers P₁ (fun _ ↦ 0) (A := 1) (B := 1) (uMax := 1)
      (vMax := 1) one_pos one_pos zero_le_one zero_le_one w₁ p₁).2.2.1 (1 / 2) (by norm_num) 0
      (by norm_num)).2 ⟨optimalDoses_p₁.1.symm, optimalDoses_p₁.2.symm⟩

/-- The bang-bang pair `(1, 0)` does not minimize it (negative example). -/
example : ¬ IsMinOn (fun q : ℝ × ℝ ↦ hamiltonian P₁ (fun _ ↦ 0) 1 1 w₁ p₁ q.1 q.2)
    (Icc 0 1 ×ˢ Icc 0 1) (1, 0) := by
  have h := hamiltonian_pointwise_minimizers P₁ (fun _ ↦ 0) (A := 1) (B := 1) (uMax := 1)
    (vMax := 1) one_pos one_pos zero_le_one zero_le_one w₁ p₁
  rw [h.2.2.1 1 (by norm_num) 0 (by norm_num), optimalDoses_p₁.1]
  norm_num

/-- With the immunotherapy dose fixed at `v = 1`, the chemotherapy dose `0` is not even a local
minimizer of `H` on `[0, 1]` (negative example). -/
example : ¬ IsLocalMinOn (hamiltonian P₁ (fun _ ↦ 0) 1 1 w₁ p₁ · 1) (Icc 0 1) 0 := by
  have h := hamiltonian_pointwise_minimizers P₁ (fun _ ↦ 0) (A := 1) (B := 1) (uMax := 1)
    (vMax := 1) one_pos one_pos zero_le_one zero_le_one w₁ p₁
  rw [((h.1 1) 0 (by norm_num)).2, optimalDoses_p₁.1]
  norm_num

/-- The strict Legendre condition and stationarity at `u* = 1/2`, for any immunotherapy dose. -/
example (v : ℝ) : deriv (hamiltonian P₁ (fun _ ↦ 0) 1 1 w₁ p₁ · v) (1 / 2) = 0 ∧
    0 < deriv (deriv (hamiltonian P₁ (fun _ ↦ 0) 1 1 w₁ p₁ · v)) (1 / 2) := by
  have h := hamiltonian_pointwise_minimizers P₁ (fun _ ↦ 0) (A := 1) (B := 1) (uMax := 1)
    (vMax := 1) one_pos one_pos zero_le_one zero_le_one w₁ p₁
  obtain ⟨-, h₁, h₂⟩ := h.2.2.2.1
    (by rw [switchingPotentials_p₁.1]; norm_num) (by rw [switchingPotentials_p₁.1]; norm_num) v
  rw [optimalDoses_p₁.1] at h₁
  exact ⟨h₁, h₂ (1 / 2) (by norm_num)⟩

/-- The derivatives of `H` in `u` at `u = 1`: `∂H/∂u = 1 - (9/4)/4 = 7/16` and
`∂²H/∂u² = 9/16`. -/
example (v : ℝ) : deriv (hamiltonian P₁ (fun _ ↦ 0) 1 1 w₁ p₁ · v) 1 = 7 / 16 ∧
    deriv (deriv (hamiltonian P₁ (fun _ ↦ 0) 1 1 w₁ p₁ · v)) 1 = 9 / 16 := by
  rw [deriv_hamiltonian_chemo _ _ _ _ _ _ _ (by norm_num),
    deriv_deriv_hamiltonian_chemo _ _ _ _ _ _ _ (by norm_num), switchingPotentials_p₁.1]
  norm_num

/-- Log-kill model at `w₁`, `p₁`: the switching functions are `1 + Φ_u = -5/4 < 0` and
`1 + Φ_v = 1 > 0`, so the bang-bang pair `(1, 0)` minimizes its Hamiltonian over
`[0, 1] × [0, 1]`. -/
example : IsMinOn (fun q : ℝ × ℝ ↦ logKillHamiltonian P₁ (fun _ ↦ 0) 1 1 w₁ p₁ q.1 q.2)
    (Icc 0 1 ×ˢ Icc 0 1) (1, 0) := by
  rw [isMinOn_logKillHamiltonian_iff _ _ _ _ _ _ (by norm_num) (by norm_num),
    switchingPotentials_p₁.1, switchingPotentials_p₁.2]
  norm_num

/-- In the log-kill model the interior pair `(1/2, 0)` does not minimize (negative example). -/
example : ¬ IsMinOn (fun q : ℝ × ℝ ↦ logKillHamiltonian P₁ (fun _ ↦ 0) 1 1 w₁ p₁ q.1 q.2)
    (Icc 0 1 ×ˢ Icc 0 1) (1 / 2, 0) := by
  rw [isMinOn_logKillHamiltonian_iff _ _ _ _ _ _ (by norm_num) (by norm_num),
    switchingPotentials_p₁.1, switchingPotentials_p₁.2]
  norm_num

/-- A costate `(1, 0, 0)`, for which `Φ_u = -1` at `P₁` and `w₁`. -/
def p₂ : Fin 3 → ℝ := ![1, 0, 0]

/-- Singular case of the log-kill model: at `w₁`, `p₂` the switching function `1 + Φ_u` vanishes,
and every chemotherapy dose in `[0, 1]`, such as `1/3`, minimizes with `v = 0`. -/
example : IsMinOn (fun q : ℝ × ℝ ↦ logKillHamiltonian P₁ (fun _ ↦ 0) 1 1 w₁ p₂ q.1 q.2)
    (Icc 0 1 ×ˢ Icc 0 1) (1 / 3, 0) := by
  rw [isMinOn_logKillHamiltonian_iff _ _ _ _ _ _ (by norm_num) (by norm_num)]
  norm_num [switchingPotentialU, switchingPotentialV, P₁, w₁, p₂]

/-- The Hamiltonian of `P₁` with `ℓ = 0`, `A = B = 1` at `w₁`, `p₁` and `u = v = 1`, from its
definition: `1 + 1 + (9/4) · (-1) = -1/4`; the decomposition `hamiltonian_eq` gives the same
value, `1 + 1 - (9/4)/2 + 0 + (9/4)(1 · (1/2) - 1) = -1/4`. -/
example : hamiltonian P₁ (fun _ ↦ 0) 1 1 w₁ p₁ 1 1 = -1 / 4 := by
  norm_num [hamiltonian, runningCost, field, dotProduct, Fin.sum_univ_three, P₁, w₁, p₁]

/-- The minimizing doses along constant trajectories are continuous in time. -/
example : Continuous fun _ : ℝ ↦ saturatingArgmin 1 (switchingPotentialU P₁ w₁ p₁) 1 :=
  continuous_saturatingArgmin_switchingPotentialU P₁ one_pos zero_le_one continuous_const
    continuous_const

end DomainsTest.Biology.CancerGenomics.SaturatingChemoImmunotherapy
