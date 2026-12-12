/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.ExplicitRungeKuttaIncrement
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter Topology
open MathlibExt.Analysis.ODE.ImplicitRungeKutta
open ButcherTableau

-- The second abscissa 1/2 is not its matrix row sum -2. The weights sum to one
-- but their absolute mass is three. The first abscissa is zero as in the classical family.
private noncomputable def pair : ButcherTableau 2 where
  a := !![0, 0; -2, 0]
  b := ![-1, 2]
  c := ![0, 1 / 2]

private theorem pair_explicit : pair.IsExplicit := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [pair] at *

private theorem pair_consistent : pair.IsConsistent := by
  norm_num [IsConsistent, pair, Fin.sum_univ_two]

example : ¬ pair.HasRowSumNodes := by
  intro H
  have := H (1 : Fin 2)
  norm_num [pair, Fin.sum_univ_two] at this

example : pair.increment (fun t x : ℝ ↦ t + x) 0 1 1 = -2 := by
  norm_num [increment, stageField, explicitStages, explicitStageRow, pair,
    Fin.sum_univ_two, smul_eq_mul]

example (f : ℝ → ℝ → ℝ) (t y : ℝ) : pair.increment f t y 0 = f t y :=
  increment_zero pair_explicit pair_consistent f t y

example (f : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (t : ℝ) : pair.truncation f y t 0 = -f t (y t) := by
  simp [truncation, increment_zero pair_explicit pair_consistent]

example : pair.incrementBound 1 1 = 9 := by
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  norm_num [incrementBound, weightMass, maxRowMass, Fin.sum_univ_two, hu, pair,
    Finset.sup_insert, Finset.sup_singleton]

-- The exponent of the derivative-stage estimate is attained at the second stage.
example : ‖pair.stageField (fun t x : ℝ ↦ t - x) 0 1 1 1 -
    pair.stageField (fun t x : ℝ ↦ t - x) 0 0 1 1‖ = 3 := by
  norm_num [stageField, explicitStages, explicitStageRow, pair, Fin.sum_univ_two,
    smul_eq_mul, Real.norm_eq_abs]

-- For B > 0 the coefficient is the exponential difference quotient, not D or D exp(BD).
example (D : ℝ) : gronwallBound 0 2 1 D = (Real.exp (2 * D) - 1) / 2 := by
  simp [gronwallBound, div_eq_inv_mul]

-- The time-dependent field f(t,x)=t has zero state Lipschitz constant but nonzero defect.
private theorem time_increment (t y h : ℝ) : pair.increment (fun t _ : ℝ ↦ t) t y h = t + h := by
  simp [increment, stageField, pair, Fin.sum_univ_two, smul_eq_mul]
  ring

private theorem time_truncation (t : ℝ) {h : ℝ} (hh : h ≠ 0) :
    pair.truncation (fun t _ : ℝ ↦ t) (fun x ↦ x ^ 2 / 2) t h = -(h / 2) := by
  rw [truncation, time_increment, smul_eq_mul]
  field_simp
  ring

-- Two half-steps give error 1/4: equality in the zero-constant bound with K=1/2, D=1, p=1.
example : ‖(1 : ℝ) ^ 2 / 2 - pair.trajectory (fun t _ : ℝ ↦ t) 0 (1 / 2) 0 2‖ = 1 / 4 ∧
    gronwallBound 0 (pair.incrementBound 0 1) 1 1 * ((1 / 2 : ℝ) * (1 / 2) ^ 1) = 1 / 4 := by
  norm_num [trajectory, time_increment, gronwallBound, incrementBound, Real.norm_eq_abs]

example : ‖(1 : ℝ) ^ 2 / 2 - pair.trajectory (fun t _ : ℝ ↦ t) 0 (1 / 2) 0 2‖ ≤ 1 / 4 := by
  have H := global_error_le_of_order (f := fun t _ : ℝ ↦ t) (y := fun t ↦ t ^ 2 / 2)
    (L := 0) (h₀ := 1) (t₀ := 0) (D := 1) (h := 1 / 2) pair_explicit 1
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by constructor <;> norm_num) 2 (by norm_num)
    (fun t _ ↦ LipschitzWith.const t)
    (by
      intro k hk i
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl <;> fin_cases i <;> norm_num [pair])
    (by intro k _; rw [time_truncation _ (by norm_num)]; norm_num)
  norm_num [gronwallBound, incrementBound] at H
  simpa using H

-- A genuinely varying number of steps reaches the fixed physical endpoint one. The
-- initial data 1/(m+1) tend to zero but are never the exact starting value.
example : Tendsto (fun m : ℕ ↦ pair.trajectory (fun _ _ : ℝ ↦ 0) 0
    (1 / (m + 1 : ℝ)) (1 / (m + 1 : ℝ)) (m + 1)) atTop (𝓝 0) := by
  let h (m : ℕ) : ℝ := 1 / (m + 1 : ℝ)
  have hh : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply trajectory_tendsto (y := fun _ ↦ (0 : ℝ)) (a := 0) (D := 1) (x := 1)
    (L := 0) (step := h) (n := fun m ↦ m + 1) pair_explicit pair_consistent
    (by constructor <;> norm_num) continuousOn_const (fun _ _ ↦ LipschitzWith.const 0)
    (fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt) hh hh
  · convert! (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)) using 1
    ext m
    simp [h, Nat.cast_add_one, mul_inv_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0)]
  · apply Eventually.of_forall
    intro m
    have hu : ((m + 1 : ℕ) : ℝ) * h m = 1 := by simp [h]; field_simp
    refine ⟨by dsimp [h]; positivity, hu.le, ?_⟩
    intro k hk i
    have hk' : (k : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ hk
    fin_cases i <;> simp [pair, h, Set.mem_Icc] <;>
      constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α := ℝ) k]

-- The bundled statement reads the zero-constant order bound as `K (X - x₀) hᵖ`: two half-steps
-- for `y' = t` on `[0, 1]` give error at most `(1/2) · 1 · (1/2)`.
example : ‖(1 : ℝ) ^ 2 / 2 - pair.trajectory (fun t _ : ℝ ↦ t) 0 (1 / 2) 0 2‖ ≤ 1 / 4 := by
  have H := (lipschitz_increment_and_convergence pair_explicit (f := fun t _ : ℝ ↦ t)
    (x₀ := 0) (X := 1) (L := 0) continuous_fst.continuousOn
    (fun t _ ↦ LipschitzWith.const t)).2.2.2 (fun t ↦ t ^ 2 / 2) 1 (1 / 2) 1 (1 / 2) 2
    (by norm_num) (by constructor <;> norm_num) (by norm_num)
    (by
      intro k hk i
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl <;> fin_cases i <;> norm_num [pair])
    (by intro k _; rw [time_truncation _ (by norm_num)]; norm_num)
  norm_num [incrementBound] at H
  simpa using H
