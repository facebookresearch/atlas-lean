/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.NeuralPopulation.WilsonCowanHopfOnset
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic.NormNum

/-! Tests for the Hopf onset criterion of a Wilson–Cowan node. With logistic gains and weights
`12, 12, 12, 4` the eigenvalues at the equilibrium `(1/2, 1/2)` are `± i √5`, and the node is the
one-region connectome model. With linear gains, which that model does not allow, and unequal time
constants they are `± 2 i`. There is no imaginary pair when the trace is `0` but the determinant is
`0` too, nor when the determinant is positive but the trace is not `0`. -/

namespace DomainsTest.Biology.Biophysics.NeuralPopulation.WilsonCowanHopfOnset

open Domains.Biology.Biophysics.NeuralPopulation
open WantedExt.Biology.WilsonCowanConnectomeWanted (coupled_wilson_cowan_connectome)

private theorem contDiff_sigmoid_one : ContDiff ℝ 1 Real.sigmoid := contDiff_sigmoid.of_le le_top

private theorem deriv_sigmoid_zero : deriv Real.sigmoid 0 = 1 / 4 := by
  rw [Real.deriv_sigmoid]
  norm_num [Real.sigmoid_zero]

-- Logistic gains, weights `12, 12, 12, 4`, unit time constants and inputs `0` and `-4`: at the
-- equilibrium `(1/2, 1/2)` both slopes are `1/4` and the eigenvalues are `± i √5`.
example : spectrum ℂ ((!![2, -3; 3, -2] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) =
    {((√5 : ℝ) : ℂ) * Complex.I, -(((√5 : ℝ) : ℂ) * Complex.I)} := by
  have h := (wilsonCowanNode_hopf_onset_criterion (cEE := 12) (cEI := 12) (cIE := 12) (cII := 4)
    (τE := 1) (τI := 1) (P := 0) (Q := -4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    one_pos one_pos contDiff_sigmoid_one contDiff_sigmoid_one (E := 1 / 2) (I := 1 / 2)
    (by norm_num [Real.sigmoid_zero]) (by norm_num [Real.sigmoid_zero])
    (by norm_num [deriv_sigmoid_zero]) (by norm_num [deriv_sigmoid_zero])).2.2.2
  norm_num [deriv_sigmoid_zero] at h
  exact h

-- That node is the connectome model with one region, whose field vanishes at `(1/2, 1/2)`.
example : (coupled_wilson_cowan_connectome 1 le_rfl 12 12 12 4 1 1 0 0 0 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) one_pos one_pos le_rfl le_rfl le_rfl 0
    (fun _ _ => le_rfl) (fun _ => 0) (fun _ => -4) Real.sigmoid Real.sigmoid
    (contDiff_sigmoid.of_le le_top) (contDiff_sigmoid.of_le le_top) Real.sigmoid_strictMono
    Real.sigmoid_strictMono (fun u => ⟨Real.sigmoid_nonneg u, Real.sigmoid_le_one u⟩)
    (fun u => ⟨Real.sigmoid_nonneg u, Real.sigmoid_le_one u⟩)).1
      (fun _ => 1 / 2, fun _ => 1 / 2) = 0 := by
  have h := (wilsonCowanNode_hopf_onset_criterion (cEE := 12) (cEI := 12) (cIE := 12) (cII := 4)
    (τE := 1) (τI := 1) (P := 0) (Q := -4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    one_pos one_pos contDiff_sigmoid_one contDiff_sigmoid_one (E := 1 / 2) (I := 1 / 2)
    (by norm_num [Real.sigmoid_zero]) (by norm_num [Real.sigmoid_zero])
    (by norm_num [deriv_sigmoid_zero]) (by norm_num [deriv_sigmoid_zero])).1
    (contDiff_sigmoid.of_le le_top) (contDiff_sigmoid.of_le le_top) Real.sigmoid_strictMono
    Real.sigmoid_strictMono (fun u => ⟨Real.sigmoid_nonneg u, Real.sigmoid_le_one u⟩)
    (fun u => ⟨Real.sigmoid_nonneg u, Real.sigmoid_le_one u⟩) 0 (fun _ _ => le_rfl)
    ![1 / 2, 1 / 2]
  refine h.trans ?_
  ext <;> norm_num [Real.sigmoid_zero]

-- With weights `12, 8, 8, 4` and inputs `-2` and `-2` the trace is still `0`, but so is the
-- determinant: there is no imaginary pair.
example : ¬ ∃ ω : ℝ, 0 < ω ∧
    (ω : ℂ) * Complex.I ∈
      spectrum ℂ ((!![2, -2; 2, -2] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) ∧
    -((ω : ℂ) * Complex.I) ∈
      spectrum ℂ ((!![2, -2; 2, -2] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) := by
  have h := (wilsonCowanNode_hopf_onset_criterion (cEE := 12) (cEI := 8) (cIE := 8) (cII := 4)
    (τE := 1) (τI := 1) (P := -2) (Q := -2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    one_pos one_pos contDiff_sigmoid_one contDiff_sigmoid_one (E := 1 / 2) (I := 1 / 2)
    (by norm_num [Real.sigmoid_zero]) (by norm_num [Real.sigmoid_zero])
    (by norm_num [deriv_sigmoid_zero]) (by norm_num [deriv_sigmoid_zero])).2.2.1
  norm_num [deriv_sigmoid_zero] at h
  simpa using h

-- Linear gains, weights `5, 4, 4, 1`, time constants `2` and `1` and no input: at the origin both
-- slopes are `1` and the eigenvalues are `± 2 i`.
example : spectrum ℂ ((!![2, -2; 4, -2] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) =
    {((2 : ℝ) : ℂ) * Complex.I, -(((2 : ℝ) : ℂ) * Complex.I)} := by
  have h := (wilsonCowanNode_hopf_onset_criterion (cEE := 5) (cEI := 4) (cIE := 4) (cII := 1)
    (τE := 2) (τI := 1) (P := 0) (Q := 0) (by norm_num) (by norm_num) (by norm_num) one_pos two_pos
    one_pos (contDiff_id (𝕜 := ℝ) (E := ℝ)) (contDiff_id (𝕜 := ℝ) (E := ℝ)) (E := 0) (I := 0)
    (by simp) (by simp) (by simp) (by simp)).2.2.2
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq two_pos.le
  norm_num [h4] at h
  simpa using h

-- With `cEE = 4` instead the determinant is still positive, but the trace is not `0`: there is no
-- imaginary pair.
example : ¬ ∃ ω : ℝ, 0 < ω ∧
    (ω : ℂ) * Complex.I ∈
      spectrum ℂ ((!![3 / 2, -2; 4, -2] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) ∧
    -((ω : ℂ) * Complex.I) ∈
      spectrum ℂ ((!![3 / 2, -2; 4, -2] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) := by
  have h := (wilsonCowanNode_hopf_onset_criterion (cEE := 4) (cEI := 4) (cIE := 4) (cII := 1)
    (τE := 2) (τI := 1) (P := 0) (Q := 0) (by norm_num) (by norm_num) (by norm_num) one_pos two_pos
    one_pos (contDiff_id (𝕜 := ℝ) (E := ℝ)) (contDiff_id (𝕜 := ℝ) (E := ℝ)) (E := 0) (I := 0)
    (by simp) (by simp) (by simp) (by simp)).2.2.1
  norm_num at h
  simpa using h

end DomainsTest.Biology.Biophysics.NeuralPopulation.WilsonCowanHopfOnset
