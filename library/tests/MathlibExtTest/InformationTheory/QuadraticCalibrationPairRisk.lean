/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.QuadraticCalibrationPairRisk
import Mathlib.Tactic

open InformationTheory

-- Even a calibrated bin at an interior probability has strictly positive paired estimation risk
-- for every number `N = n + 2 ≥ 2` of independent outcomes in the bin, despite its true error
-- being zero. One outcome has no pair of distinct observations.
example (n : ℕ) (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    let N := (n : ℝ) + 2
    let E : (ℕ → ℝ) → ℝ := Nat.rec (fun g : ℕ → ℝ => g 0)
      (fun _ e g => (1-p)*e g+p*e (fun j => g (j+1))) (n+2)
    let U := fun k : ℕ => (k:ℝ)*(k-1:ℝ)/(N*(N-1))-2*p*k/N+p^2
    0 < E (fun k => (U k)^2) := by
  intro N E U
  have e := (quadratic_calibration_pair_risk n p p).2
  change E (fun k => (U k-(p-p)^2)^2)=
    4*(p-p)^2*(p*(1-p))/N+2*(p*(1-p))^2/(N*(N-1)) at e
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_div,
    sub_zero, zero_add] at e
  rw [e]
  have a := hp.1; have b := sub_pos.mpr hp.2
  have den : 0 < N-1 := by dsimp only [N]; have := Nat.cast_nonneg (α:=ℝ) n; linarith
  have pos : 0 < N := by dsimp only [N]; positivity
  positivity
