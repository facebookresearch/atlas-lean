/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PotentialTheory.SectorRadialEuler
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.IntermediateValue

/-! # Recovering coefficients and testing a fractional sector mode -/

open SectorMode Set

-- Two values determine the growing and decaying coefficients of a mode of order one.
example {R : ℝ → ℝ} (hR : DifferentiableOn ℝ R (Ioi 0))
    (hdR : DifferentiableOn ℝ (deriv R) (Ioi 0))
    (he : ∀ r ∈ Ioi (0 : ℝ), r ^ 2 * deriv (deriv R) r + r * deriv R r - R r = 0)
    (h₁ : R 1 = 1) (h₂ : R 2 = 5) :
    ∀ r : ℝ, 0 < r → R r = 3 * r - 2 * r⁻¹ := by
  have hm := radial_euler_iff Real.pi_pos Nat.one_pos isOpen_Ioi isConnected_Ioi
    (Subset.rfl : Ioi (0 : ℝ) ⊆ Ioi 0) hR hdR
  have hν : ((1 : ℕ) : ℝ) * Real.pi / Real.pi = 1 := by
    rw [Nat.cast_one, one_mul, div_self Real.pi_ne_zero]
  rw [hν] at hm
  obtain ⟨A, B, h⟩ := hm.mp (by simpa only [one_pow, one_mul] using he)
  have hf (r : ℝ) (hr : 0 < r) : R r = A * r + B * r⁻¹ := by
    have h' := h r hr
    rw [Real.rpow_neg hr.le, Real.rpow_one] at h'
    exact h'
  have ha := hf 1 one_pos
  have hb := hf 2 zero_lt_two
  norm_num [h₁, h₂] at ha hb
  have hA : A = 3 := by linarith
  have hB : B = -2 := by linarith
  intro r hr
  rw [hf r hr, hA, hB, neg_mul, sub_eq_add_neg]

-- On an annulus both powers can occur. The opening 2π gives a nonintegral order.
example :
    let R : ℝ → ℝ := fun r => r ^ (1 / 2 : ℝ) + r ^ (-(1 / 2 : ℝ))
    ∀ r ∈ Ioo (1 : ℝ) 4,
      r ^ 2 * deriv (deriv R) r + r * deriv R r - (1 / 2 : ℝ) ^ 2 * R r = 0 := by
  intro R
  let p : ℝ := 1 / 2
  let D := fun x : ℝ => p * x ^ (p - 1) + (-p) * x ^ (-p - 1)
  have hpos : Ioo (1 : ℝ) 4 ⊆ Ioi 0 := by
    intro x hx
    exact zero_lt_one.trans hx.1
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt R (D x) x :=
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).fun_add
      (Real.hasDerivAt_rpow_const (p := -p) (Or.inl hx.ne'))
  have hR : DifferentiableOn ℝ R (Ioo 1 4) :=
    fun x hx => (hd x (hpos hx)).differentiableAt.differentiableWithinAt
  have hD : DifferentiableOn ℝ D (Ioo 1 4) := by
    intro x hx
    have hx₀ : 0 < x := hpos hx
    have h₁ := Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx₀.ne')
    have h₂ := Real.hasDerivAt_rpow_const (p := -p - 1) (Or.inl hx₀.ne')
    exact ((h₁.const_mul p).fun_add (h₂.const_mul (-p))).differentiableAt.differentiableWithinAt
  have hdR : DifferentiableOn ℝ (deriv R) (Ioo 1 4) :=
    hD.congr fun x hx => (hd x (hpos hx)).deriv
  have ha : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hν : ((1 : ℕ) : ℝ) * Real.pi / (2 * Real.pi) = 1 / 2 := by
    rw [Nat.cast_one, one_mul, div_eq_div_iff ha.ne' two_ne_zero, one_mul, mul_comm]
  have hm := radial_euler_iff ha Nat.one_pos isOpen_Ioo
    (isConnected_Ioo (by norm_num : (1 : ℝ) < 4)) hpos hR hdR
  rw [hν] at hm
  exact hm.mpr ⟨1, 1, fun x _ => by simp [R]⟩

-- A nonzero constant would solve the zero mode, which is excluded.
example : ¬ ∃ A B : ℝ, ∀ r ∈ Ioi (0 : ℝ), 1 = A * r ^ (1 : ℝ) + B * r ^ (-1 : ℝ) := by
  have hd : DifferentiableOn ℝ (deriv (fun _ : ℝ => (1 : ℝ))) (Ioi 0) := by
    rw [deriv_const']
    exact differentiableOn_const 0
  have hm := radial_euler_iff Real.pi_pos Nat.one_pos isOpen_Ioi isConnected_Ioi
    (Subset.rfl : Ioi (0 : ℝ) ⊆ Ioi 0) (differentiableOn_const 1) hd
  rw [Nat.cast_one, one_mul, div_self Real.pi_ne_zero] at hm
  intro h
  have hn := hm.mpr h 1 one_pos
  norm_num [deriv_const'] at hn
