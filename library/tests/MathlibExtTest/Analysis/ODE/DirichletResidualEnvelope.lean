/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.ODE.DirichletResidualEnvelope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.Linarith

open Set Real

-- Jiří Lebl, Basic Analysis II, v6.3, §11.4, Exercise 11.4.10(a–d), p. 168.
-- Values at zero; the real derivative formulas; positivity of cosh, strict monotonicity and
-- bijectivity of real sinh; and the squared hyperbolic identity (also valid over ℂ).
example : Complex.sinh 0 = 0 ∧ Complex.cosh 0 = 1 ∧
    deriv Real.sinh = Real.cosh ∧ deriv Real.cosh = Real.sinh ∧
    (∀ x : ℝ, 0 < cosh x) ∧ StrictMono Real.sinh ∧ Function.Bijective Real.sinh ∧
    ∀ z : ℂ, Complex.cosh z ^ 2 = 1 + Complex.sinh z ^ 2 := by
  refine ⟨Complex.sinh_zero, Complex.cosh_zero, deriv_sinh, deriv_cosh, cosh_pos, sinh_strictMono,
    ⟨sinh_strictMono.injective, fun y => ⟨arsinh y, sinh_arsinh y⟩⟩, fun z => ?_⟩
  rw [Complex.cosh_sq, add_comm]

-- A variable potential: for u=1−x² and q=1+x² on [-1,1], the residual is x⁴−3.
-- The envelope bounds the solution at every x, not just at its maximum.
example {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |1 - x^2| ≤ 3 * (1 - cosh x / cosh 1) := by
  let u (y : ℝ) := 1 - y^2
  let q (y : ℝ) := 1 + y^2
  have e (y : ℝ) : iteratedDeriv 2 u y = -2 := by
    dsimp only [u]; rw [iteratedDeriv_const_sub (by decide : 0 < 2) 1, iteratedDeriv_neg,
      iteratedDeriv_pow]; norm_num [Nat.descFactorial]
  have hres (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) : |iteratedDeriv 2 u y - q y * u y| ≤ 3 := by
    rw [e]; change |(-2 : ℝ) - (1 + y^2) * (1 - y^2)| ≤ 3
    have hy' : 0 ≤ 1 + y := by linarith [hy.1]
    have h₁ : y^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy.2.le) hy']
    have h₂ : (y^2)^2 ≤ 1 := pow_le_one₀ (sq_nonneg _) h₁
    apply abs_le.mpr; constructor <;> nlinarith [sq_nonneg (y^2)]
  have H := abs_le_cosh_dirichlet_envelope (r := 1) (k := 1) (M := 3) (by norm_num)
    (by norm_num) (by norm_num) (u := u) (q := q) (by dsimp [u]; fun_prop) (by dsimp [u]; fun_prop)
    (by norm_num [u]) (by norm_num [u]) (fun y _ => by dsimp [q]; nlinarith [sq_nonneg y]) hres hx
  simpa [u] using H

-- For length two and lower potential four, the exact universal bound is
-- (1−1/cosh(2))/4. In particular zero is impossible and 1/4 works.
private abbrev cert (C : ℝ) :=
  ∀ u q : ℝ → ℝ, ContinuousOn u (Icc (-1) 1) → ContDiffOn ℝ 2 u (Ioo (-1) 1) →
    u (-1) = 0 → u 1 = 0 → (∀ x ∈ Ioo (-1) 1, 4 ≤ q x) →
    (∀ x ∈ Ioo (-1) 1, |iteratedDeriv 2 u x - q x * u x| ≤ 1) → ∀ x ∈ Icc (-1) 1, |u x| ≤ C

example : ¬ cert 0 ∧ cert (1/4) := by
  have H (C : ℝ) : cert C ↔ (1 - 1 / cosh 2) / 4 ≤ C := by
    simpa only [cert, mul_one, show (2 : ℝ)^2 = 4 by norm_num] using
      dirichlet_uniform_bound_iff (r := 1) (k := 2) (by norm_num) (by norm_num) C
  constructor
  · intro h
    have hp : 1 < cosh 2 := one_lt_cosh.mpr (by norm_num)
    have hlt : 1 / cosh 2 < 1 := (div_lt_one (cosh_pos _)).mpr hp
    linarith [(H 0).mp h]
  · apply (H _).mpr; linarith [one_div_pos.mpr (cosh_pos 2)]
