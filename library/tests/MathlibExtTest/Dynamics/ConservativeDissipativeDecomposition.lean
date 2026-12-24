/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.ConservativeDissipativeDecomposition
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Tests for the conservative–dissipative decomposition

The one-dimensional Hamiltonian `h p = p ^ 2 - 2 p` vanishes at `0` and at `q = 2`. Its
conservative part along `[0, 2]` is computed from the definition and agrees with the general
results; the decomposition then gives `K q = q`. The quadratic Hamiltonian
`H p x = p (p - 2 x)` has steady solution `ψ x = x ^ 2`, and `x ^ 2` decreases along its
zero-momentum flow `ẋ = -2 x`.
-/

open MathlibExt.Dynamics.ConservativeDissipative Set
open scoped RealInnerProductSpace

namespace MathlibExtTest.Dynamics.ConservativeDissipativeDecomposition

private noncomputable def quadH (p : ℝ) : ℝ := p ^ 2 - 2 * p

private theorem hasDerivAt_quadH (p : ℝ) : HasDerivAt quadH (2 * p - 2) p := by
  have h1 : HasDerivAt (fun p : ℝ => p ^ 2) (2 * p) p := by simpa using hasDerivAt_pow 2 p
  have h2 : HasDerivAt (fun p : ℝ => 2 * p) 2 p := by
    simpa using (hasDerivAt_id p).const_mul (2 : ℝ)
  exact h1.sub h2

private theorem gradient_quadH (p : ℝ) : gradient quadH p = 2 * p - 2 :=
  (hasDerivAt_quadH p).hasGradientAt'.gradient

private theorem contDiff_quadH : ContDiff ℝ 2 quadH := by
  unfold quadH
  fun_prop

/-- Convexity of `p ↦ p (p - 2 c)` for every `c`, checked from the definition. -/
private theorem convexOn_shifted (c : ℝ) : ConvexOn ℝ univ fun p : ℝ => p * (p - 2 * c) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg ha hb, sq_nonneg (u - v)]

private theorem convexOn_quadH : ConvexOn ℝ univ quadH := by
  have := convexOn_shifted 1
  refine this.congr fun p _ => ?_
  simp only [quadH]
  ring

-- The conservative part, computed from its definition: `∫₀¹ (4 θ - 2) dθ = 0`.
example : conservativePart quadH 2 = 0 := by
  unfold conservativePart
  simp only [gradient_quadH, smul_eq_mul]
  have hi : IntervalIntegrable (fun θ : ℝ => 2 * (θ * 2)) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  rw [show (fun θ : ℝ => 2 * (θ * 2)) = fun θ => 4 * θ by funext θ; ring,
    intervalIntegral.integral_const_mul, integral_id]
  norm_num

-- The same value from the pairing identity `⟪W, q⟫ = h q - h 0`.
example : ⟪conservativePart quadH 2, 2⟫ = 0 := by
  rw [inner_conservativePart (contDiff_quadH.of_le (by norm_num)) 2]
  norm_num [quadH]

-- The decomposition `∇h(0) = W - K q` with `W = 0` gives `K q = q`.
example : dissipationOperator quadH 2 2 = 2 := by
  obtain ⟨hdec, horth, -, -, -⟩ := conservative_dissipative_decomposition
    (fun p (_ : Unit) => quadH p) () 2 contDiff_quadH convexOn_quadH (by norm_num [quadH])
    (by norm_num [quadH])
  have hW : conservativePart quadH 2 = 0 := by
    simpa [real_inner_comm] using horth
  rw [gradient_quadH, hW] at hdec
  linarith

-- `K` is positive for the convex `h`.
example : (dissipationOperator quadH 2).IsPositive :=
  isPositive_dissipationOperator contDiff_quadH convexOn_quadH 2

-- `h p = h (2 - p)`: the symmetric case gives `W = 0` again.
example : conservativePart quadH 2 = 0 :=
  (conservativePart_eq_zero_of_symmetric (fun p (_ : Unit) => quadH p) () 2 contDiff_quadH
    fun p => by simp only [quadH]; ring).1

-- The Lyapunov property along `ẋ = ∇ₚ H(0, x) = -2 x` for `H p x = p (p - 2 x)` and the steady
-- solution `ψ y = y ^ 2`: `t ↦ (e^{-2t})²` is nonincreasing.
example : AntitoneOn (fun t : ℝ => Real.exp (-2 * t) ^ 2) univ := by
  have hgradH : ∀ c : ℝ, gradient (fun p : ℝ => p * (p - 2 * c)) 0 = -2 * c := by
    intro c
    have h : HasDerivAt (fun p : ℝ => p * (p - 2 * c)) (1 * (0 - 2 * c) + 0 * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul ((hasDerivAt_id (0 : ℝ)).sub_const (2 * c))
    rw [h.hasGradientAt'.gradient]
    ring
  have hgradψ : ∀ y : ℝ, gradient (fun y : ℝ => y ^ 2) y = 2 * y := by
    intro y
    have h : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    exact h.hasGradientAt'.gradient
  have hlyap := lyapunov_of_steadySolution (fun p y : ℝ => p * (p - 2 * y)) (fun y => y ^ 2) id
    (fun t => Real.exp (-2 * t)) convex_univ (fun t _ => by fun_prop)
    (fun t _ => convexOn_shifted _) (fun t _ => by simp) (fun t _ => by fun_prop)
    (fun t _ => by simp only [hgradψ]; ring)
    (fun t _ => by
      rw [hgradH]
      have h := ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
      simpa [mul_comm] using h)
    (fun t _ => differentiableAt_id) monotone_id
  exact hlyap.2

end MathlibExtTest.Dynamics.ConservativeDissipativeDecomposition
