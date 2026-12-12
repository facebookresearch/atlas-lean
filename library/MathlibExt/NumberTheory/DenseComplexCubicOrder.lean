/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic

namespace MetaMathlibExt
namespace CubicGrid
open Complex
open scoped ComplexConjugate

private def elements (θ : ℂ) := {z : ℂ | ∃ a b c : ℤ, z = a + b * θ + c * θ ^ 2}

private lemma grid_mem {θ : ℂ} (h : θ ^ 3 = 2) (m k : ℤ) (n : ℕ) :
    (1 + θ + θ ^ 2) ^ n * (m + k * θ) ∈ elements θ := by
  induction n with
  | zero => exact ⟨m, k, 0, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, c, eq⟩ := ih
    refine ⟨a + 2 * b + 2 * c, a + b + 2 * c, a + b + c, ?_⟩
    rw [pow_succ', mul_assoc, eq]; push_cast
    linear_combination ((c : ℂ) * θ + b + c) * h

private lemma contract {θ : ℂ} (ht : θ ^ 3 = 2) (hn : θ.im ≠ 0) :
    (θ - 1) * (1 + θ + θ ^ 2) = 1 ∧ ‖1 + θ + θ ^ 2‖ ^ 2 = ‖θ‖ - 1 ∧
      ‖θ‖ ^ 3 = 2 ∧ ‖1 + θ + θ ^ 2‖ < 1 := by
  let r := ‖θ‖
  let u := 1 + θ + θ ^ 2
  have r3 : r ^ 3 = 2 := by simpa [r] using congrArg norm ht
  have r0 : 0 < r := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro e; change 0 = r at e; rw [←e] at r3; norm_num at r3
  have rt : (r : ℂ) ^ 3 = 2 := by exact_mod_cast r3
  have ne : θ ≠ (r : ℂ) := fun eq => hn (by rw [eq]; rfl)
  have quad : θ ^ 2 + r * θ + (r : ℂ) ^ 2 = 0 := by
    apply (mul_left_cancel₀ (sub_ne_zero.mpr ne)); rw [mul_zero]; linear_combination ht - rt
  have im : θ.re * θ.im + θ.im * θ.re + r * θ.im = 0 := by
    simpa [pow_two, Complex.mul_im] using congrArg Complex.im quad
  have re : 2 * θ.re = -r := by apply (mul_right_cancel₀ hn); nlinarith only [im]
  have sq : θ.re ^ 2 + θ.im ^ 2 = r ^ 2 := by
    change _ = ‖θ‖ ^ 2
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have normD : ‖θ - 1‖ ^ 2 = r ^ 2 + r + 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith only [sq, re]
  have unitEq : (θ - 1) * u = 1 := by unfold u; linear_combination ht
  have prod : ‖θ - 1‖ * ‖u‖ = 1 := by simpa using congrArg norm unitEq
  have d : r ^ 2 + r + 1 ≠ 0 := by positivity
  have ee : ‖u‖ ^ 2 = r - 1 := by
    apply mul_left_cancel₀ d; rw [← normD, ← mul_pow, prod, one_pow, normD]
    nlinarith only [r3]
  have lt : r < 2 := by
    by_contra! h; nlinarith [show r ^ 3 ≥ 2 ^ 3 from pow_le_pow_left₀ (by norm_num) h 3]
  exact ⟨unitEq, ee, r3, by nlinarith [norm_nonneg u, sq_nonneg (‖u‖ - 1)]⟩

private lemma rounded {θ : ℂ} (hn : θ.im ≠ 0) (z : ℂ) :
    ∃ m k : ℤ, ‖z - (m + k * θ)‖ ≤ (1 + ‖θ‖) / 2 := by
  let b := z.im / θ.im
  let a := z.re - b * θ.re
  have rep : z = (a : ℂ) + (b : ℂ) * θ := by
    apply Complex.ext <;> simp [a, b, hn]
  refine ⟨round a, round b, ?_⟩
  have diff : z - (round a + round b * θ : ℂ) = ((a - round a : ℝ) : ℂ) + ((b - round b :
      ℝ) : ℂ) * θ := by
    calc z - _ = ((a : ℂ) + (b : ℂ) * θ) - _ := congrArg (· - _) rep
         _ = _ := by push_cast; ring
  rw [diff]; apply (norm_add_le ..).trans; rw [norm_mul, Complex.norm_real, Complex.norm_real]
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [abs_sub_round a, mul_le_mul_of_nonneg_right (abs_sub_round b) (norm_nonneg θ)]

end CubicGrid
open CubicGrid

/-- **A cubic order dense in the complex plane.**
For either nonreal cube root $\theta$ of two, the numbers $a+b\theta+c\theta^2$ with integer
coefficients are dense in the plane. The unit $u=1+\theta+\theta^2$ satisfies
$(\theta-1)u=1$ and $|u|^2=\sqrt[3]{2}-1$. For every $n\geq0$, the points
$u^n(m+k\theta)$ lie in the order and come within $(1+|\theta|)|u|^n/2$ of every complex number.

Source: the density assertion is posed as an exercise in Paul Garrett, *Number theory exercises
06*, exercise 06.6, p. 1,
<https://www-users.cse.umn.edu/~garrett/m/number_theory/exercises/noth-ex-12-05-2011.pdf#page=1>.
The contracting unit and the covering estimate are derived here. -/
public theorem quantitative_density_of_the_nonreal_cube_root_of_two_order (θ : ℂ)
    (h : θ ^ 3 = 2) (hn : θ.im ≠ 0) :
    let u := 1 + θ + θ ^ 2
    let O := {w : ℂ | ∃ a b c : ℤ, w = a + b * θ + c * θ ^ 2}
    (θ - 1) * u = 1 ∧ ‖u‖ ^ 2 = ‖θ‖ - 1 ∧ ‖θ‖ ^ 3 = 2 ∧ ‖u‖ < 1 ∧
    (∀ (n : ℕ) (m k : ℤ), u ^ n * (m + k * θ) ∈ O) ∧
    (∀ (z : ℂ) (n : ℕ), ∃ m k : ℤ, ‖z - u ^ n * (m + k * θ)‖ ≤ (1 + ‖θ‖) * ‖u‖ ^ n / 2) ∧
    Dense O := by
  intro u O
  obtain ⟨unitEq, ee, r3, hu⟩ := contract h hn
  have nz : u ≠ 0 := by
    intro eq
    change (θ - 1) * u = 1 at unitEq
    rw [eq, mul_zero] at unitEq
    exact zero_ne_one unitEq
  have cover (z : ℂ) (n : ℕ) : ∃ m k : ℤ, ‖z - u ^ n * (m + k * θ)‖ ≤ (1 + ‖θ‖) * ‖u‖ ^ n / 2 := by
    obtain ⟨m, k, e⟩ := rounded hn (z / u ^ n)
    refine ⟨m, k, ?_⟩
    have id : z - u ^ n * (m + k * θ) = u ^ n * (z / u ^ n - (m + k * θ)) := by
      rw [mul_sub]; field_simp [nz]
    rw [id, norm_mul, norm_pow]
    nlinarith [mul_le_mul_of_nonneg_left e (pow_nonneg (norm_nonneg u) n)]
  refine ⟨unitEq, ee, r3, hu, fun n m k => grid_mem h m k n, cover, ?_⟩
  rw [Metric.dense_iff]; intro z ε hε
  have c : 0 < (1 + ‖θ‖) / 2 := by positivity
  obtain ⟨n, lt⟩ := exists_pow_lt_of_lt_one (div_pos hε c) hu
  obtain ⟨m, k, bd⟩ := cover z n
  refine ⟨_, ?_, grid_mem h m k n⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]; apply bd.trans_lt
  have e := (lt_div_iff₀ c).mp lt; linarith
end MetaMathlibExt
