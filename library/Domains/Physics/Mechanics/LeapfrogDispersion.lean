/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import MathlibExt.Analysis.Numerical.StormerVerlet

/-! # Numerical dispersion of the leapfrog oscillator

`WantedExt.Physics.leapfrog_dispersion` proves that the half-step (leapfrog) scheme for
`x'' = -ω² x` with `ω > 0`, step `h > 0` and `ω h < 2` has positions `A cos (n θ + φ)` with
`θ = 2 arcsin (ω h / 2)`, that `θ / h > ω`, and the expansion of `2 arcsin (u / 2) / u` to order
`u ^ 4` with remainder `O (u ^ 6)`, together with a uniform bound on the accumulated phase error.

The positions satisfy the Störmer recurrence `x (n + 2) - 2 x (n + 1) + x n = -h² ω² x (n + 1)`,
taken from `MathlibExt.Analysis.Numerical.stormerVerlet_trajectory_position_recurrence` for the
Verlet trajectory with integer-step velocities `v n + (h / 2) ω² x n`. The bounds on `arcsin`
compare derivatives: `1 / √(1 - s)` lies between `1 + s / 2 + 3 s² / 8` and that polynomial plus
`s³` for `0 ≤ s ≤ 1 / 4`, by squaring.
-/

public section

open Asymptotics Filter Topology Set

namespace WantedExt.Physics

open Real

-- `1 + s / 2 + 3 s² / 8 ≤ 1 / √(1 - s)` for `0 ≤ s < 1`.
private theorem le_inv_sqrt_one_sub {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    1 + s / 2 + 3 * s ^ 2 / 8 ≤ 1 / √(1 - s) := by
  have hr : 0 < √(1 - s) := Real.sqrt_pos.2 (by linarith)
  have hr2 : √(1 - s) ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  rw [le_div_iff₀ hr]
  have hP : 0 ≤ (1 + s / 2 + 3 * s ^ 2 / 8) * √(1 - s) := by positivity
  refine (pow_le_one_iff_of_nonneg hP two_ne_zero).1 ?_
  rw [mul_pow, hr2]
  nlinarith [pow_nonneg hs0 3, pow_nonneg hs0 4, pow_nonneg hs0 5]

-- `1 / √(1 - s) ≤ 1 + s / 2 + 3 s² / 8 + s³` for `0 ≤ s ≤ 1 / 4`.
private theorem inv_sqrt_one_sub_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 4) :
    1 / √(1 - s) ≤ 1 + s / 2 + 3 * s ^ 2 / 8 + s ^ 3 := by
  have hr : 0 < √(1 - s) := Real.sqrt_pos.2 (by linarith)
  have hr2 : √(1 - s) ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  rw [div_le_iff₀ hr]
  have hQ : 0 ≤ (1 + s / 2 + 3 * s ^ 2 / 8 + s ^ 3) * √(1 - s) := by positivity
  refine (one_le_pow_iff_of_nonneg hQ two_ne_zero).1 ?_
  rw [mul_pow, hr2]
  have hR : 0 ≤ 11 / 8 - 79 / 64 * s - 25 / 64 * s ^ 2 + 1 / 4 * s ^ 3 - s ^ 4 := by
    nlinarith [mul_nonneg hs0 (sub_nonneg.2 hs1), pow_nonneg hs0 2, pow_nonneg hs0 3,
      mul_nonneg (pow_nonneg hs0 2) (sub_nonneg.2 hs1),
      mul_nonneg (pow_nonneg hs0 3) (sub_nonneg.2 hs1)]
  have hid : (1 + s / 2 + 3 * s ^ 2 / 8 + s ^ 3) ^ 2 * (1 - s) - 1 =
      s ^ 3 * (11 / 8 - 79 / 64 * s - 25 / 64 * s ^ 2 + 1 / 4 * s ^ 3 - s ^ 4) := by
    ring
  nlinarith [mul_nonneg (pow_nonneg hs0 3) hR]

-- The derivative of `u ↦ 2 arcsin (u / 2)` on `(-2, 2)`.
private theorem hasDerivAt_two_mul_arcsin_half {u : ℝ} (hu1 : -2 < u) (hu2 : u < 2) :
    HasDerivAt (fun u : ℝ => 2 * arcsin (u / 2)) (1 / √(1 - (u / 2) ^ 2)) u := by
  have h1 : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) u := (hasDerivAt_id u).div_const 2
  have h2 := (Real.hasDerivAt_arcsin (x := u / 2) (by intro h; linarith)
    (by intro h; linarith)).comp u h1
  exact (h2.const_mul 2).congr_deriv (by ring)

-- The derivative of `u ↦ u + u³ / 24 + 3 u⁵ / 640` is `1 + s / 2 + 3 s² / 8` at `s = (u / 2)²`.
private theorem hasDerivAt_arcsin_quintic (u : ℝ) :
    HasDerivAt (fun u : ℝ => u + u ^ 3 / 24 + 3 * u ^ 5 / 640)
      (1 + (u / 2) ^ 2 / 2 + 3 * ((u / 2) ^ 2) ^ 2 / 8) u :=
  (((hasDerivAt_id u).add ((hasDerivAt_pow 3 u).div_const 24)).add
    (((hasDerivAt_pow 5 u).const_mul 3).div_const 640)).congr_deriv (by norm_num; ring)

-- `u + u³ / 24 + 3 u⁵ / 640 ≤ 2 arcsin (u / 2)` for `0 ≤ u < 2`.
private theorem le_two_mul_arcsin_half {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u < 2) :
    u + u ^ 3 / 24 + 3 * u ^ 5 / 640 ≤ 2 * arcsin (u / 2) :=
  image_le_of_deriv_right_le_deriv_boundary (a := 0) (by fun_prop)
    (fun y _ => (hasDerivAt_arcsin_quintic y).hasDerivWithinAt) (by simp) (by fun_prop)
    (fun y hy => (hasDerivAt_two_mul_arcsin_half (by linarith [hy.1])
      (hy.2.trans hu2)).hasDerivWithinAt)
    (fun y hy => le_inv_sqrt_one_sub (by positivity) (by nlinarith [hy.1, hy.2]))
    ⟨hu0, le_rfl⟩

-- `2 arcsin (u / 2) ≤ u + u³ / 24 + 3 u⁵ / 640 + u⁷ / 448` for `0 ≤ u ≤ 1`.
private theorem two_mul_arcsin_half_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    2 * arcsin (u / 2) ≤ u + u ^ 3 / 24 + 3 * u ^ 5 / 640 + u ^ 7 / 448 :=
  image_le_of_deriv_right_le_deriv_boundary (a := 0) (by fun_prop)
    (fun y hy => (hasDerivAt_two_mul_arcsin_half (by linarith [hy.1])
      (by linarith [hy.2])).hasDerivWithinAt) (by simp) (by fun_prop)
    (fun y _ => (((hasDerivAt_arcsin_quintic y).add
      ((hasDerivAt_pow 7 y).div_const 448)).congr_deriv (by norm_num; ring)).hasDerivWithinAt)
    (fun y hy => inv_sqrt_one_sub_le (by positivity) (by nlinarith [hy.1, hy.2]))
    ⟨hu0, le_rfl⟩

/-- Let `ω > 0` and `h > 0` with `ω * h < 2`. The half-step (leapfrog) scheme for `x'' = -ω² x` is
`x (n + 1) = x n + h * v n` and `v (n + 1) = v n - h * ω ^ 2 * x (n + 1)` for `n ≥ 0`, where `v n`
is the velocity `v_{n + 1/2}`; the initial data `x 0` and `v 0 = v_{1/2}` are arbitrary reals. Put
`θ = 2 * arcsin (ω * h / 2)` and `ωₕ = θ / h`. Then:

* `θ ∈ (0, π)` and `cos θ = 1 - ω ^ 2 * h ^ 2 / 2`, and there are real `A` and `φ` with
  `x n = A * cos (n * θ + φ)` for all `n ≥ 0`;
* `ωₕ > ω`: the numerical solution runs ahead in phase;
* `2 * arcsin (u / 2) / u = 1 + u ^ 2 / 24 + 3 * u ^ 4 / 640 + O (u ^ 6)` as `u → 0⁺`, which is
  `ωₕ = ω * (1 + (ω h) ^ 2 / 24 + 3 * (ω h) ^ 4 / 640 + O ((ω h) ^ 6))` for `u = ω * h`;
* after `N` steps, `T = N * h`, the accumulated phase advance `N * θ` exceeds the exact one
  `ω * T` by `(ωₕ - ω) * T = ω ^ 3 * h ^ 2 * T / 24 + O (ω ^ 5 * h ^ 4 * T)`, which is strictly
  positive for `N > 0` and zero for `N = 0`; this excess is not the absolute phase of the
  trajectory, which includes the initial phase `φ`. There is an absolute constant `C`
  in `|(ωₕ - ω) * T - ω ^ 3 * h ^ 2 * T / 24| ≤ C * ω ^ 5 * h ^ 4 * T`, valid for all `ω, h, N`
  with `0 < ω`, `0 < h`, `ω * h < 2`.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume I,
New Millennium Edition, Sections 9-6 and 9-7; L. Verlet, *Computer "Experiments" on Classical
Fluids. I.*, Physical Review 159 (1967), 98–103; E. Hairer, C. Lubich and G. Wanner, *Geometric
numerical integration illustrated by the Störmer–Verlet method*, Acta Numerica 12 (2003),
399–450. -/
theorem leapfrog_dispersion {ω h : ℝ} (hω : 0 < ω) (hh : 0 < h)
    (hωh : ω * h < 2) (x v : ℕ → ℝ)
    (hx : ∀ n, x (n + 1) = x n + h * v n)
    (hv : ∀ n, v (n + 1) = v n - h * ω ^ 2 * x (n + 1)) :
    let θ : ℝ := 2 * arcsin (ω * h / 2)
    (θ ∈ Ioo 0 π ∧ cos θ = 1 - ω ^ 2 * h ^ 2 / 2 ∧
      ∃ A φ : ℝ, ∀ n : ℕ, x n = A * cos (n * θ + φ)) ∧
    ω < θ / h ∧
    ((fun u : ℝ => 2 * arcsin (u / 2) / u - (1 + u ^ 2 / 24 + 3 * u ^ 4 / 640)) =O[𝓝[>] 0]
      fun u : ℝ => u ^ 6) ∧
    ∃ C : ℝ, ∀ (ω' h' : ℝ) (N : ℕ), 0 < ω' → 0 < h' → ω' * h' < 2 →
      |(2 * arcsin (ω' * h' / 2) / h' - ω') * (N * h') - ω' ^ 3 * h' ^ 2 * (N * h') / 24| ≤
        C * ω' ^ 5 * h' ^ 4 * (N * h') := by
  intro θ
  set u := ω * h
  have hu0 : 0 < u := mul_pos hω hh
  have hy0 : 0 < u / 2 := by positivity
  have hy1 : u / 2 < 1 := by linarith
  have hθ0 : 0 < θ := by
    have := Real.arcsin_pos.2 hy0
    simp only [θ]
    linarith
  have hθπ : θ < π := by
    have := Real.arcsin_lt_pi_div_two.2 hy1
    simp only [θ]
    linarith
  have hcos : cos θ = 1 - ω ^ 2 * h ^ 2 / 2 := by
    simp only [θ]
    rw [cos_two_mul, cos_sq', sin_arcsin (by linarith) hy1.le]
    ring
  -- The Störmer recurrence of the positions.
  have hrec : ∀ n, x (n + 2) = 2 * cos θ * x (n + 1) - x n := by
    intro n
    let f : ℝ → ℝ := fun q => -(ω ^ 2 * q)
    let z : ℕ → ℝ × ℝ := fun n => (x n, v n + h / 2 * ω ^ 2 * x n)
    have hz : ∀ n, z (n + 1) = MathlibExt.Analysis.Numerical.stormerVerlet f h (z n) := by
      intro n
      simp only [z, f, MathlibExt.Analysis.Numerical.stormerVerlet,
        MathlibExt.Analysis.Numerical.verletHalfVelocity, smul_eq_mul, Prod.mk.injEq]
      constructor
      · linear_combination hx n
      · linear_combination hv n - h / 2 * ω ^ 2 * hx n
    have h2 := MathlibExt.Analysis.Numerical.stormerVerlet_trajectory_position_recurrence
      f h z hz n
    simp only [z, f, smul_eq_mul] at h2
    rw [hcos]
    linear_combination h2
  have hsin : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
  -- The polar form of `(x 0, (x 0 cos θ - x 1) / sin θ)`, which fits `x 0` and `x 1`.
  obtain ⟨A, φ, hA, hφ⟩ : ∃ A φ : ℝ, A * cos φ = x 0 ∧ A * sin φ = (x 0 * cos θ - x 1) / sin θ :=
    ⟨_, _, Complex.norm_mul_cos_arg ⟨_, _⟩, Complex.norm_mul_sin_arg _⟩
  refine ⟨⟨⟨hθ0, hθπ⟩, hcos, A, φ, fun n => ?_⟩, ?_, ?_, ?_⟩
  · induction n using Nat.twoStepInduction with
    | zero => simp [hA]
    | one =>
      rw [eq_div_iff hsin] at hφ
      rw [Nat.cast_one, one_mul, cos_add]
      linear_combination hφ - cos θ * hA
    | more k h0 h1 =>
      rw [hrec, h0, h1]
      push_cast
      rw [show ((k : ℝ) + 2) * θ + φ = (k + 1) * θ + φ + θ by ring,
        show (k : ℝ) * θ + φ = (k + 1) * θ + φ - θ by ring, cos_add _ θ, cos_sub]
      ring
  · -- `ω < θ / h`, from `sin y < y` at `y = arcsin (u / 2)`.
    rw [lt_div_iff₀ hh]
    have h1 := Real.sin_lt (Real.arcsin_pos.2 hy0)
    rw [sin_arcsin (by linarith) hy1.le] at h1
    simp only [θ]
    linarith
  · -- The expansion of `2 arcsin (u / 2) / u` with remainder `O (u ^ 6)`.
    refine IsBigO.of_bound (1 / 448) ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have hlow := le_two_mul_arcsin_half ht.1.le (by linarith [ht.2])
    have hup := two_mul_arcsin_half_le ht.1.le ht.2.le
    have ht0 : 0 < t := ht.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos ht0 6), abs_le]
    have hdiv : 2 * arcsin (t / 2) / t - (1 + t ^ 2 / 24 + 3 * t ^ 4 / 640) =
        (2 * arcsin (t / 2) - (t + t ^ 3 / 24 + 3 * t ^ 5 / 640)) / t := by
      field_simp
    rw [hdiv]
    constructor
    · rw [le_div_iff₀ ht0]
      nlinarith [pow_pos ht0 7]
    · rw [div_le_iff₀ ht0]
      nlinarith [pow_pos ht0 7]
  · -- The accumulated phase error, with the constant `4`.
    refine ⟨4, fun ω' h' N hω' hh' hωh' => ?_⟩
    set u' := ω' * h' with hu'
    have hu'0 : 0 < u' := mul_pos hω' hh'
    have hlow := le_two_mul_arcsin_half hu'0.le hωh'
    have hbound : |2 * arcsin (u' / 2) - u' - u' ^ 3 / 24| ≤ 4 * u' ^ 5 := by
      rw [abs_le]
      constructor
      · nlinarith [pow_pos hu'0 5]
      · rcases le_total u' 1 with h1 | h1
        · have hup := two_mul_arcsin_half_le hu'0.le h1
          have h75 : u' ^ 7 ≤ u' ^ 5 := pow_le_pow_of_le_one hu'0.le h1 (by norm_num)
          nlinarith [pow_pos hu'0 5]
        · have hpi := Real.arcsin_le_pi_div_two (u' / 2)
          have h5 : 1 ≤ u' ^ 5 := one_le_pow₀ h1
          nlinarith [Real.pi_le_four, pow_pos hu'0 3]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hexpr : (2 * arcsin (u' / 2) / h' - ω') * (N * h') - ω' ^ 3 * h' ^ 2 * (N * h') / 24 =
        N * (2 * arcsin (u' / 2) - u' - u' ^ 3 / 24) := by
      rw [hu']
      field_simp
    have hrhs : 4 * ω' ^ 5 * h' ^ 4 * (N * h') = N * (4 * u' ^ 5) := by
      rw [hu']
      ring
    rw [hexpr, hrhs, abs_mul, abs_of_nonneg hN]
    exact mul_le_mul_of_nonneg_left hbound hN

end WantedExt.Physics
