/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith

/-!
# Best planar approximation by complex multiplication and conjugate multiplication

The two summands of a real-linear map can be aligned at a unit vector. Turning that vector
through a right angle makes the summands point in opposite directions instead.
-/

public section

open Complex Set
open scoped ComplexConjugate

namespace MathlibExt.PlanarApproximation

private lemma align (a b : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧
    ‖a * z + b * conj z‖ = ‖a‖ + ‖b‖ ∧ ‖a * z - b * conj z‖ = |‖a‖ - ‖b‖| := by
  let u (t : ℝ) := Complex.exp ((t : ℂ) * I)
  have hu (t : ℝ) : ‖u t‖ = 1 := norm_exp_ofReal_mul_I _
  have hadd (s t : ℝ) : u s * u t = u (s + t) := by
    dsimp [u]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hconj (t : ℝ) : conj (u t) = u (-t) := by
    dsimp [u]; rw [← Complex.exp_conj]; simp
  let θ := (b.arg - a.arg) / 2
  let φ := (a.arg + b.arg) / 2
  have e₁ : a * u θ = (‖a‖ : ℂ) * u φ := by
    calc
      _ = ((‖a‖ : ℂ) * u a.arg) * u θ := by rw [show (‖a‖ : ℂ) * u a.arg = a from
          norm_mul_exp_arg_mul_I a]
      _ = _ := by rw [mul_assoc, hadd, show a.arg + θ = φ by dsimp [θ, φ]; ring]
  have e₂ : b * conj (u θ) = (‖b‖ : ℂ) * u φ := by
    rw [hconj]
    calc
      _ = ((‖b‖ : ℂ) * u b.arg) * u (-θ) := by rw [show (‖b‖ : ℂ) * u b.arg = b from
          norm_mul_exp_arg_mul_I b]
      _ = _ := by rw [mul_assoc, hadd, show b.arg + -θ = φ by dsimp [θ, φ]; ring]
  refine ⟨u θ, hu θ, ?_, ?_⟩
  · rw [e₁, e₂, ← add_mul, ← ofReal_add, norm_mul, hu, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  · rw [e₁, e₂, ← sub_mul, ← ofReal_sub, norm_mul, hu, mul_one, norm_real, Real.norm_eq_abs]

/-- **The largest and smallest stretches of a planar real-linear map are both attained.**
For complex $a,b$, the values of $|az+b\bar z|$ on the unit circle have maximum $|a|+|b|$
and minimum $\bigl||a|-|b|\bigr|$.

Source: proved here. -/
theorem extreme_stretches (a b : ℂ) :
    let S := (fun z : ℂ ↦ ‖a * z + b * conj z‖) '' {z | ‖z‖ = 1}
    IsGreatest S (‖a‖ + ‖b‖) ∧ IsLeast S |‖a‖ - ‖b‖| := by
  obtain ⟨z, hz, hplus, hminus⟩ := align a b
  constructor
  · refine ⟨⟨z, hz, hplus⟩, ?_⟩; rintro _ ⟨w, hw, rfl⟩
    simpa only [norm_mul, norm_conj, show ‖w‖ = 1 from hw, mul_one] using
      norm_add_le (a*w) (b*conj w)
  · constructor
    · refine ⟨I*z, by simpa using hz, ?_⟩
      change ‖a * (I*z) + b * conj (I*z)‖ = _
      rw [map_mul, conj_I, show a*(I*z) + b*(-I*conj z) = I*(a*z - b*conj z) by ring,
        norm_mul, norm_I, one_mul, hminus]
    · rintro _ ⟨w, hw, rfl⟩
      have h := abs_norm_sub_norm_le (a*w) (-(b*conj w))
      simpa only [norm_neg, norm_mul, norm_conj, show ‖w‖ = 1 from hw, mul_one, sub_neg_eq_add]
        using h

private lemma norm_of_split (L : ℂ →L[ℝ] ℂ) (a b : ℂ)
    (h : ∀ z, L z = a * z + b * conj z) : ‖L‖ = ‖a‖ + ‖b‖ := by
  apply le_antisymm
  · apply L.opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _)); intro z
    rw [h, add_mul]
    simpa only [norm_mul, norm_conj] using norm_add_le (a*z) (b*conj z)
  · obtain ⟨z, hz, hp, _⟩ := align a b
    simpa only [h, hp, hz, mul_one] using L.le_opNorm z

private lemma split_on_plane (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    L z = ((L 1 - I * L I) / 2) * z + ((L 1 + I * L I) / 2) * conj z := by
  have basis : z.re • (1 : ℂ) + z.im • I = z := by simp [Complex.real_smul]
  have coord := congrArg L basis
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul] at coord
  calc
    L z = _ := coord.symm
    _ = (L 1 / 2) * (z + conj z) - (I * L I / 2) * (z - conj z) := by
      rw [add_conj, sub_conj]; push_cast
      linear_combination (z.im * L I / 2 * 2) * Complex.I_sq
    _ = _ := by ring

/-- **The operator norm distance of two real-linear plane maps is an exact coefficient sum.**
For a continuous real-linear $L:\mathbb C\to\mathbb C$, put $a=(L(1)-iL(i))/2$ and
$b=(L(1)+iL(i))/2$. For any $c,d\in\mathbb C$, the real operator norm of the difference
between $L$ and $z\mapsto cz+d\bar z$ equals $|a-c|+|b-d|$.

Source: proved here. -/
theorem distance_to_split (L : ℂ →L[ℝ] ℂ) (c d : ℂ) :
    ‖L - (c • ContinuousLinearMap.id ℝ ℂ + d • (conjCLE : ℂ →L[ℝ] ℂ))‖ =
      ‖(L 1 - I * L I) / 2 - c‖ + ‖(L 1 + I * L I) / 2 - d‖ := by
  apply norm_of_split; intro z
  change L z - (c*z + d*conj z) = _
  rw [split_on_plane L z]
  ring

/-- **The nearest complex-linear and conjugate-linear multipliers are unique.**
Let $L:\mathbb C\to\mathbb C$ be continuous and real-linear, with
$a=(L(1)-iL(i))/2$ and $b=(L(1)+iL(i))/2$. The operator norm error of $z\mapsto cz$ is at
most $|b|$ exactly when $c=a$. The error of $z\mapsto c\bar z$ is at most $|a|$ exactly
when $c=b$.

Source: proved here. -/
theorem optimal_multipliers (L : ℂ →L[ℝ] ℂ) (c : ℂ) :
    (‖L - c • ContinuousLinearMap.id ℝ ℂ‖ ≤ ‖(L 1 + I * L I) / 2‖ ↔ c = (L 1 - I * L I) / 2) ∧
    (‖L - c • (conjCLE : ℂ →L[ℝ] ℂ)‖ ≤ ‖(L 1 - I * L I) / 2‖ ↔ c = (L 1 + I * L I) / 2) := by
  have h₁ := distance_to_split L c 0
  have h₂ := distance_to_split L 0 c
  have zeroMap (T : ℂ →L[ℝ] ℂ) : (0 : ℂ) • T = 0 := by ext z; simp
  simp only [zeroMap, add_zero, zero_add, sub_zero] at h₁ h₂
  rw [h₁, h₂]; simp only [add_le_iff_nonpos_left, add_le_iff_nonpos_right, norm_le_zero_iff,
    sub_eq_zero]; exact ⟨eq_comm, eq_comm⟩

end MathlibExt.PlanarApproximation
