/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.PartialSeries
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Finite Dirichlet sums of a convolution

The power weight distributes over Dirichlet convolution. This gives both a
finite hyperbola identity and a product bound for sums of absolute values.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.BoundedTernary

open Finset Real ArithmeticFunction

variable (f g : ArithmeticFunction ℝ) (s : ℝ) (X : ℕ)

private noncomputable def weighted : ArithmeticFunction ℝ :=
  ⟨fun d => f d * (d : ℝ) ^ (-s), by simp⟩

private lemma weighted_mul : weighted (f * g) s = weighted f s * weighted g s := by
  ext m
  simp only [weighted, coe_mk, ArithmeticFunction.mul_apply, sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [← (Nat.mem_divisorsAntidiagonal.mp hz).1, Nat.cast_mul,
    mul_rpow (by positivity) (by positivity)]
  exact mul_mul_mul_comm _ _ _ _

/-- By `ArithmeticFunction.sum_Ioc_mul_eq_sum_sum`, the Dirichlet sum of a convolution
through `X` equals an outer sum with inner cutoff `⌊X/d⌋`, for any real exponent. -/
theorem series_mul :
    series (f * g : ArithmeticFunction ℝ) s X =
      ∑ d ∈ Icc 1 X, f d * (d : ℝ) ^ (-s) * series g s (X / d) := by
  have h := sum_Ioc_mul_eq_sum_sum (weighted f s) (weighted g s) X
  have he (m : ℕ) : Ioc 0 m = Icc 1 m := (Icc_succ_left_eq_Ioc 0 m).symm
  simp_rw [he, ← weighted_mul] at h
  exact h

/-- The Dirichlet sum of the pointwise absolute values through `X`. -/
noncomputable def mass : ℝ := series (fun d => |f d|) s X

/-- Sums of weighted absolute values are nonnegative. -/
theorem mass_nonneg : 0 ≤ mass f s X := by
  unfold mass series
  exact sum_nonneg fun d _ => mul_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _)

/-- The absolute value of a finite Dirichlet sum is at most the corresponding mass. -/
theorem abs_series_le_mass : |series f s X| ≤ mass f s X := by
  unfold series mass
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) ^ (-s))]

/-- The mass is increasing in the cutoff. -/
theorem mass_mono {X Y : ℕ} (h : X ≤ Y) : mass f s X ≤ mass f s Y :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h) fun _ _ _ =>
    mul_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _)

/-- The mass of a convolution is at most the product of the two masses at the
same cutoff and exponent. -/
theorem mass_mul : mass (f * g) s X ≤ mass f s X * mass g s X := by
  let F : ArithmeticFunction ℝ := ⟨fun d => |f d|, by simp⟩
  let G : ArithmeticFunction ℝ := ⟨fun d => |g d|, by simp⟩
  have he (m) : |(f * g) m| ≤ (F * G) m := by
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    simpa [F, G, abs_mul] using abs_sum_le_sum_abs
      (fun z : ℕ × ℕ => f z.1 * g z.2) m.divisorsAntidiagonal
  calc
    _ ≤ series (F * G : ArithmeticFunction ℝ) s X :=
      sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (he d) (by positivity)
    _ ≤ _ := by
      rw [series_mul, mass, series, sum_mul]
      refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
        (mass_mono g s (Nat.div_le_self X d)) ?_
      change 0 ≤ |f d| * (d : ℝ) ^ (-s)
      positivity

/-- A uniform bound for the inner Dirichlet sums, multiplied by the outer mass,
bounds the absolute value of the sum of a convolution. -/
theorem series_mul_bound {B : ℝ} (h : ∀ d ∈ Icc 1 X, |series g s (X / d)| ≤ B) :
    |series (f * g : ArithmeticFunction ℝ) s X| ≤ mass f s X * B := by
  rw [series_mul, mass, series, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) ^ (-s))]
  exact mul_le_mul_of_nonneg_left (h d hd) (by positivity)

/-- The Dirichlet sum of the difference is the difference of the two sums. -/
theorem series_sub :
    series (f - g : ArithmeticFunction ℝ) s X = series f s X - series g s X := by
  simp [series, sub_mul, sum_sub_distrib]

end MathlibExt.NumberTheory.BoundedTernary
