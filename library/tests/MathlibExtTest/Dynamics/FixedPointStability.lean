/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.FixedPointStability
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! Tests for the stability notions of a fixed point of a map: halving is locally asymptotically
stable at `0` by the derivative test, doubling is unstable at `0` on `ℝ` but stable relative to
the set `{0}`, a point of `S` that is not fixed is not stable relative to `S`, and the square root
attracts to `1`, not to `0`, relative to `[0, 1]`. -/

open Set Function MathlibExt.Dynamics.FixedPointStability

namespace MathlibExtTest.Dynamics.FixedPointStability

/-- Halving is locally asymptotically stable at `0`, by the derivative test (`|1/2| < 1`). -/
example : IsLocallyAsymptoticallyStableOn (fun x : ℝ => x / 2) univ 0 := by
  refine isLocallyAsymptoticallyStableOn_of_hasDerivAt (g' := 1 / 2) ?_ (by norm_num) ?_
    (mapsTo_univ _ _)
  · simpa using (hasDerivAt_id (0 : ℝ)).div_const 2
  · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num

private theorem iterate_double (n : ℕ) (y : ℝ) : (fun x : ℝ => 2 * x)^[n] y = 2 ^ n * y := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih, pow_succ]; ring

/-- Doubling is unstable at `0`: from `y = δ/2` the orbit `2ⁿ y` leaves the unit ball. -/
example : ¬ IsLyapunovStableOn (fun x : ℝ => 2 * x) univ 0 := by
  refine not_isLyapunovStableOn_of_escape one_pos fun δ hδ => ⟨δ / 2, mem_univ _, ?_, ?_⟩
  · rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 / δ) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    rw [iterate_double, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have : 2 / δ * δ = 2 := by field_simp
    nlinarith

/-- Relative to the set `{0}`, doubling is Lyapunov stable at `0`: only the orbit of `0` counts. -/
example : IsLyapunovStableOn (fun x : ℝ => 2 * x) {0} 0 := by
  intro ε hε
  refine ⟨1, one_pos, fun y hy _ n => ?_⟩
  rw [mem_singleton_iff.1 hy, iterate_double]
  simpa using hε

/-- A point of `S` that is not fixed is not Lyapunov stable relative to `S`: `x ↦ x + 1` moves
`0 ∈ univ`. -/
example : ¬ IsLyapunovStableOn (fun x : ℝ => x + 1) univ 0 := by
  intro h
  have := h.isFixedPt (mem_univ 0)
  simp [IsFixedPt] at this

/-- A local contraction towards `0` that maps `[0, ∞)` into itself: near `0`, `x ↦ x / (2 + x)`
shrinks distances to `0` by the factor `2/3`. -/
example : IsLocallyAsymptoticallyStableOn (fun x : ℝ => x / (2 + x)) (Ici 0) 0 := by
  refine isLocallyAsymptoticallyStableOn_of_dist_le_mul (k := 2 / 3) (η := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) ?_ fun y hy hyd => ?_
  · intro x hx
    have hx0 : (0 : ℝ) ≤ x := hx
    exact mem_Ici.2 (div_nonneg hx0 (by linarith))
  · have hy0 : (0 : ℝ) ≤ y := hy
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hy0] at hyd
    rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg hy0,
      abs_of_nonneg (div_nonneg hy0 (by linarith)), div_le_iff₀ (by linarith)]
    nlinarith

/-- Restricting the initial states keeps stability: doubling is locally asymptotically stable at
`0` relative to `{0}`, a subset of `Icc 0 0`. -/
example : IsLocallyAsymptoticallyStableOn (fun x : ℝ => 2 * x) {0} 0 := by
  have h : IsLocallyAsymptoticallyStableOn (fun x : ℝ => 2 * x) (Icc 0 0) 0 := by
    refine ⟨fun ε hε => ⟨1, one_pos, fun y hy _ n => ?_⟩, ⟨1, one_pos, fun y hy _ => ?_⟩⟩
    · rw [show y = 0 from le_antisymm hy.2 hy.1, iterate_double]; simpa using hε
    · rw [show y = 0 from le_antisymm hy.2 hy.1]
      simp [iterate_double]
  exact h.mono fun y hy => by rw [mem_singleton_iff.1 hy]; exact ⟨le_rfl, le_rfl⟩

/-- The square root raises every point of `(0, 1)`, so relative to `[0, 1]` it attracts to `1`
and not to `0`. -/
example : IsLocallyAttractingOn Real.sqrt (Icc 0 1) 1 ∧
    ¬ IsLocallyAttractingOn Real.sqrt (Icc 0 1) 0 := by
  refine isLocallyAttractingOn_one_and_not_zero_of_lt Real.continuous_sqrt.continuousOn
    Real.sqrt_one (fun φ hφ => ⟨Real.sqrt_pos.2 hφ.1, ?_⟩) fun φ hφ => ?_
  · rw [Real.sqrt_lt' one_pos, one_pow]
    exact hφ.2
  · rw [Real.lt_sqrt hφ.1.le]
    nlinarith [hφ.1, hφ.2]

/-- For `x ↦ 1 - x²`, the orbit of `1` runs through `0` and back. The derivative at `1` is
`-2`, but the derivative of the second iterate there is zero. -/
example : IsAttractingPeriodicPt (fun x : ℝ => 1 - x ^ 2) 1 := by
  let f : ℝ → ℝ := fun x => 1 - x ^ 2
  have hf : Differentiable ℝ f := (differentiable_id.pow 2).const_sub 1
  have hp : IsPeriodicPt f 2 1 := by norm_num [IsPeriodicPt, IsFixedPt, iterate_succ_apply, f]
  have hmin : minimalPeriod f 1 = 2 := minimalPeriod_eq_prime hp (by norm_num [IsFixedPt, f])
  refine ⟨hf, mk_mem_periodicPts (by decide : 0 < 2) hp, ?_⟩
  change |deriv (f^[minimalPeriod f 1]) 1| < 1
  rw [hmin]
  change |deriv (f ∘ f) 1| < 1
  rw [deriv_comp 1 (hf _) (hf _)]
  norm_num [f, deriv_const_sub, deriv_pow_field]

/-- A fixed point with multiplier `-1` is on the excluded boundary. -/
example : ¬ IsAttractingPeriodicPt (fun x : ℝ => -x) 0 := by
  intro h
  have hmin : minimalPeriod (fun x : ℝ => -x) 0 = 1 :=
    minimalPeriod_eq_one_iff_isFixedPt.mpr (neg_zero : -(0 : ℝ) = 0)
  simpa [hmin, deriv_neg''] using h.2.2

/-- The default value of `deriv` at a cusp does not make it attracting. -/
example : ¬ IsAttractingPeriodicPt abs 0 :=
  fun h => not_differentiableAt_abs_zero (h.1 0)

end MathlibExtTest.Dynamics.FixedPointStability
