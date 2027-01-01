/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The real tent map

The two affine branches define a map on all of `ℝ`. For slope greater than two,
starting outside the closed unit interval gives an orbit tending to `-∞`.

## References

- [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
  (§11.4, (11.15), p. 298)][teschlODEpreliminary].
-/

@[expose] public section

open Filter Function

namespace OneDimensional.RealTentMap

/-- The tent map of slope parameter `a` on the whole real line sends `x` to `a * x` when
`x ≤ 1 / 2` and to `a * (1 - x)` otherwise. The definition allows any real parameter.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§11.4, (11.15), p. 298)][teschlODEpreliminary], where the parameter is greater than two. -/
noncomputable def tent (a x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then a * x else a * (1 - x)

/-- The real tent map is `a / 2` times `1 - |2 * x - 1|`.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§11.4, (11.15), p. 298)][teschlODEpreliminary]; the identity for arbitrary `a` is derived here. -/
theorem tent_eq_abs (a x : ℝ) : tent a x = a / 2 * (1 - |2 * x - 1|) := by
  by_cases hx : x ≤ 1 / 2
  · rw [tent, ite_eq_left hx, abs_of_nonpos (by linarith : 2 * x - 1 ≤ 0)]
    ring
  · rw [tent, ite_eq_right hx, abs_of_nonneg (by linarith [lt_of_not_ge hx] : 0 ≤ 2 * x - 1)]
    ring

/-- For a nonnegative parameter `a`, the real tent map is Lipschitz with constant `a`.

Source: derived here from [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§11.4, (11.15), p. 298)][teschlODEpreliminary]. -/
theorem lipschitzWith_tent (a : ℝ) (ha : 0 ≤ a) : LipschitzWith ⟨a, ha⟩ (tent a) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [Real.dist_eq, tent_eq_abs]
  change |a / 2 * (1 - |2 * x - 1|) - a / 2 * (1 - |2 * y - 1|)| ≤ a * |x - y|
  have hcoef : 0 ≤ a / 2 := div_nonneg ha (by norm_num)
  rw [show a / 2 * (1 - |2 * x - 1|) - a / 2 * (1 - |2 * y - 1|) =
    a / 2 * (|2 * y - 1| - |2 * x - 1|) by ring, abs_mul, abs_of_nonneg hcoef]
  calc
    _ ≤ a / 2 * |(2 * y - 1) - (2 * x - 1)| :=
      mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) hcoef
    _ = a * |x - y| := by
      rw [show 2 * y - 1 - (2 * x - 1) = 2 * (y - x) by ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sub_comm y x]
      ring

/-- The real tent map is continuous for each nonnegative slope parameter.

Source: derived here from [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§11.4, (11.15), p. 298)][teschlODEpreliminary]. -/
theorem continuous_tent (a : ℝ) (ha : 0 ≤ a) : Continuous (tent a) :=
  (lipschitzWith_tent a ha).continuous

/-- For `a ≥ 0` and `x ≤ 0`, the `n`th iterate of the real tent map at `x` is `a ^ n * x`.
The zeroth iterate is the identity.

Source: derived here from [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§11.4, (11.15), p. 298)][teschlODEpreliminary]. -/
theorem iterate_tent_of_nonpos (a x : ℝ) (ha : 0 ≤ a) (hx : x ≤ 0) (n : ℕ) :
    (tent a)^[n] x = a ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hleft : a ^ n * x ≤ (1 : ℝ) / 2 :=
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ha _) hx).trans (by norm_num)
    rw [iterate_succ_apply', ih, tent, ite_eq_left hleft, pow_succ]
    ring

/-- For positive slope, the real tent map sends every point outside `[0, 1]` to a strictly
negative point.

Source: derived here from [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§11.4, (11.15), p. 298)][teschlODEpreliminary]. -/
theorem tent_neg_of_not_mem_Icc {a x : ℝ} (ha : 0 < a) (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    tent a x < 0 := by
  by_cases h : x < 0
  · rw [tent, ite_eq_left (h.le.trans (by norm_num))]
    exact mul_neg_of_pos_of_neg ha h
  · have hx' : 1 < x := lt_of_not_ge fun h₁ => hx ⟨le_of_not_gt h, h₁⟩
    rw [tent, ite_eq_right (not_le.mpr (lt_trans (by norm_num) hx'))]
    exact mul_neg_of_pos_of_neg ha (sub_neg.mpr hx')

/-- For slope greater than two, iterates of every initial point outside the closed unit
interval tend to negative infinity.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§11.4, p. 298, paragraph after (11.15))][teschlODEpreliminary]. -/
theorem tendsto_iterate_tent_atBot_of_not_mem_Icc {a x : ℝ} (ha : 2 < a)
    (hx : x ∉ Set.Icc (0 : ℝ) 1) : Tendsto (fun n : ℕ => (tent a)^[n] x) atTop atBot := by
  have ha₀ : 0 < a := lt_trans (by norm_num) ha
  have ha₁ : 1 < a := lt_trans (by norm_num) ha
  have hneg := tent_neg_of_not_mem_Icc ha₀ hx
  have hp : Tendsto (fun n : ℕ => a ^ n * tent a x) atTop atBot :=
    (tendsto_pow_atTop_atTop_of_one_lt ha₁).atTop_mul_const_of_neg' hneg
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [iterate_succ_apply, iterate_tent_of_nonpos a (tent a x) ha₀.le hneg.le] using hp

end OneDimensional.RealTentMap
