/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.MetricSpace.BoxCoveringNumbers
import Mathlib.Algebra.BigOperators.Fin

open Set Metric BoxCoveringNumbers
open scoped NNReal ENNReal

-- Jiří Lebl, Basic Analysis II, v6.3, §8.2, Exercise 8.2.3(b), p. 31, https://www.jirka.org/ra/.
example (n : ℕ) : ball (0 : Fin n → ℝ) 1 = univ.pi (fun _ => Ioo (-1 : ℝ) 1) := by
  rw [ball_pi _ zero_lt_one]; simp [Real.ball_eq_Ioo]

-- A degenerate third coordinate costs one, not zero; a width of exactly four costs two,
-- not three. No advantage is possible from using centers off the box.
private abbrev sides : Fin 3 → ℝ := ![4, 5, 0]

private theorem sizes : (0 : Fin 3 → ℝ) ≤ sides := by
  intro i; fin_cases i <;> norm_num [sides, Matrix.cons_val_fin_one]

example : coveringNumber 1 (Icc 0 sides) = 6 ∧ externalCoveringNumber 1 (Icc 0 sides) = 6 ∧
    packingNumber 2 (Icc 0 sides) = 6 := by
  have h := box_counts sizes (r := 1) zero_lt_one
  have hc : ⌈(5 / 2 : ℝ)⌉₊ = 3 := (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)
  norm_num [Fin.prod_univ_three, sides, hc] at h ⊢; exact h

-- Shrinking the balls by one tenth changes the optimum from six to nine.
example : externalCoveringNumber (9 / 10) (Icc 0 sides) = 9 := by
  have h := (box_counts sizes (r := 9 / 10) (by norm_num)).2.1
  have hc : ⌈(20 / 9 : ℝ)⌉₊ = 3 := (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)
  have hd : ⌈(25 / 9 : ℝ)⌉₊ = 3 := (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)
  norm_num [Fin.prod_univ_three, sides, hc, hd] at h ⊢; exact h

-- No coordinates: the unique point still requires a single ball, regardless of radius.
example (r : ℝ≥0) : externalCoveringNumber r (Icc (0 : Fin 0 → ℝ) 0) = 1 := by simp

-- A budget can be certified by exhibiting counts rather than evaluating any ceilings.
example {ι : Type*} [Fintype ι] {l u : ι → ℝ} (h : l ≤ u) {r : ℝ≥0} (hr : 0 < r)
    (hw : ∀ i, u i - l i ≤ 4 * (r : ℝ)) :
    externalCoveringNumber r (Icc l u) ≤ (2 ^ Fintype.card ι : ℕ) := by
  apply (budget_iff h hr _).mpr
  refine ⟨fun _ => 2, fun _ => Nat.zero_lt_succ _, by simp, fun i => ?_⟩
  change u i - l i ≤ 2 * (r : ℝ) * (2 : ℝ)
  linarith [hw i]
