/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.ExpectationBind

/-!
# Tests for the expectation under a bind of probability mass functions

* Draw `i` uniformly from `Fin 2`, then `0` when `i = 0` and a uniform point of `Fin 2` otherwise:
  the indicator of `1` has expectation `1 / 2 * 0 + 1 / 2 * 1 / 2 = 1 / 4`.
* Under the uniform distribution on `Fin 4`, `a ↦ 1 + a` has expectation `1 + 3 / 2`.
* Extended expectations: the identity of `ℕ` has expectation `3` under the point mass at `3`; the
  same two-stage experiment as above gives the indicator of `1` the extended expectation `4⁻¹`;
  on `ℕ`, under any law, the expectation of `n` is at most that of `n + 1`, and the expectation of
  an indicator is at most `1`; under the point mass at `0`, the expectation of `n` is at most
  that of the zero function, which is below `n` everywhere except on the support.
-/

@[expose] public section

open scoped ENNReal

/-- A two-stage experiment on `Fin 2`. -/
example : ((PMF.uniformFintype (Fin 2)).bind fun i =>
    if i = 0 then PMF.pure 0 else PMF.uniformFintype (Fin 2)).expect
      (fun j => if j = 1 then (1 : ℝ) else 0) = 1 / 4 := by
  rw [PMF.expect_bind, PMF.expect_uniformOfFintype]
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, PMF.expect_eq_sum,
    PMF.pure_apply, PMF.uniformFintype_apply, Fintype.card_fin]
  norm_num

/-- A constant shift of the identity on `Fin 4` under the uniform distribution. -/
example : (PMF.uniformFintype (Fin 4)).expect (fun i => 1 + (i.val : ℝ)) = 1 + 3 / 2 := by
  rw [PMF.expect_const_add, PMF.expect_uniformOfFintype]
  norm_num [Fin.sum_univ_four]

/-- The identity of `ℕ` under the point mass at `3`. -/
example : (PMF.pure (3 : ℕ)).expectENN (fun n => (n : ℝ≥0∞)) = 3 := by
  rw [PMF.expectENN_pure]
  norm_num

/-- The two-stage experiment above, with the extended expectation. -/
example : ((PMF.uniformFintype (Fin 2)).bind fun i =>
    if i = 0 then PMF.pure 0 else PMF.uniformFintype (Fin 2)).expectENN
      (fun j => if j = 1 then (1 : ℝ≥0∞) else 0) = 4⁻¹ := by
  rw [PMF.expectENN_bind, PMF.expectENN_uniformOfFintype]
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, PMF.expectENN_pure,
    PMF.expectENN_uniformOfFintype, Fintype.card_fin]
  norm_num
  rw [← ENNReal.mul_inv (by norm_num) (by norm_num)]
  norm_num

/-- Monotonicity on `ℕ`, where both expectations may be infinite. -/
example (p : PMF ℕ) : p.expectENN (fun n => (n : ℝ≥0∞)) ≤ p.expectENN (fun n => (n + 1 : ℝ≥0∞)) :=
  PMF.expectENN_mono fun _ _ => le_self_add

/-- With the expectation of a constant, a pointwise bound by `1` bounds the expectation. -/
example (p : PMF ℕ) : p.expectENN (fun n => if Even n then (1 : ℝ≥0∞) else 0) ≤ 1 :=
  (PMF.expectENN_mono fun _ _ => by split_ifs <;> simp).trans_eq (PMF.expectENN_const p 1)

/-- Monotonicity compares the functions on the support only. -/
example : (PMF.pure (0 : ℕ)).expectENN (fun n => (n : ℝ≥0∞)) ≤
    (PMF.pure (0 : ℕ)).expectENN (fun _ => 0) :=
  PMF.expectENN_mono fun n hn => by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hn
    simp [hn]
