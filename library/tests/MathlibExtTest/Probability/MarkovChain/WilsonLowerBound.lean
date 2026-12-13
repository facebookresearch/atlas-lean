/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.WilsonLowerBound
import Mathlib.Tactic

/-! # Distinguishing statistics and Wilson lower bounds -/

open MathlibExt.Probability.FiniteProbability MathlibExt.Probability.MarkovMixing
open MathlibExt.Probability.WilsonMixing MathlibExt.Probability.HypercubeRefresh
open Matrix Finset
namespace MathlibExtTest.WilsonLowerBound
noncomputable section

-- Both laws share the mass at zero. Their noncommon quarters see opposite values
-- of the statistic. The distinguishing-statistic inequality is an equality here.
example : let p : Fin 3 → ℝ := ![1 / 4, 3 / 4, 0]
    let q : Fin 3 → ℝ := ![0, 3 / 4, 1 / 4]
    let f : Fin 3 → ℝ := ![-1, 0, 1]
    let d := expectation p f - expectation q f
    tvDist p q = 1 / 4 ∧ d ^ 2 = tvDist p q * (d ^ 2 + 2 * variance p f + 2 * variance q f) := by
  norm_num [tvDist, variance, expectation, Fin.sum_univ_succ]

-- The row bound does not require convergence to stationarity: in this chain a
-- deterministic phase cycles through three sites.
private abbrev S := Bool × Fin 3
private def K : Matrix S S ℝ :=
  .of fun x y ↦ if y.2 = x.2 + 1 then if y.1 = x.1 then 7 / 8 else 1 / 8 else 0
private def sign (x : S) := sgn x.1
private lemma action (x : S) (f : S → ℝ) : ∑ y, K x y * f y =
    7 / 8 * f (x.1, x.2 + 1) + 1 / 8 * f (!x.1, x.2 + 1) := by
  rcases x with ⟨b, i⟩; cases b <;> simp [K, Fintype.sum_prod_type, ite_mul]; ring
private lemma stoch : K ∈ rowStochastic ℝ S := by
  apply mem_rowStochastic_iff_sum.mpr; constructor
  · rintro ⟨b, i⟩ ⟨c, j⟩; dsimp [K]; split_ifs <;> norm_num
  · intro x; have h := action x (fun _ ↦ 1); norm_num at h; exact h
private lemma stat : (fun _ : S ↦ (1 / 6 : ℝ)) ᵥ* K = fun _ ↦ 1 / 6 := by
  ext ⟨c, j⟩; fin_cases j <;> cases c <;>
    norm_num [K, vecMul, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ]
private lemma eig : K *ᵥ sign = (3 / 4 : ℝ) • sign := by
  funext x; change (∑ y, K x y * sign y) = _; rw [action]; cases h : x.1 <;> norm_num [sign, sgn, h]
private lemma jumps (x : S) : ∑ y, K x y * (sign y - sign x) ^ 2 ≤ 1 / 2 := by
  rw [action]; cases h : x.1 <;> norm_num [sign, sgn, h]

example : (K (true, 0) (true, 1) = 7 / 8 ∧ K (true, 1) (true, 0) = 0) ∧
    9 / 73 ≤ tvRow (K ^ 1) (fun _ ↦ 1 / 6) (true, 0) ∧
    tvRow (K ^ 1) (fun _ ↦ 1 / 6) (true, 0) = 17 / 24 := by
  have h := tv_lower stoch (fun _ ↦ by norm_num : ∀ i : S, 0 ≤ (fun _ ↦ (1 / 6 : ℝ)) i)
    (by norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ]) stat eig
    (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) jumps 1 (true, 0)
  refine ⟨by norm_num [K], ?_, ?_⟩
  · norm_num [sign, sgn] at h; simpa using h
  · norm_num [tvRow, K, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ]

-- The law at time two is not the stationary law: in the example above the
-- stationary sign variance is one, but the variance starting at +1 is 175/256.
example : variance ((K ^ 2) (true, 0)) sign = 175 / 256 := by
  have sm := sum_row_of_mem_rowStochastic ((rowStochastic ℝ S).pow_mem stoch 2) (true, 0)
  have m := (row_moments stoch eig (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    jumps 2 (true, 0)).1
  have sq : (fun x : S ↦ (sign x) ^ 2) = fun _ ↦ 1 := by
    funext x; cases h : x.1 <;> norm_num [sign, sgn, h]
  rw [variance_eq_sub sm, sq, expectation_const sm, m]; norm_num [sign, sgn]

-- At dimension 64 the all-ones start is still farther than 1/2 from uniform at
-- time 64. The calculation only uses the one-dimensional bound, not 2^64 states.
example : 1 / 2 < tvRow (transition 64 ^ 64) (fun _ ↦ 1 / (2 : ℝ) ^ 64) (fun _ ↦ true) := by
  apply lt_of_lt_of_le _ (cube_tv (by decide : 2 ≤ 64) 64); norm_num

end
end MathlibExtTest.WilsonLowerBound
