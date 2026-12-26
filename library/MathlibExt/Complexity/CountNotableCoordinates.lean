/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Few coordinates exceed a stable-influence threshold.** For a real function on the
uniform Boolean cube with variance at most one, count the coordinates whose $(1-\delta)$-stable
influence is at least $\varepsilon$. There are at most $1/(\delta\varepsilon)$ of them when
$0<\delta\le1$ and $\varepsilon>0$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §2.4, Proposition 2.54, p. 57; see also §6.1, Definition 6.9, p. 145.
The proposition states the bound for $0<\varepsilon\le1$; the case $\varepsilon>1$ is proved
here. -/
theorem notable_coordinates_bound {n : ℕ} (f : BoolCube n → ℝ) (hv : boolVariance f ≤ 1)
    {δ ε : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (he : 0 < ε) :
    let inf := fun i => ∑ S : Finset (Fin n) with i ∈ S,
      (1-δ)^(S.card-1) * boolFourierCoeff n f S ^ 2
    ((univ.filter fun i => ε ≤ inf i).card : ℝ) ≤ 1 / (δ * ε) := by
  classical
  intro inf
  let r := 1 - δ
  have hr : 0 ≤ r := sub_nonneg.mpr hd'
  have hr' : r ≤ 1 := by dsimp [r]; linarith
  let a := boolFourierCoeff n f
  have level (k : ℕ) : δ * (k * r^(k-1)) ≤ if k = 0 then 0 else 1 := by
    cases k with
    | zero => simp
    | succ j =>
      have low : ((j+1 : ℕ) : ℝ) * r^j ≤ ∑ i ∈ range (j+1), r^i := by
        calc _ = ∑ _i ∈ range (j+1), r^j := by simp
             _ ≤ _ := sum_le_sum fun i hi =>
               pow_le_pow_of_le_one hr hr' (by simpa using mem_range.mp hi)
      have eq := geom_sum_mul_neg r (j+1)
      have := mul_le_mul_of_nonneg_right low hd.le
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      rw [show 1 - r = δ by dsimp [r]; ring] at eq
      nlinarith [pow_nonneg hr (j+1)]
  have total : δ * (∑ i, inf i) ≤ boolVariance f := by
    simp only [inf,sum_filter]; rw [sum_comm,mul_sum,boolVariance_eq_sum_sq,sum_filter]
    apply sum_le_sum; intro S _
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    have le := mul_le_mul_of_nonneg_right (level S.card) (sq_nonneg (a S))
    by_cases h : S = ∅
    · subst S
      simp
    · have hs : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr h
      have hcard : S.card ≠ 0 := fun hz => h (Finset.card_eq_zero.mp hz)
      simpa only [a, r, if_pos h, if_pos hs, if_neg h, if_neg hcard, one_mul, mul_assoc]
        using le
  let J := univ.filter fun i => ε ≤ inf i
  have nn i : 0 ≤ inf i := sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hr _) (sq_nonneg _)
  have low : J.card * ε ≤ ∑ i, inf i := by
    calc _ = ∑ _i ∈ J, ε := by simp
         _ ≤ ∑ i ∈ J, inf i := sum_le_sum fun i hi => (mem_filter.mp hi).2
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => nn i
  apply (le_div_iff₀ (mul_pos hd he)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left low hd.le,total,hv]

end BooleanCube
