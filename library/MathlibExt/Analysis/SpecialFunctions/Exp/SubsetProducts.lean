/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Products over subsets and the exponential

For reals `y i ≥ 0` indexed by a finite set `s`, the products `∏_{i ∈ T} y i` over the subsets
`T ⊆ s` with at least two elements add up to at most `exp (∑ y) - 1 - ∑ y`: they are the terms
of the expansion of `∏ (1 + y i)` other than `1` and `∑ y`, and `1 + y ≤ exp y`. Applied to the
`x i / p`, for `x i ≥ 0` and `p > 0`, the quotients `(∏_{i ∈ T} x i) / p ^ (#T - 1)` over the
same subsets add up to at most `p (exp (∑ x / p) - 1 - ∑ x / p)`.

## Main results

* `SubsetProduct.sum_prod_le_exp_sub`: the bound for the products of the `y i`.
* `SubsetProduct.sum_prod_div_pow_le`: the bound for the products of the `x i` divided by
  `p ^ (#T - 1)`.
-/

@[expose] public section

namespace SubsetProduct

open Finset

variable {ι : Type*}

/-- For `y ≥ 0`, `∑_{T ⊆ s, #T ≥ 2} ∏_{i ∈ T} y i ≤ exp (∑ y) - 1 - ∑ y`. -/
theorem sum_prod_le_exp_sub (s : Finset ι) (y : ι → ℝ) (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∑ T ∈ s.powerset.filter (fun T => 2 ≤ T.card), ∏ i ∈ T, y i ≤
      Real.exp (∑ i ∈ s, y i) - 1 - ∑ i ∈ s, y i := by
  classical
  have hlow : (s.powerset.filter fun T => ¬2 ≤ T.card) =
      insert ∅ (s.map ⟨fun i => {i}, Finset.singleton_injective⟩) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coeFn_mk, not_le]
    constructor
    · rintro ⟨hT, hc⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h0 | h1
      · exact Or.inl (Finset.card_eq_zero.1 (Nat.lt_one_iff.1 h0))
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
        exact Or.inr ⟨a, hT (Finset.mem_singleton_self a), rfl⟩
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact ⟨Finset.empty_subset _, by simp⟩
      · exact ⟨Finset.singleton_subset_iff.2 ha, by simp⟩
  have hnot : (∅ : Finset ι) ∉ s.map ⟨fun i => {i}, Finset.singleton_injective⟩ := by
    simp [eq_comm]
  have hsplit := Finset.sum_filter_add_sum_filter_not s.powerset (fun T => 2 ≤ T.card)
    (fun T => ∏ i ∈ T, y i)
  rw [hlow, Finset.sum_insert hnot, Finset.sum_map, ← Finset.prod_one_add] at hsplit
  simp only [Finset.prod_empty, Function.Embedding.coeFn_mk, Finset.prod_singleton] at hsplit
  have hexp : ∏ i ∈ s, (1 + y i) ≤ Real.exp (∑ i ∈ s, y i) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i hi => by linarith [hy i hi]) fun i _ => ?_
    linarith [Real.add_one_le_exp (y i)]
  linarith

/-- For `x ≥ 0`, `p > 0`: `∑_{#T ≥ 2} (∏_T x) / p ^ (#T - 1) ≤ p (exp (∑ x / p) - 1 - ∑ x / p)`. -/
theorem sum_prod_div_pow_le (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) {p : ℝ}
    (hp : 0 < p) :
    ∑ T ∈ s.powerset.filter (fun T => 2 ≤ T.card), (∏ i ∈ T, x i) / p ^ (T.card - 1) ≤
      p * (Real.exp ((∑ i ∈ s, x i) / p) - 1 - (∑ i ∈ s, x i) / p) := by
  have key := sum_prod_le_exp_sub s (fun i => x i / p) fun i hi => div_nonneg (hx i hi) hp.le
  rw [← Finset.sum_div] at key
  have hterm : ∀ T ∈ s.powerset.filter (fun T => 2 ≤ T.card),
      (∏ i ∈ T, x i) / p ^ (T.card - 1) = p * ∏ i ∈ T, x i / p := by
    intro T hT
    have hc : 1 ≤ T.card := le_trans (by omega) (Finset.mem_filter.1 hT).2
    have hpow : p ^ T.card = p * p ^ (T.card - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hc]
    rw [Finset.prod_div_distrib, Finset.prod_const, hpow]
    generalize ∏ i ∈ T, x i = X
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left key hp.le

end SubsetProduct
