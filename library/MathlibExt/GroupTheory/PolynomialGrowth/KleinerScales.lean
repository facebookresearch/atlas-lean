/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Counting scales of large growth

Let `w : ℕ → ℝ` be a monotone sequence with `w j ≥ 1`. For `K > 0` and a window `m`, the number
`n` of indices `j < J` with `w (j + m) > K w j` satisfies `K ^ n ≤ w (J + m) ^ m`: the ratios
`w (j + m) / w j` are at least `1`, and their product over `j < J` telescopes. If moreover
`w j ≤ 4 ^ (a + b j)` and `K = 4 ^ κ`, then `κ n ≤ m (a + b (J + m))`, so that for polynomially
bounded growth most scales have bounded doubling. This is the pigeonhole over scales in
B. Kleiner, *A new proof of Gromov's theorem on groups of polynomial growth*, J. Amer. Math. Soc.
23 (2010), 815–829, §3.

## Main results

* `MathlibExt.GroupTheory.PolynomialGrowth.Harmonic.pow_card_filter_le`: `K ^ n ≤ w (J + m) ^ m`.
* `MathlibExt.GroupTheory.PolynomialGrowth.Harmonic.mul_card_filter_le`: the exponent bound.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowth.Harmonic

open Finset

/-- **Few scales of large growth.** Let `w : ℕ → ℝ` be monotone with `1 ≤ w j` for all `j`, and
let `0 < K`. Then the number `n` of `j < J` with `K * w j < w (j + m)` satisfies
`K ^ n ≤ w (J + m) ^ m`. -/
theorem pow_card_filter_le (w : ℕ → ℝ) (hw : ∀ j, 1 ≤ w j) (hmono : Monotone w) (m J : ℕ)
    {K : ℝ} (hK : 0 < K) :
    K ^ ((range J).filter fun j => K * w j < w (j + m)).card ≤ w (J + m) ^ m := by
  have hw0 : ∀ j, 0 < w j := fun j => one_pos.trans_le (hw j)
  have hratio : ∀ j, 1 ≤ w (j + m) / w j := fun j =>
    (one_le_div (hw0 j)).2 (hmono (Nat.le_add_right j m))
  have htel : (∏ j ∈ range J, w (j + m)) * ∏ i ∈ range m, w i =
      (∏ j ∈ range J, w j) * ∏ i ∈ range m, w (J + i) := by
    rw [← prod_range_add, mul_comm, add_comm J m, prod_range_add]
    simp only [add_comm]
  calc K ^ ((range J).filter fun j => K * w j < w (j + m)).card
      = ∏ j ∈ (range J).filter (fun j => K * w j < w (j + m)), K := by rw [prod_const]
    _ ≤ ∏ j ∈ (range J).filter (fun j => K * w j < w (j + m)), w (j + m) / w j := by
        refine prod_le_prod₀ (fun _ _ => hK.le) fun j hj => ?_
        rw [le_div_iff₀ (hw0 j)]
        exact (mem_filter.1 hj).2.le
    _ ≤ ∏ j ∈ range J, w (j + m) / w j :=
        prod_le_prod_of_subset_of_one_le₀ (filter_subset _ _)
          (fun j _ => zero_le_one.trans (hratio j)) fun j _ _ => hratio j
    _ = (∏ i ∈ range m, w (J + i)) / ∏ i ∈ range m, w i := by
        rw [prod_div_distrib, div_eq_div_iff (prod_pos fun j _ => hw0 j).ne'
          (prod_pos fun j _ => hw0 j).ne', htel, mul_comm]
    _ ≤ ∏ i ∈ range m, w (J + i) :=
        div_le_self (prod_nonneg fun _ _ => (hw0 _).le) (one_le_prod₀ fun i _ => hw i)
    _ ≤ ∏ _i ∈ range m, w (J + m) :=
        prod_le_prod₀ (fun _ _ => (hw0 _).le) fun i hi =>
          hmono (by have := mem_range.1 hi; omega)
    _ = w (J + m) ^ m := by rw [prod_const, card_range]

/-- **Counting scales with exponents.** Let `w : ℕ → ℝ` be monotone with `1 ≤ w j ≤ 4 ^ (a + b j)`
for all `j`. Then the number `n` of `j < J` with `4 ^ κ * w j < w (j + m)` satisfies
`κ n ≤ m (a + b (J + m))`. -/
theorem mul_card_filter_le (w : ℕ → ℝ) (hw : ∀ j, 1 ≤ w j) (hmono : Monotone w) {a b : ℕ}
    (hwb : ∀ j, w j ≤ 4 ^ (a + b * j)) (κ m J : ℕ) :
    κ * ((range J).filter fun j => (4 : ℝ) ^ κ * w j < w (j + m)).card ≤
      m * (a + b * (J + m)) := by
  have h := pow_card_filter_le w hw hmono m J (K := (4 : ℝ) ^ κ) (by positivity)
  rw [← pow_mul] at h
  have h2 : w (J + m) ^ m ≤ ((4 : ℝ) ^ (a + b * (J + m))) ^ m :=
    pow_le_pow_left₀ (one_pos.le.trans (hw _)) (hwb _) m
  rw [← pow_mul] at h2
  have := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 4)).1 (h.trans h2)
  linarith [mul_comm (a + b * (J + m)) m]

end MathlibExt.GroupTheory.PolynomialGrowth.Harmonic
