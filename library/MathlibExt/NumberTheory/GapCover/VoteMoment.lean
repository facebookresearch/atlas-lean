/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# A second moment with a common event

Each vote requires a common event and a further test. Pairs outside small
exceptional neighborhoods have a joint probability upper bound. The same
second moment controls excess capacity when the common event is certain
and insufficient coverage when the common event is a point surviving.
-/

open Finset Real
open scoped BigOperators

namespace MathlibExt.NumberTheory.GapCover

variable {I Ω : Type*} [Fintype Ω] {τ a ε : ℝ}

private lemma pair_error (X Y J : Ω → ℝ) (ha : 0 < a) (ht : 0 < τ) (hε : 0 ≤ ε)
    (hJ : 𝔼 x, J x * J x = a)
    (hx : (1 - ε) * τ ≤ 𝔼 x, X x * J x) (hy : (1 - ε) * τ ≤ 𝔼 x, Y x * J x)
    (hu : 𝔼 x, X x * Y x ≤ 1) (P : Prop) [Decidable P]
    (hp : ¬P → 𝔼 x, X x * Y x ≤ (1 + ε) * τ ^ 2 / a) :
    𝔼 x, (a / τ * X x - J x) * (a / τ * Y x - J x) ≤
      3 * ε * a + if P then (a / τ) ^ 2 else 0 := by
  have he : (a / τ) ^ 2 * (𝔼 x, X x * Y x) ≤
      (1 + ε) * a + if P then (a / τ) ^ 2 else 0 := by
    split
    · exact (mul_le_of_le_one_right (sq_nonneg _) hu).trans
        (le_add_of_nonneg_left (by positivity))
    · rename_i h
      refine (mul_le_mul_of_nonneg_left (hp h) (sq_nonneg _)).trans_eq ?_
      field_simp
      ring
  have h (x : Ω) :
      (a / τ * X x - J x) * (a / τ * Y x - J x) =
      (a / τ) ^ 2 * (X x * Y x) - a / τ * (X x * J x) - a / τ * (Y x * J x) + J x * J x := by ring
  simp_rw [h, expect_add_distrib, expect_sub_distrib, ← mul_expect, hJ]
  have hx' := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ a / τ)
  have hy' := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ a / τ)
  have eq : a / τ * ((1 - ε) * τ) = a * (1 - ε) := by field_simp
  rw [eq] at hx' hy'
  linarith

/-- Take uniform means on a finite type. Let `a,τ > 0`, `ε ≥ 0`, and take nonnegative weights
on a finite set `S`. Assume the second moment of `J` is `a`, each mixed moment with `J` is at
least `(1-ε)τ`, and each pair moment is at most one. For each index assume pair moments at
most `(1+ε)τ²/a` outside a neighborhood contained in `S` of weight at most `ε τ²`. For total
weight `s` and votes `Z` normalized by `τ`, the mean of `(a Z - s J)²` is at most
`ε a (3 s² + a s)`. -/
public theorem vote_moment (S : Finset I) (b : I → ℝ) (X : I → Ω → ℝ) (J : Ω → ℝ)
    (ha : 0 < a) (ht : 0 < τ) (hε : 0 ≤ ε) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hJ : 𝔼 x, J x * J x = a)
    (hx : ∀ i ∈ S, (1 - ε) * τ ≤ 𝔼 x, X i x * J x)
    (hu : ∀ i ∈ S, ∀ j ∈ S, 𝔼 x, X i x * X j x ≤ 1)
    (D : I → Finset I) (hd : ∀ i ∈ S, D i ⊆ S)
    (he : ∀ i ∈ S, ∑ j ∈ D i, b j ≤ ε * τ ^ 2)
    (hp : ∀ i ∈ S, ∀ j ∈ S, j ∉ D i → 𝔼 x, X i x * X j x ≤ (1 + ε) * τ ^ 2 / a) :
    let s := ∑ i ∈ S, b i
    let Z := fun x => ∑ i ∈ S, b i * X i x / τ
    𝔼 x, (a * Z x - s * J x) ^ 2 ≤ ε * a * (3 * s ^ 2 + a * s) := by
  classical
  intro s Z
  let f (i : I) (x : Ω) := a / τ * X i x - J x
  have h (x : Ω) : a * Z x - s * J x = ∑ i ∈ S, b i * f i x := by
    unfold Z s f
    rw [mul_sum, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hj (i : I) (hi : i ∈ S) :
      ∑ j ∈ S, b j * (𝔼 x, f i x * f j x) ≤ s * (3 * ε * a) + ε * a ^ 2 := by
    refine (sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left
      (pair_error _ _ _ ha ht hε hJ (hx i hi) (hx j hj) (hu i hi j hj) (j ∈ D i)
        (hp i hi j hj)) (hb j hj))).trans ?_
    simp only [mul_add, mul_ite, mul_zero, sum_add_distrib]
    rw [← sum_mul, ← sum_filter, show S.filter (· ∈ D i) = D i from filter_mem_eq_inter |>.trans
      (inter_eq_right.mpr (hd i hi)), ← sum_mul]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right (he i hi) (sq_nonneg _)).trans_eq ?_)
    field_simp
  have eq (x : Ω) : (a * Z x - s * J x) ^ 2 =
      ∑ i ∈ S, b i * ∑ j ∈ S, b j * (f i x * f j x) := by
    rw [h, sq, sum_mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [eq, expect_sum_comm, ← mul_expect, expect_sum_comm, ← mul_expect]
  refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hj i hi) (hb i hi)).trans_eq ?_
  rw [← sum_mul]
  unfold s
  ring

/-- For a real function `Z` on a finite type and `0 ≤ s ≤ 1/2`, suppose the uniform mean
of `(Z - s)²` is at most `ε (3 s² + s)` for `ε ≥ 0`. Then the uniform mean of
`max (Z - 1) 0` is at most `2 ε`. -/
public theorem vote_excess {s : ℝ} (Z : Ω → ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1 / 2)
    (hε : 0 ≤ ε) (he : 𝔼 x, (Z x - s) ^ 2 ≤ ε * (3 * s ^ 2 + s)) :
    𝔼 x, max (Z x - 1) 0 ≤ 2 * ε := by
  refine (expect_le_expect (fun x _ => max_le ?_ (sq_nonneg (Z x - s)))).trans (he.trans ?_)
  · nlinarith [sq_nonneg (Z x - s - 1 / 2)]
  · rw [mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ hε
    nlinarith

/-- On a finite type, let `J` be an indicator of uniform mean `a > 0` and `Z` a nonnegative
function. For `D ≥ 1`, `s ≥ 2 D a`, and `ε ≥ 0`, if the mean of `(a Z - s J)²` is at most
`ε a (3 s² + a s)`, the expectation of `J exp (-Z)` is at most `a (exp (-D) + 16 ε)`. -/
public theorem vote_miss {s D : ℝ} (J Z : Ω → ℝ) (ha : 0 < a) (hε : 0 ≤ ε)
    (hJ : ∀ x, J x = 0 ∨ J x = 1) (hZ : ∀ x, 0 ≤ Z x) (hm : 𝔼 x, J x = a)
    (hD : 1 ≤ D) (hs : 2 * D * a ≤ s)
    (he : 𝔼 x, (a * Z x - s * J x) ^ 2 ≤ ε * a * (3 * s ^ 2 + a * s)) :
    𝔼 x, J x * exp (-Z x) ≤ a * (exp (-D) + 16 * ε) := by
  have has : a ≤ s := by nlinarith
  have hp : 0 < s := ha.trans_le has
  have h (x : Ω) : J x * exp (-Z x) ≤ J x * exp (-D) +
      (4 / s ^ 2) * (a * Z x - s * J x) ^ 2 := by
    rcases hJ x with h | h
    · rw [h, zero_mul, zero_mul, zero_add]
      positivity
    rw [h, one_mul, one_mul, mul_one]
    rcases le_total D (Z x) with hz | hz
    · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (neg_le_neg hz)) (by positivity)
    refine (exp_le_one_iff.mpr (neg_nonpos.mpr (hZ x))).trans
      (le_add_of_nonneg_of_le (exp_pos _).le ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < s ^ 2)]
    have hx : a * Z x ≤ s / 2 := by nlinarith
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hx)]
  refine (expect_le_expect (s := univ) (fun x _ => h x)).trans ?_
  rw [expect_add_distrib, ← expect_mul, hm, ← mul_expect]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ 4 / s ^ 2))).trans ?_
  rw [mul_add a, add_le_add_iff_left]
  have ht : 3 * s ^ 2 + a * s ≤ 4 * s ^ 2 := by nlinarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ ε * a)) (by positivity : 0 ≤ 4 / s ^ 2)).trans_eq ?_
  field_simp
  ring

end MathlibExt.NumberTheory.GapCover
