/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.LinearCombination

/-! # Nonintegral coordinates on an integral Weierstrass equation -/

namespace MetaMathlibExt

private lemma bounds (a b : WithTop ℤ) (h : ¬ (0 ≤ a ∧ 0 ≤ b)) :
    let t := min (3 • a) (2 • b)
    t < a+b ∧ t < b ∧ t < 2 • a ∧ t < a ∧ t < 0 := by
  dsimp only
  induction a using WithTop.recTopCoe <;> induction b using WithTop.recTopCoe <;>
    simp only [succ_nsmul, zero_nsmul, zero_add, WithTop.top_add, WithTop.add_top,
      ← WithTop.coe_add, min_lt_iff, WithTop.coe_lt_coe, ← WithTop.coe_zero,
      WithTop.coe_le_coe, WithTop.coe_lt_top, le_top, lt_self_iff_false, not_top_lt,
      false_or, or_false, or_true, true_and, and_true,
      not_true_eq_false] at * <;> omega

private lemma orders (a b : WithTop ℤ) (h : ¬ (0 ≤ a ∧ 0 ≤ b)) (eq : 3 • a = 2 • b) :
    ∃ n : ℕ, 0 < n ∧ a = ((-(2*(n:ℤ)) : ℤ) : WithTop ℤ) ∧
      b = ((-(3*(n:ℤ)) : ℤ) : WithTop ℤ) := by
  induction a using WithTop.recTopCoe with
  | top => cases b using WithTop.recTopCoe <;>
      simp_all only [succ_nsmul, zero_nsmul, zero_add, WithTop.top_add, le_top, not_true_eq_false,
        and_self, ← WithTop.coe_add, WithTop.top_ne_coe]
  | coe a =>
    cases b using WithTop.recTopCoe with
    | top => simp only [succ_nsmul, zero_nsmul, zero_add, WithTop.top_add,
        ← WithTop.coe_add, WithTop.coe_ne_top] at eq
    | coe b =>
      simp only [succ_nsmul, zero_nsmul, zero_add, ← WithTop.coe_add, WithTop.coe_inj] at eq
      simp only [← WithTop.coe_zero, WithTop.coe_le_coe] at h
      refine ⟨(-a / 2).toNat,by omega, WithTop.coe_inj.mpr (by omega),
        WithTop.coe_inj.mpr (by omega)⟩

/-- **Negative coordinate valuations of a Weierstrass point occur in the ratio two to three.**
Let $v$ be an additive valuation on a field $K$ with values in $\mathbb{Z}\cup\{\infty\}$, and
let a long Weierstrass equation over $K$ (not necessarily nonsingular) have all five
coefficients integral ($v(a_i)\ge0$). For a finite point, the two affine coordinates are
either both integral or have valuations $-2n,-3n$ for a positive integer $n$.

Source: P. L. Clark, [*Supplementary Lecture Notes on Elliptic Curves*](https://web.archive.org/web/20210107203142id_/http://math.uga.edu/~pete/8430Elliptic_Curves.pdf),
§9.6, Lemma 9.6(a),(b), pp. 58–59. Its proof is assigned as an exercise and derived here. The
source states this for an elliptic curve; nonsingularity is not used. -/
public theorem integral_weierstrass_point_negative_valuation_pair {K : Type*} [Field K]
    (W : WeierstrassCurve.Affine K) (v : AddValuation K (WithTop ℤ))
    (h₁ : 0 ≤ v W.a₁) (h₂ : 0 ≤ v W.a₂) (h₃ : 0 ≤ v W.a₃) (h₄ : 0 ≤ v W.a₄)
    (h₆ : 0 ≤ v W.a₆) (x y : K) (h : W.Equation x y) :
    (0 ≤ v x ∧ 0 ≤ v y) ∨ ∃ n : ℕ, 0 < n ∧ v x = ((-(2*(n:ℤ)) : ℤ) : WithTop ℤ) ∧
      v y = ((-(3*(n:ℤ)) : ℤ) : WithTop ℤ) := by
  by_cases pos : 0 ≤ v x ∧ 0 ≤ v y
  · exact Or.inl pos
  right; apply orders _ _ pos; by_contra neq
  let t := min (3 • v x) (2 • v y)
  obtain ⟨hxy,hy,hxx,hx,hz⟩ := bounds (v x) (v y) pos
  have hsmall : t < v (W.a₁*x*y + W.a₃*y - W.a₂*x^2 - W.a₄*x - W.a₆) := by
    apply lt_of_lt_of_le _ (v.map_sub _ _); apply lt_min _ (hz.trans_le h₆)
    apply lt_of_lt_of_le _ (v.map_sub _ _); apply lt_min _ ?_
    · apply lt_of_lt_of_le _ (v.map_sub _ _); apply lt_min _ ?_
      · apply lt_of_lt_of_le _ (v.map_add _ _); apply lt_min
        · rw [v.map_mul,v.map_mul,add_assoc]; exact hxy.trans_le (le_add_of_nonneg_left h₁)
        · rw [v.map_mul]; exact hy.trans_le (le_add_of_nonneg_left h₃)
      · rw [v.map_mul,v.map_pow]; exact hxx.trans_le (le_add_of_nonneg_left h₂)
    · rw [v.map_mul]; exact hx.trans_le (le_add_of_nonneg_left h₄)
  have E : x^3-y^2 = W.a₁*x*y + W.a₃*y - W.a₂*x^2 - W.a₄*x - W.a₆ := by
    linear_combination -(W.equation_iff x y |>.mp h)
  rw [← E,sub_eq_add_neg,v.map_add_of_distinct_val (by simpa using neq),v.map_pow,v.map_neg,
    v.map_pow] at hsmall
  exact lt_irrefl _ hsmall

end MetaMathlibExt
