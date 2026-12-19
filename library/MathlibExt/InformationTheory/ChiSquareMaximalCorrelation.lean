/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace InformationTheory

open Finset Real

/-- **Pearson contraction equals squared maximal correlation.** Let $p$ be a law on a finite input
alphabet and $W$ a channel to a finite output alphabet with induced law $q$. Suppose both
marginals have positive mass at every letter. A nonnegative
constant $c$ contracts Pearson divergence from this reference, meaning
$\chi^2(rW\Vert q)\le c\,\chi^2(r\Vert p)$ for every alternative input law $r$, precisely when
$\operatorname{Cov}(h(X),g(Y))^2\le c\operatorname{Var}(h(X))\operatorname{Var}(g(Y))$ for
all centered real statistics $h,g$ under $pW$. Thus the smallest contraction constant is the
smallest squared-correlation bound, including when all input or output statistics are constant.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Theorem 33.12(c) and its proof, p. 640, identify the finite-alphabet Pearson
contraction coefficient with the supremum of squared correlations. This formalization gives the
division-free bound for each nonnegative constant and includes zero-variance statistics.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem chi_square_maximal_correlation {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (W : X → Y → ℝ) (hp : ∀ x, 0 < p x) (pn : ∑ x, p x = 1)
    (hw : ∀ x y, 0 ≤ W x y) (wn : ∀ x, ∑ y, W x y = 1) (c : ℝ) (hc : 0 ≤ c) :
    let out := fun (r : X → ℝ) y => ∑ x, r x*W x y
    let q := out p
    (∀ y, 0 < q y) → (∀ y, 0 ≤ q y) ∧
      ((∀ r : X → ℝ, (∀ x, 0 ≤ r x) → ∑ x, r x = 1 →
        (∑ y, (out r y-q y)^2/q y) ≤ c*∑ x, (r x-p x)^2/p x) ↔
      ∀ (h : X → ℝ) (g : Y → ℝ), ∑ x, p x*h x = 0 → ∑ y, q y*g y = 0 →
        (∑ y, ∑ x, p x*W x y*h x*g y)^2 ≤ c*(∑ x, p x*(h x)^2)*∑ y, q y*(g y)^2) := by
  classical
  intro out q qp
  let T := fun (h : X → ℝ) y => (∑ x, p x*W x y*h x)/q y
  let V := fun (h : X → ℝ) => ∑ x, p x*(h x)^2
  let U := fun (g : Y → ℝ) => ∑ y, q y*(g y)^2
  have qt h y : q y*T h y = ∑ x, p x*W x y*h x := mul_div_cancel₀ _ (qp y).ne'
  have mean h : ∑ y, q y*T h y = ∑ x, p x*h x := by
    simp_rw [qt]; rw [sum_comm]; simp_rw [← sum_mul,← mul_sum,wn,mul_one]
  have cov h (g : Y → ℝ) : (∑ y, ∑ x, p x*W x y*h x*g y) = ∑ y, q y*T h y*g y := by
    simp_rw [qt, sum_mul]
  have mid : (∀ r : X → ℝ, (∀ x, 0 ≤ r x) → ∑ x, r x = 1 →
      (∑ y, (out r y-q y)^2/q y) ≤ c*∑ x, (r x-p x)^2/p x) ↔
      ∀ h : X → ℝ, ∑ x, p x*h x = 0 → U (T h) ≤ c*V h := by
    constructor
    · intro bound h centered
      let s := 1+∑ x, |h x|
      have sp : 0 < s := by
        dsimp [s]; linarith [sum_nonneg (s := univ) (fun x _ => abs_nonneg (h x))]
      let r := fun x => p x*(1+h x/s)
      have r0 x : 0 ≤ r x := by
        have a := single_le_sum (s := univ) (fun j _ => abs_nonneg (h j)) (mem_univ x)
        have h0 : -s ≤ h x := by dsimp [s]; linarith [neg_abs_le (h x)]
        apply mul_nonneg (hp _).le; rw [show 1+h x/s = (s+h x)/s by field_simp]
        exact div_nonneg (by linarith) sp.le
      have rx x : r x = p x+(p x*h x)/s := by dsimp [r]; ring
      have rn : ∑ x, r x = 1 := by simp_rw [rx,sum_add_distrib,← sum_div,pn,centered]; simp
      have oy y : out r y = q y + (q y*T h y)/s := by
        rw [qt]; dsimp only [out,q]; rw [sum_div,← sum_add_distrib]
        apply sum_congr rfl; intro x _; rw [rx]; ring
      have b := bound r r0 rn
      have a y : (out r y-q y)^2/q y = (q y*(T h y)^2)/s^2 := by
        rw [oy]; field_simp [(qp y).ne']; ring
      have z x : (r x-p x)^2/p x = (p x*(h x)^2)/s^2 := by rw [rx]; field_simp [(hp x).ne']; ring
      simp_rw [a,z,← sum_div] at b; change U (T h)/s^2 ≤ c*(V h/s^2) at b
      rw [← mul_div_assoc] at b; exact (div_le_div_iff_of_pos_right (sq_pos_of_pos sp)).mp b
    · intro H r _ rn
      let h := fun x => (r x-p x)/p x
      have ph x : p x*h x = r x-p x := mul_div_cancel₀ _ (hp x).ne'
      have centered : ∑ x, p x*h x = 0 := by simp_rw [ph,sum_sub_distrib,rn,pn,sub_self]
      have zy y : q y*T h y = out r y-q y := by
        rw [qt]; dsimp only [q,out]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro x _
        rw [mul_right_comm,ph,sub_mul]
      have a y : q y*(T h y)^2 = (out r y-q y)^2/q y := by rw [← zy]; field_simp [(qp y).ne']
      have z x : p x*(h x)^2 = (r x-p x)^2/p x := by rw [← ph]; field_simp [(hp x).ne']
      simpa only [U,V,a,z] using H h centered
  refine ⟨fun y => sum_nonneg fun x _ => mul_nonneg (hp x).le (hw _ _),mid.trans ?_⟩
  constructor
  · intro H h g h0 _
    let t := T h
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun y => √(q y)*t y) (fun y => √(q y)*g y)
    have a (f : Y → ℝ) y : (√(q y)*f y)^2 = q y*(f y)^2 := by rw [mul_pow,sq_sqrt (qp y).le]
    have z y : √(q y)*t y*(√(q y)*g y) = q y*t y*g y := by
      linear_combination (t y*g y)*(sq_sqrt (qp y).le)
    simp_rw [a,z] at cs; rw [cov]; exact cs.trans (mul_le_mul_of_nonneg_right (H h h0)
      (sum_nonneg fun y _ => mul_nonneg (qp y).le (sq_nonneg _)))
  · intro H h h0
    have b := H h (T h) h0 ((mean h).trans h0)
    rw [cov] at b; simp_rw [mul_assoc,← sq] at b
    change U (T h)^2 ≤ c*(V h*U (T h)) at b
    rw [← mul_assoc] at b
    have positive : 0 ≤ U (T h) := sum_nonneg fun y _ => mul_nonneg (qp y).le (sq_nonneg _)
    rcases positive.eq_or_lt with z | z
    · rw [← z]; exact mul_nonneg hc (sum_nonneg fun x _ => mul_nonneg (hp x).le (sq_nonneg _))
    · rw [sq] at b; exact le_of_mul_le_mul_right b z

end InformationTheory
