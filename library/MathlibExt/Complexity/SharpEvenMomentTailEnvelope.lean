/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset

/-- **Second and fourth moments determine a sharp two-regime upper-tail envelope.**
Let $B\ge 1$ and $s>1$. Consider the finite probability laws of a random variable $Y\ge 0$
with $E[Y]=1$ and $E[Y^2]\le B$ (finitely many weights $p_i\ge 0$ summing to one, on values
$y_i\ge 0$). The maximum over these laws of the probability of $Y\ge s$ is $1/s$ when $s\le B$
and $(B-1)/((s-1)^2+B-1)$ when $s>B$: every such law gives at most this probability, and a law
with at most two support points attains it, putting this probability on $s$ and the rest on one
point $a$ with $0\le a<s$. At $B=1$ this law is the point mass at $1$, and $s$ has zero mass.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 9.3, p. 249, which gives the fourth-moment Markov bound for
a nonzero B-reasonable variable. The optimal envelope using both even moments, including
two-point attainment on each branch, is proved here for a finite probability law. -/
theorem sharp_even_moment_tail_envelope (B s : ℝ) (hB : 1 ≤ B) (hs : 1 < s) :
    let bound := if s ≤ B then 1/s else (B-1)/((s-1)^2+B-1)
    (∀ {I : Type} [Fintype I] (p y : I → ℝ), (∀ i,0 ≤ p i) → (∀ i,0 ≤ y i) →
      (∑ i,p i)=1 → (∑ i,p i*y i)=1 → (∑ i,p i*(y i)^2)≤B →
      (∑ i,p i*(if s≤y i then 1 else 0)) ≤ bound) ∧
    ∃ a : ℝ, 0≤a ∧ a<s ∧ 0≤bound ∧ bound≤1 ∧
      bound*s+(1-bound)*a=1 ∧ bound*s^2+(1-bound)*a^2≤B := by
  classical
  intro bound
  have sp : 0<s := by linarith
  have ep : 0<s-1 := by linarith
  have den : 0<(s-1)^2+B-1 := by nlinarith [sq_pos_of_pos ep]
  let a := 1-(B-1)/(s-1)
  have ae : a*(s-1)=s-B := by dsimp [a]; field_simp; ring
  have gap : 0<s-a := by dsimp [a]; linarith [div_nonneg (sub_nonneg.mpr hB) ep.le]
  constructor
  · intro I _ p y hp hy mass avg sec
    by_cases small : s≤B
    · dsimp only [bound]; rw [ite_eq_left small,le_div_iff₀ sp,sum_mul]; apply le_trans _ avg.le
      apply sum_le_sum; intro i _; split_ifs with h
      · simpa using mul_le_mul_of_nonneg_left h (hp i)
      · simp [mul_nonneg (hp i) (hy i)]
    · have comp : ∀ i, p i*(if s≤y i then 1 else 0)*(s-a)^2 ≤ p i*(y i-a)^2 := by
        intro i; split_ifs with h
        · rw [mul_one]; apply mul_le_mul_of_nonneg_left _ (hp i)
          exact pow_le_pow_left₀ gap.le (by linarith) _
        · simp [mul_nonneg (hp i) (sq_nonneg _)]
      have sum := sum_le_sum (s := univ) (fun i _ => comp i)
      rw [← sum_mul] at sum
      have ex : (∑ i,p i*(y i-a)^2)=(∑ i,p i*(y i)^2)-2*a+a^2 := by
        simp_rw [show ∀ i,p i*(y i-a)^2=p i*y i^2-p i*y i*(2*a)+p i*a^2 by intro i; ring,
          sum_add_distrib,sum_sub_distrib,← sum_mul,avg,mass]; ring
      rw [ex] at sum; dsimp only [bound]; rw [ite_eq_right small]
      apply le_trans (b := (B-2*a+a^2)/(s-a)^2)
      · apply (le_div_iff₀ (sq_pos_of_pos gap)).mpr; linarith only [sum,sec]
      apply le_of_eq; apply (div_eq_div_iff (sq_pos_of_pos gap).ne' den.ne').mpr
      dsimp [a]; field_simp; ring
  · by_cases small : s≤B
    · dsimp only [bound]; rw [ite_eq_left small]; refine ⟨0,le_rfl,sp,by positivity,?_,?_,?_⟩
      · exact (div_le_one sp).mpr hs.le
      · field_simp; ring
      · field_simp; nlinarith
    · dsimp only [bound]; rw [ite_eq_right small]; refine ⟨a,?_,by linarith,?_,?_,?_,?_⟩
      · exact nonneg_of_mul_nonneg_left (ae.trans_ge (by linarith)) ep
      · exact div_nonneg (by linarith) den.le
      · exact (div_le_one den).mpr (by nlinarith [sq_nonneg (s-1)])
      · dsimp [a]; field_simp; ring
      · apply le_of_eq; dsimp [a]; field_simp; ring

end MathlibExt.Complexity
