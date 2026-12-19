/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.LogSum
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

/-- **Information bounds the bias of an adaptively selected score.**
Take a jointly sampled finite data vector and finite index, with positive marginal masses
and arbitrary dependence. Each index labels a real score of the vector. Center each score
by its own data-marginal mean and assume its moment generating function is bounded by
$\exp(s t^2/2)$ for every real $t$, with $s>0$ common to the scores. The absolute mean of
the selected centered score is at most $\sqrt{2sI}$, where $I$ is the mutual information
in nats between data and index. Equivalently, the joint and independent-pair expectations
of the uncentered score differ by at most that amount. Joint masses may vanish.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, (I.18) and Exercise I.56, p. 188. The book asks about a dependence
bias for subgaussian scores and a countable random choice. The finite centered-score statement
with positive marginals and a common moment-generating-function proxy, in nats, is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem adaptive_selection_information {X J : Type*} [Fintype X] [Fintype J]
    (p : X → J → ℝ) (hp : ∀ x j, 0 ≤ p x j) (pn : ∑ x, ∑ j, p x j = 1)
    (A : X → J → ℝ) (s : ℝ) (hs : 0 < s) :
    let u := fun x => ∑ j, p x j
    let v := fun j => ∑ x, p x j
    let c := fun j => ∑ x, u x * A x j
    let B := ∑ x, ∑ j, p x j * (A x j - c j)
    let I := ∑ x, ∑ j, p x j * log (p x j / (u x * v j))
    (∀ x, 0 < u x) → (∀ j, 0 < v j) →
      (∀ j t, (∑ x, u x * exp (t * (A x j - c j))) ≤ exp (s * t ^ 2 / 2)) →
      |B| ≤ √(2 * s * I) := by
  intro u v c B I up vp mg
  have vn : ∑ j, v j = 1 := by dsimp only [v]; rw [sum_comm,pn]
  have key (t : ℝ) : t*B ≤ I+s*t^2/2 := by
    let h := fun x j => t*(A x j-c j)-s*t^2/2
    let q := fun z : X × J => u z.1*v z.2*exp (h z.1 z.2)
    have qp z : 0 < q z := mul_pos (mul_pos (up _) (vp _)) (exp_pos _)
    have tot : ∑ z, q z ≤ 1 := by
      rw [Fintype.sum_prod_type,sum_comm]
      have eq x j : q (x,j) = (v j/exp (s*t^2/2))*(u x*exp (t*(A x j-c j))) := by
        dsimp [q,h]; rw [exp_sub]; ring
      simp_rw [eq,← mul_sum]; apply le_trans (sum_le_sum (s := univ) (fun j _ =>
        mul_le_mul_of_nonneg_left (mg j t) (div_pos (vp j) (exp_pos _)).le))
      simpa only [div_mul_cancel₀ _ (exp_pos _).ne'] using vn.le
    have ls := sum_mul_log_sum_div_sum_le_sum_mul_log_div univ (fun z : X × J => p z.1 z.2) q
      (fun z _ => hp _ _) (fun z _ => qp _)
    have nz : 0 < ∑ z, q z := by
      by_contra! h0
      have z := (sum_eq_zero_iff_of_nonneg (fun z _ => (qp z).le)).mp
        (le_antisymm h0 (sum_nonneg fun z _ => (qp z).le))
      have imp (x : X) (j : J) : p x j = 0 := ((qp (x,j)).ne' (z _ (mem_univ _))).elim
      simp [imp] at pn
    rw [show (∑ z : X × J,p z.1 z.2)=1 by simpa [Fintype.sum_prod_type] using pn] at ls
    have nn := (log_nonneg ((one_le_div nz).2 tot)).trans (by simpa using ls)
    have atom x j : p x j * log (p x j/q (x,j)) =
        p x j*log (p x j/(u x*v j))-t*(p x j*(A x j-c j))+(s*t^2/2)*p x j := by
      by_cases e : p x j=0
      · simp [e]
      · dsimp only [q,h]; rw [log_div e (qp (x,j)).ne',log_mul (mul_pos (up x) (vp j)).ne'
          (exp_pos _).ne',log_exp,log_div e (mul_pos (up x) (vp j)).ne']; ring
    rw [Fintype.sum_prod_type] at nn
    simp only [atom,sum_add_distrib,sum_sub_distrib,← mul_sum,pn,mul_one] at nn
    dsimp only [B,I]; linarith
  have best := key (B/s)
  have sq : B^2 ≤ 2*s*I := by field_simp [hs.ne'] at best; nlinarith
  exact (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp (by
    rw [sq_abs,sq_sqrt ((sq_nonneg B).trans sq)]; exact sq)

end InformationTheory
