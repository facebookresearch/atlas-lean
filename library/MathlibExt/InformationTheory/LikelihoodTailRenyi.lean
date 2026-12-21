/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.MeanInequalitiesPow

namespace InformationTheory

open Real Finset

/-- **Rényi moments control the upper likelihood tail of relative entropy.**
For positive laws $p,q$ on a finite alphabet, write $r=p/q$ and let $a>0$ be the excess of
Rényi order over one. If $b>0$ and $a\log b\ge1$, the contribution of $r>b$ to KL is at most
$(\log b)b^{-a}\exp(aD_{1+a}(p\Vert q))$. The same tail has $p$-probability at most
$b^{-a}\exp(aD_{1+a}(p\Vert q))$. Both divergences use nats, and the Rényi moment is
$\sum_x p(x)r(x)^a$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.59(a), p. 189, asks for a divergence tail estimate at
$b>e^{1/(\lambda-1)}$. The finite positive-law version in nats including the threshold
endpoint, and the accompanying probability bound, are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem likelihood_tail_renyi {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (pn : ∑ x, p x = 1) (qn : ∑ x, q x = 1)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (threshold : 1 ≤ a * log b) :
    let r := fun x => p x / q x
    let M := ∑ x, p x * r x ^ a
    let D := log M / a
    let T := univ.filter fun x => b < r x
    (∑ x, q x * r x ^ (1 + a)) = exp (a * D) ∧ 0 ≤ D ∧
      (∑ x ∈ T, p x * log (r x)) ≤ log b / b ^ a * exp (a * D) ∧
      (∑ x ∈ T, p x) ≤ exp (a * D) / b ^ a := by
  classical
  intro r M D T
  have rp x : 0 < r x := div_pos (hp _) (hq _)
  have pp x : q x * r x = p x := by dsimp [r]; field_simp [(hq x).ne']
  have mo : (∑ x,q x*r x^(1+a)) = M := by
    apply sum_congr rfl; intro x _; rw [rpow_add (rp x) 1 a,rpow_one,← mul_assoc,pp]
  have m1 : 1 ≤ M := by
    have e := rpow_arith_mean_le_arith_mean_rpow univ q r (fun x _ => (hq x).le) qn
      (fun x _ => (rp x).le) (by linarith : 1 ≤ 1+a)
    simpa only [pp,pn,one_rpow,mo] using e
  have em : exp (a*D)=M := by
    dsimp only [D]; rw [show a*(log M/a)=log M by field_simp,exp_log (by linarith)]
  rw [em]
  have bt : 0<b^a := rpow_pos_of_pos hb _
  have moment x (hx : x ∈ T) : 1 ≤ r x^a/b^a := by
    apply (one_le_div bt).2; exact rpow_le_rpow hb.le (mem_filter.mp hx).2.le ha.le
  have logbd x (hx : x ∈ T) : log (r x) ≤ log b * (r x^a/b^a) := by
    let y := r x^a/b^a
    have ly : log y = a*(log (r x)-log b) := by
      dsimp only [y]
      rw [log_div (rpow_pos_of_pos (rp x) _).ne' bt.ne',log_rpow (rp x),log_rpow hb]; ring
    have h := log_le_sub_one_of_pos (div_pos (rpow_pos_of_pos (rp x) a) bt)
    change log y ≤ y-1 at h; rw [ly] at h
    have he := mul_nonneg (sub_nonneg.mpr threshold) (sub_nonneg.mpr (moment x hx))
    change _ ≤ log b*y; change 0 ≤ (a*log b-1)*(y-1) at he; nlinarith
  have subsum : (∑ x ∈ T,p x*r x^a) ≤ M := sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => mul_nonneg (hp i).le (rpow_nonneg (rp i).le _))
  refine ⟨mo,div_nonneg (log_nonneg m1) ha.le,?_,?_⟩
  · have z := sum_le_sum (s := T) fun x hx => mul_le_mul_of_nonneg_left (logbd x hx) (hp x).le
    have reorder x : p x*(log b*(r x^a/b^a))=(log b/b^a)*(p x*r x^a) := by ring
    simp_rw [reorder,← mul_sum] at z
    exact z.trans (mul_le_mul_of_nonneg_left subsum (div_nonneg (by nlinarith) bt.le))
  · have z := sum_le_sum (s := T) fun x hx => mul_le_mul_of_nonneg_left (moment x hx) (hp x).le
    simp only [mul_one,← mul_div_assoc,← sum_div] at z
    exact z.trans (div_le_div_of_nonneg_right subsum bt.le)

end InformationTheory
