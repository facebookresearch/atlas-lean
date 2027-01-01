/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Anonymous one-trial omissions and rate-polynomial recovery

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent trials, pp. 22–23; §3.5.4, sample means and moments, pp. 68–69. Vadhan studies
independent repetitions and finite sample averages. The anonymous deletion response and its
missing coefficient are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.OneMissingCoinRootPolynomial
open Polynomial

/-- **Count-score transform with a single unlabeled omission.** At each possible
missing position score a success by $X-1$ and a failure by $X$, multiplying scores on
retained trials. Assume the trials within the panel are mutually independent, so their
expected scores multiply. A coin of bias $p$ has expected score $X-p$. Sum over omissions
rather than dividing by the known number of coins. The scorer needs only the retained count,
not the identities of the successful trials.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent trials, pp. 22–23; §3.5.4, sample means and moments, pp. 68–69. Vadhan
considers independent repetitions. This symmetrized omitted-count transform is defined here. -/
noncomputable def missed : List ℝ → ℝ[X]
  | [] => 0
  | a::s => (s.map (fun v ↦ X-C v)).prod+(X-C a)*missed s

/-- **One omission hides only the constant coefficient of the rate-root polynomial.**
For two coin panels of equal known size, with mutually independent trials within each
panel, the omitted-count transforms are equal if and only if
the monic polynomials having the biases as roots differ by a constant. The
transform is the derivative of this polynomial. The probability that the full panel consists
entirely of successes supplies its missing constant, and thus identifies the complete bias
multiset. Even three strictly interior rates are not identified by the omitted transform alone.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent trials, pp. 22–23; §3.5.4, sample means and moments, pp. 68–69. Vadhan uses
independent trials and count moments. The anonymous omission ambiguity and its repair by a
full-panel observation are proved here. -/
theorem identify (s t : List ℝ) (len : s.length = t.length) :
    let P := fun l : List ℝ ↦ (l.map (fun a ↦ X-C a)).prod
    (missed s=derivative (P s)) ∧ (missed s=missed t ↔ ∃ c : ℝ,P s-P t=C c) ∧
      ((missed s=missed t ∧ s.prod=t.prod) ↔ s.Perm t) ∧
      ∃ u v : List ℝ,u.length=3 ∧ v.length=3 ∧ (∀ a∈u,a∈Set.Ioo (0:ℝ) 1) ∧
        (∀ a∈v,a∈Set.Ioo (0:ℝ) 1) ∧ missed u=missed v ∧ ¬u.Perm v := by
  classical
  intro P
  have der (l : List ℝ) : missed l=derivative (P l) := by
    induction l with
    | nil => simp [missed,P]
    | cons a l ih => simp only [missed,P,List.map_cons,List.prod_cons,derivative_mul,
                        derivative_sub,derivative_X,derivative_C,sub_zero,one_mul] at ih ⊢; rw [ih]
  have same : missed s=missed t ↔ ∃ c : ℝ,P s-P t=C c := by
    rw [der,der]; constructor
    · intro e; exact ⟨_,eq_C_of_derivative_eq_zero (by rw [derivative_sub,e,sub_self])⟩
    · rintro ⟨c,h⟩; have e := congrArg derivative h; rw [derivative_sub,derivative_C] at e
      exact sub_eq_zero.mp e
  have zero (l : List ℝ) : (P l).eval 0=(-1)^l.length*l.prod := by
    induction l with
    | nil => simp [P]
    | cons a l ih =>
      change ((X-C a)*P l).eval 0=_
      rw [eval_mul,eval_sub,eval_X,eval_C,ih,List.length_cons,List.prod_cons,pow_succ]; ring
  refine ⟨der s,same,⟨?_,?_⟩,?_⟩
  · rintro ⟨eq,prod⟩; obtain ⟨c,h⟩ := same.mp eq; have e := congrArg (fun z : ℝ[X] ↦ z.eval 0) h
    simp only [eval_sub,eval_C,zero,len,prod,sub_self] at e
    have pol := sub_eq_zero.mp (show P s-P t=0 by rw [h,← e,C_0]);
    have root (l : List ℝ) : (P l).roots=(l : Multiset ℝ) := by
      simpa only [P,Multiset.map_coe,Multiset.prod_coe] using
        roots_multiset_prod_X_sub_C (l : Multiset ℝ)
    exact Quotient.exact (show (s : Multiset ℝ)=(t : Multiset ℝ) by rw [← root,← root,pol])
  · intro perm; exact ⟨by rw [der,der,show P s=P t from (perm.map _).prod_eq],perm.prod_eq⟩
  · let u : List ℝ := [1/10,5/10,6/10]; let v : List ℝ := [2/10,3/10,7/10]
    refine ⟨u,v,rfl,rfl,?_,?_,?_,?_⟩
    · intro a ha; simp only [u,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl <;> norm_num
    · intro a ha; simp only [v,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl <;> norm_num
    · apply Polynomial.funext; intro a; norm_num [u,v,missed,eval_mul,eval_sub,eval_add]; ring
    · intro h; have z := h.mem_iff.mp (show (1/10:ℝ)∈u by simp [u]); norm_num [v] at z

end MathlibExt.Probability.OneMissingCoinRootPolynomial
