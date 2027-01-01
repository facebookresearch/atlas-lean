/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialTail
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset ProbabilityTheory
open scoped BigOperators

private noncomputable def atom (m j : ℕ) (p : ℝ) := (m.choose j:ℝ)*p^j*(1-p)^(m-j)

private lemma total (m : ℕ) (p : ℝ) : (∑ j∈range (m+1),atom m j p)=1 := by
  have h := add_pow p (1-p) m; rw [add_sub_cancel,one_pow] at h
  rw [h]; apply sum_congr rfl; intro j _; dsimp only [atom]; ring

/-- **Balancing the conditional split of two labels cannot decrease any distinct-count tail.**
Merge two labels before observing a finite sample. A merged pattern records how many times the
pair was drawn and how many distinct outside labels occurred. Conditional on each pattern, refine
its pair visits independently with one common split probability. Replace a split $a$ by $b$ with
$0<a<b\le1/2$, leaving the merged law unchanged. For any requested distinct count $k$ the tail
cannot decrease. It rises strictly exactly when $k=d_i+2$ for some positive-mass pattern $i$ that
has $d_i$ distinct outside labels and visits the pair at least twice. The merged patterns may have
any finite probability law, including that induced by independent draws from a categorical
distribution.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, uses repeated independent draws from a finite
full-support law. The distinct-count tail order and exact strictness witnesses for rebalancing
two labels are proved here. -/
theorem two_label_occupancy_order {I : Type*} [Fintype I] (w : I → ℝ) (m d : I → ℕ)
    (nw : ∀ i, 0 ≤ w i) (law : (∑ i, w i) = 1) (a b : ℝ) (pa : 0 < a) (ab : a < b)
    (ub : b ≤ 1 / 2) :
    let seen := fun i j => d i+(if 0<j then 1 else 0)+(if j<m i then 1 else 0)
    let T := fun p k => ∑ i,w i*∑ j∈range (m i+1),if k≤seen i j then
      ((m i).choose j:ℝ)*p^j*(1-p)^(m i-j) else 0
    T a 0=1 ∧ ∀ k,T a k≤T b k ∧ (T a k<T b k ↔ ∃ i,0<w i ∧ 2≤m i ∧ k=d i+2) := by
  classical
  intro seen T
  let R := fun (p : ℝ) k i => ∑ j∈range (m i+1),if k≤seen i j then atom (m i) j p else 0
  have dec (p : ℝ) k i : R p k i=if m i=0 then (if k≤d i then 1 else 0) else
      if k≤d i+1 then 1 else if k=d i+2 then 1-p^(m i)-(1-p)^(m i) else 0 := by
    by_cases z : m i=0
    · simp [R,seen,z,atom]
    · rw [ite_eq_right z]; by_cases low : k≤d i+1
      · rw [ite_eq_left low,←total (m i) p]; apply sum_congr rfl; intro j hj
        dsimp only [seen]; apply ite_eq_left; split_ifs <;> omega
      · rw [ite_eq_right low]; by_cases edge : k=d i+2
        · rw [ite_eq_left edge]; have point j (hj : j∈range (m i+1)) :
              (if k≤seen i j then atom (m i) j p else 0)=atom (m i) j p-
                (if j=m i then p^(m i) else 0)-(if j=0 then (1-p)^(m i) else 0) := by
            have le := Nat.le_of_lt_succ (mem_range.mp hj); dsimp only [seen]
            by_cases e : j=0
            · subst j; simp [Ne.symm z,show 0<m i by omega,edge,atom]
            · by_cases top : j=m i
              · subst j; simp [edge,show 0<m i by omega,z,atom]
              · simp [Nat.pos_of_ne_zero e,le.lt_of_ne top,edge,e,top]
          dsimp only [R]; rw [sum_congr rfl point]; simp [sum_sub_distrib,total]
        · rw [ite_eq_right edge]; apply sum_eq_zero; intro j _; apply ite_eq_right
          dsimp only [seen]; split_ifs <;> omega
  have fall m (hm : 2≤m) : a^m+(1-a)^m>b^m+(1-b)^m := by
    let f := fun x : ℝ => x^m+(1-x)^m
    have der x : HasDerivAt f ((m:ℝ)*(x^(m-1)-(1-x)^(m-1))) x := by
      convert ((hasDerivAt_pow m x).fun_add (((hasDerivAt_id x).const_sub 1).pow m)) using 1 <;>
        simp [f]; ring
    have strict : StrictAntiOn f (Set.Icc 0 (1/2)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc ..) (fun x _ => (der
        x).continuousAt.continuousWithinAt)
      intro x hx; rw [interior_Icc] at hx; rw [(der x).deriv]
      apply mul_neg_of_pos_of_neg (by positivity)
      exact sub_neg.mpr (pow_lt_pow_left₀ (by linarith only [hx.2]) hx.1.le (by omega))
    exact strict ⟨pa.le,ab.le.trans ub⟩ ⟨(pa.trans ab).le,ub⟩ ab
  have step k i : R a k i≤R b k i ∧ (R a k i<R b k i ↔ 2≤m i ∧ k=d i+2) := by
    simp only [dec]; by_cases two : 2≤m i
    · have z : m i≠0 := by omega
      simp only [ite_eq_right z,two,true_and]; split_ifs with low eq
      · simp [show k≠d i+2 by omega]
      · have h := fall _ two; exact ⟨by linarith only [h],by simp [eq]; linarith only [h]⟩
      · simp [eq]
    · rcases (show m i=0 ∨ m i=1 by omega) with z|z <;> simp [z]
  have zero p : T p 0=1 := by
    change (∑ i,w i*R p 0 i)=1; simp [dec,law]
  refine ⟨zero _,fun k => ?_⟩
  have weak i : w i*R a k i≤w i*R b k i := mul_le_mul_of_nonneg_left (step k i).1 (nw i)
  change (∑ i,w i*R a k i)≤∑ i,w i*R b k i ∧ _
  refine ⟨sum_le_sum (fun i _ => weak i),⟨?_,?_⟩⟩
  · intro h; by_contra! no
    have same i : w i*R a k i=w i*R b k i := by
      by_cases z : w i=0; · simp [z]
      have n := no i ((nw i).lt_of_ne (Ne.symm z)); have nr : ¬(2≤m i ∧ k=d i+2) := by tauto
      exact congrArg (w i*·) (le_antisymm (step k i).1 (le_of_not_gt (mt (step k i).2.mp nr)))
    exact h.ne (sum_congr rfl (fun i _ => same i))
  · rintro ⟨i,wi,mi,di⟩; exact sum_lt_sum (fun i _ => weak i)
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left ((step k i).2.mpr ⟨mi,di⟩) wi⟩

end MathlibExt.Probability
