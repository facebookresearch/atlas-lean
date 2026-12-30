/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace InformationTheory
open Finset Real

/-- **The cheapest precision for every pairwise contrast has a dominant-arm transition.**
For finitely many independent arms let $0<x_i<1$ be their mean-estimate variances in units
of a target contrast variance. A precision design costs $\sum_i a_i/x_i$ with $a_i>0$;
every distinct pair must satisfy $x_i+x_j\le1$. Equal variances $1/2$ cost $2\sum_i a_i$.
They are globally optimal if no arm costs more than all others combined. If arm $k$ dominates
and the remaining cost $R$ is positive, the least cost is $(\sqrt{a_k}+\sqrt R)^2$, strictly
less than equalization. The dominant variance is $\sqrt{a_k}/(\sqrt{a_k}+\sqrt R)$ and all
others take its complement. Real-valued allocation, rather than rounded sample sizes, is used.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660, poses squared-error estimation for linear Gaussian
observations with fixed design. Proved here: the minimum-cost design for all pairwise contrasts.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem all_pair_precision_budget {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    (ap : ∀ i, 0 < a i) :
    let A := ∑ i,a i; let R := fun i => ∑ j∈univ.erase i,a j
    let C := fun x : ι → ℝ => ∑ i,a i/x i
    let ok := fun x : ι → ℝ => (∀ i,x i∈Set.Ioo (0:ℝ) 1) ∧ ∀ i j,i≠j → x i+x j≤1
    let E := fun _ : ι => (1/2:ℝ)
    ok E ∧ C E=2*A ∧ ((∀ k,a k≤R k) → ∀ x,ok x → C E≤C x) ∧
      ∀ k,0<R k → R k<a k → let s := sqrt (a k); let t := sqrt (R k); let h := s/(s+t)
        let X := fun j => if j=k then h else 1-h
        ok X ∧ C X=(s+t)^2 ∧ C X<C E ∧ ∀ x,ok x → C X≤C x := by
  classical
  intro A R C ok E
  have split k : a k+R k=A := add_sum_erase _ _ (mem_univ k)
  have equal : C E=2*A := by dsimp only [C,E,A]; rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  have bound k x (hx : ok x) : a k/x k+R k/(1-x k)≤C x := by
    dsimp only [C,R]; rw [←add_sum_erase _ _ (mem_univ k),sum_div]; apply add_le_add_right
    apply sum_le_sum; intro j hj; have ne := ne_of_mem_erase hj
    exact div_le_div_of_nonneg_left (ap j).le (hx.1 j).1 (by linarith only [hx.2 j k ne])
  refine ⟨⟨by intro i; constructor <;> norm_num [E],by intro i j _; norm_num [E]⟩,equal,?_,?_⟩
  · intro small x hx; rw [equal]; by_cases cap : ∀ i,x i≤1/2
    · dsimp only [C,A]; rw [mul_sum]; apply sum_le_sum; intro i _
      apply (le_div_iff₀ (hx.1 i).1).mpr
      nlinarith only [mul_le_mul_of_nonneg_left (cap i) (ap i).le]
    · push Not at cap; obtain ⟨k,hk⟩ := cap; have xx := (hx.1 k).1
      have yy := sub_pos.mpr (hx.1 k).2
      apply le_trans _ (bound k x hx); have z : 0≤A*x k-a k := by
        rw [←split k]
        nlinarith only [small k,mul_pos (add_pos (ap k) (lt_of_lt_of_le (ap k) (small k)))
          (sub_pos.mpr hk)]
      have den := mul_pos xx yy; apply (mul_le_mul_iff_left₀ den).mp
      field_simp [xx.ne',yy.ne']
      nlinarith only [mul_nonneg (by linarith only [hk] : 0≤2*x k-1) z,
        congrArg (fun a : ℝ => a*x k) (split k)]
  · intro k rp dom s t h X
    have sp : 0<s := sqrt_pos.mpr (ap k); have tp : 0<t := sqrt_pos.mpr rp
    have sa : s^2=a k := sq_sqrt (ap k).le; have tr : t^2=R k := sq_sqrt rp.le
    have ts : t<s := by nlinarith only [sa,tr,dom,tp,sp]
    have sum := add_pos sp tp; have hh : 0<h := div_pos sp sum
    have comp : 1-h=t/(s+t) := by dsimp only [h]; field_simp; ring
    have hc : 0<1-h := comp ▸ div_pos tp sum
    have half : 1-h≤1/2 := by rw [comp,div_le_iff₀ sum]; linarith only [ts]
    have best : C X=(s+t)^2 := by
      dsimp only [C]; rw [←add_sum_erase _ _ (mem_univ k)]; simp only [X,ite_true]
      have oth : (∑ j∈univ.erase k,a j/(if j=k then h else 1-h))=R k/(1-h) := by
        dsimp only [R]; rw [sum_div]; apply sum_congr rfl; intro j hj; simp [ne_of_mem_erase hj]
      rw [oth,comp,←sa,←tr]; dsimp only [h]; field_simp
    refine ⟨⟨?_,?_⟩,best,?_,?_⟩
    · intro j; dsimp only [X]; split_ifs <;> constructor <;> linarith only [hh,hc]
    · intro i j ne; dsimp only [X]
      split_ifs with e f f <;> first | exact (ne (e.trans f.symm)).elim | linarith only [half]
    · rw [best,equal,←split k,←sa,←tr]; nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr ts.ne)]
    · intro x hx; rw [best]; apply le_trans _ (bound k x hx); rw [←sa,←tr]
      have xx := (hx.1 k).1
      have yy := sub_pos.mpr (hx.1 k).2
      apply (mul_le_mul_iff_left₀ (mul_pos xx yy)).mp; field_simp [xx.ne',yy.ne']
      nlinarith only [sq_nonneg (s*(1-x k)-t*x k)]

end InformationTheory
