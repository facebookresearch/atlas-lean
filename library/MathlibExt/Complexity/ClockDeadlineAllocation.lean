/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Finset Set
open scoped BigOperators

/-- **Best allocation for independent deadline clocks with unequal rate costs.**
A finite nonempty collection has positive costs $c_i$ and a positive budget $B$.
Exposure $x_i\ge0$ makes clock $i$ finish by the deadline with probability $1-e^{-x_i}$;
clock completions are independent. The unique allocation maximizing the probability
that all clocks finish has $x_i=\log(1+s/c_i)$, where the unique positive $s$ spends
exactly $B$. No different allocation, even one spending less, attains this probability.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, introduces finite product probabilities. The
allocation that maximizes simultaneous success of independent deadline indicators is proved
here. -/
theorem clock_deadline_allocation {I : Type*} [Fintype I] [Nonempty I] (c : I → ℝ)
    (pc : ∀ i, 0 < c i) (B : ℝ) (bp : 0 < B) :
    let rate := fun (s : ℝ) i => log (1+s/c i)
    let cost := fun x : I → ℝ => ∑ i,c i*x i
    let cover := fun x : I → ℝ => ∏ i,(1-exp (-x i))
    ∃ s,0<s ∧ cost (rate s)=B ∧ (∀ t≥0,cost (rate t)=B ↔ t=s) ∧
      ∀ x,(∀ i,0≤x i) → cost x≤B → cover x≤cover (rate s) ∧
        (cover x=cover (rate s) ↔ x=rate s) := by
  classical
  intro rate cost cover
  let C := fun t => cost (rate t)
  have domain t (ht : 0≤t) i : 0<1+t/c i := by linarith only [div_nonneg ht (pc i).le]
  have mono : StrictMonoOn C (Set.Ici 0) := by
    intro u hu v hv uv; apply sum_lt_sum_of_nonempty univ_nonempty; intro i _
    have z := div_lt_div_of_pos_right uv (pc i)
    exact mul_lt_mul_of_pos_left (log_lt_log (domain _ hu _) (by linarith only [z])) (pc i)
  have cz : C 0=0 := by simp [C,cost,rate]
  let j : I := Classical.choice inferInstance
  let H := c j*(exp (B/c j)-1)
  have ph : 0<H := mul_pos (pc j) (sub_pos.mpr (one_lt_exp_iff.mpr (div_pos bp (pc _))))
  have high : B≤C H := by
    have eq : c j*rate H j=B := by
      dsimp only [rate,H]; rw [mul_div_cancel_left₀ _ (pc j).ne',add_sub_cancel,log_exp]
      field_simp [(pc j).ne']
    have non i : 0≤c i*rate H i := mul_nonneg (pc i).le
      (log_nonneg (le_add_of_nonneg_right (div_nonneg ph.le (pc i).le)))
    exact eq.ge.trans (single_le_sum (fun i _ => non i) (mem_univ j))
  have cont : ContinuousOn C (Set.Icc 0 H) := by
    apply continuousOn_finsetSum; intro i _; apply continuousOn_const.mul
    apply ContinuousOn.log (by fun_prop)
    exact fun t ht => (domain _ ht.1 i).ne'
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc ph.le cont (show B∈Set.Icc (C 0) (C H) from
    ⟨cz.trans_le bp.le,high⟩)
  have ps : 0<s := hs.1.lt_of_ne (fun h => by rw [←h,cz] at eq; linarith only [bp,eq])
  refine ⟨s,ps,eq,fun t ht => ⟨fun e => mono.injOn ht ps.le (e.trans eq.symm),fun e => e ▸ eq⟩,?_⟩
  intro x nn budget
  let y := rate s
  let A := fun z : ℝ => 1-exp (-z)
  let G := fun i => A (y i)*exp ((x i-y i)*c i/s)
  have val i : exp (-y i)=c i/(c i+s) := by
    dsimp only [y,rate]; rw [exp_neg,exp_log (domain _ ps.le _)]; field_simp [(pc i).ne']
  have pos i : 0<A (y i) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos
    (log_pos (by linarith only [div_pos ps (pc i)]))))
  have lin i : exp (-y i)=A (y i)*c i/s := by
    dsimp only [A]; rw [val]; field_simp [ps.ne',(add_pos (pc i) ps).ne']; ring
  have weak i : A (x i)≤G i := by
    have z := mul_le_mul_of_nonneg_left (add_one_le_exp (y i-x i)) (exp_pos (-y i)).le
    rw [←exp_add,show -y i+(y i-x i)= -x i by ring] at z
    have v := mul_le_mul_of_nonneg_left (add_one_le_exp ((x i-y i)*c i/s)) (pos i).le
    dsimp only [G]; apply le_trans _ v; dsimp only [A] at lin ⊢
    have e := congrArg (fun t : ℝ => (x i-y i)*t) (lin i)
    simp only [div_eq_mul_inv] at e ⊢; nlinarith only [z,e]
  have strict i (dif : x i≠y i) : A (x i)<G i := by
    have t := add_one_lt_exp (sub_ne_zero.mpr (Ne.symm dif))
    have z := mul_lt_mul_of_pos_left t (exp_pos (-y i))
    rw [←exp_add,show -y i+(y i-x i)= -x i by ring] at z
    have v := mul_le_mul_of_nonneg_left (add_one_le_exp ((x i-y i)*c i/s)) (pos i).le
    dsimp only [G]; apply lt_of_lt_of_le _ v; dsimp only [A] at lin ⊢
    have e := congrArg (fun t : ℝ => (x i-y i)*t) (lin i)
    simp only [div_eq_mul_inv] at e ⊢; nlinarith only [z,e]
  have bound : (∏ i,G i)≤cover y := by
    dsimp only [G]; rw [prod_mul_distrib,←exp_sum]
    apply mul_le_of_le_one_right (prod_nonneg (fun i _ => (pos i).le))
    apply exp_le_one_iff.mpr; rw [←sum_div]; apply div_nonpos_of_nonpos_of_nonneg _ ps.le
    simp_rw [mul_comm (_-_) (c _),mul_sub,sum_sub_distrib]; change cost x-cost y≤0
    exact sub_nonpos.mpr (budget.trans_eq eq.symm)
  have pnn i : 0≤A (x i) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (nn i)))
  refine ⟨(prod_le_prod₀ (fun i _ => pnn i) (fun i _ => weak i)).trans bound,⟨?_,fun e => e ▸ rfl⟩⟩
  intro tie; by_contra h; obtain ⟨i,ne⟩ := Function.ne_iff.mp h
  by_cases zero : ∃ j,A (x j)=0
  · obtain ⟨j,hj⟩ := zero; have zz : cover x=0 := prod_eq_zero (mem_univ j) hj
    have positive : 0<cover y := prod_pos (fun j _ => pos j); linarith only [positive,tie,zz]
  · push Not at zero
    have lt := prod_lt_prod₀ (fun i _ => (pnn i).lt_of_ne (Ne.symm (zero i))) (fun i _ => weak i)
      ⟨i,mem_univ _,strict i ne⟩
    exact (lt.trans_le bound).ne tie

end MathlibExt.Probability
