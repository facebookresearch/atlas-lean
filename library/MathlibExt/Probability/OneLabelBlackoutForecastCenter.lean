/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# A forecast center for unknown single-label blackouts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan studies averages under a reference sampling law.
This forecast must be chosen before discovering which label is excluded and all other
probabilities renormalized.
-/

@[expose] public section
namespace MathlibExt.Probability.OneLabelBlackoutForecastCenter
open Finset

/-- **Prior-weighted squared forecast error under a named label blackout.** For
unit-sum $u$ and a probability vector $p$ with $0<p_i<1$ for every label, the
posterior is zero at $j$ and $p_i/(1-p_j)$ elsewhere. Expanding the squared
differences divided by the original $p_i$ gives the formula below. The forecast
is fixed before the blackout is named.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan considers sampling averages relative to a
reference distribution. The uncertainty set of renormalized one-label blackouts and this squared
loss are defined here. -/
noncomputable def loss {I : Type*} [Fintype I] (p u : I → ℝ) (j : I) :=
  (∑ i,(u i-p i)^2/p i)+(2*u j-p j)/(1-p j)

/-- **One threshold gives the center, radius and a least-favorable blackout law.**
For a positive probability vector on at least two labels (so that all $p_i<1$) choose $t$ with the
displayed balance of clipped odds ratios. The normalized clipped weights give a distribution on
failed labels. At the constructed forecast every failure carrying positive dual mass attains the
same worst loss. For any rival forecast the corresponding mean loss exceeds the radius by exactly
its squared displacement, proving strict minimax uniqueness.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan discusses estimation using oracle samples. This
minimax forecast and its equality conditions under a single unknown blackout are derived here. -/
theorem center {I : Type*} [Fintype I] (o : I) (p : I → ℝ) (pos : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (unit : (∑ i, p i) = 1) :
    ∃ t>0,let b := fun i ↦ max 0 (1-t*(1-p i)/p i)
      let v := 1/(∑ i,(1-p i)*b i); let g := fun i ↦ v*((1-p i)*b i)
      let x := fun i ↦ p i*(v+1/2-v*b i); let R := (∑ i,(x i-p i)^2/p i)+2*v*t
      (∑ i,(1+p i)*b i)=2 ∧ (∀ i,0<x i ∧ 0≤g i) ∧ (∑ i,x i)=1 ∧ (∑ i,g i)=1 ∧
        (∀ j,loss p x j≤R ∧ (0<g j → loss p x j=R)) ∧ ∀ u : I → ℝ,(∑ i,u i)=1 →
          (∑ j,g j*loss p u j)=R+(∑ i,(u i-x i)^2/p i) ∧ ((∀ j,loss p u j≤R) ↔ u=x) := by
  classical
  let b := fun t i ↦ max 0 (1-t*(1-p i)/p i); let m := fun t ↦ ∑ i,(1+p i)*b t i
  let U := ∑ i,p i/(1-p i); have live i := sub_pos.mpr (pos i).2
  have ub i : p i/(1-p i)≤U :=
    single_le_sum (fun i _ ↦ (div_pos (pos i).1 (live i)).le) (mem_univ i)
  have pU := (div_pos (pos o).1 (live o)).trans_le (ub o)
  have card : 1<(∑ _ : I,(1:ℝ)) := by
    calc 1 = ∑ i,p i := unit.symm
         _ < _ := sum_lt_sum (fun i _ ↦ (pos i).2.le) ⟨o,mem_univ _,(pos o).2⟩
  have lo : 2<m 0 := by
    simp only [m,b,zero_mul,zero_div,sub_zero,max_eq_right zero_le_one,mul_one,
      sum_add_distrib,unit]
    linarith only [card]
  have hi : m U=0 := by
    apply sum_eq_zero; intro i _; have z := (div_le_iff₀ (live i)).mp (ub i)
    have e : 1≤U*(1-p i)/p i := (le_div_iff₀ (pos i).1).mpr (by linarith only [z])
    dsimp only [b]; rw [max_eq_left (sub_nonpos.mpr e),mul_zero]
  have cont : Continuous m := by dsimp [m,b]; fun_prop (disch := exact (pos _).1.ne')
  obtain ⟨t,box,mass⟩ := intermediate_value_Icc' pU.le cont.continuousOn
    (show 2∈Set.Icc (m U) (m 0) by rw [hi]; exact ⟨by norm_num,lo.le⟩)
  have pt := lt_of_le_of_ne box.1 (fun e ↦ by rw [←e] at mass; linarith only [lo,mass])
  refine ⟨t,pt,?_⟩; intro B v g x R
  have bn i : 0≤B i := le_max_left ..
  have blot i : B i≤1 :=
    max_le zero_le_one (sub_le_self _ (div_nonneg (mul_pos pt (live i)).le (pos i).1.le))
  have witness : ∃ i,0<B i := by
    by_contra! all; have z i : B i=0 := le_antisymm (all i) (bn i)
    change (∑ i,(1+p i)*B i)=2 at mass; simp only [z,mul_zero,sum_const_zero] at mass
    norm_num at mass
  obtain ⟨j,pj⟩ := witness
  have nn i : 0≤(1-p i)*B i := mul_nonneg (live i).le (bn i)
  have pZ : 0<(∑ i,(1-p i)*B i) := (mul_pos (live j) pj).trans_le
    (single_le_sum (fun i _ ↦ nn i) (mem_univ j))
  have pv : 0<v := one_div_pos.mpr pZ
  have ng i : 0≤g i := mul_nonneg pv.le (nn i)
  have total : (∑ i,g i)=1 := by dsimp only [g]; rw [←mul_sum]; exact one_div_mul_cancel pZ.ne'
  have totX : (∑ i,x i)=1 := by
    have z := congrArg (fun s : ℝ ↦ v*s) mass
    change v*(∑ i,(1+p i)*B i)=v*2 at z
    have each i : 2*x i+g i+v*((1+p i)*B i)=2*v*p i+p i+2*g i := by dsimp only [g,x]; ring
    have s := sum_congr (s₁:=(univ : Finset I)) rfl (fun i _ ↦ each i)
    simp only [sum_add_distrib,←mul_sum,total,unit] at s; linarith only [s,z]
  have px i : 0<x i := mul_pos (pos i).1
    (by nlinarith only [mul_nonneg pv.le (sub_nonneg.mpr (blot i))])
  let corr := fun (u : I → ℝ) i ↦ (2*u i-p i)/(1-p i)
  have edge i : corr x i≤2*v*t := by
    apply (div_le_iff₀ (live i)).mpr; have e := le_max_right 0 (1-t*(1-p i)/p i)
    change 1-t*(1-p i)/p i≤B i at e; have z := mul_le_mul_of_nonneg_right e (pos i).1.le
    rw [sub_mul,div_mul_cancel₀ _ (pos i).1.ne'] at z; dsimp only [x]
    nlinarith only [mul_nonneg pv.le (sub_nonneg.mpr z)]
  have full i (positive : 0<g i) : corr x i=2*v*t := by
    have bpos : 0<B i := by
      by_contra! n
      have e := le_antisymm n (bn i); dsimp only [g] at positive
      rw [e,mul_zero,mul_zero] at positive; exact positive.false
    have h := (lt_max_iff.mp bpos).resolve_left (lt_irrefl _)
    dsimp only [corr,x,B]; rw [max_eq_right h.le]
    field_simp [(pos i).1.ne',(live i).ne']; ring
  have budget i : loss p x i≤R := add_le_add_right (edge i) _
  have tight i (h : 0<g i) : loss p x i=R := by
    dsimp only [loss,R]
    rw [show (2*x i-p i)/(1-p i)=2*v*t from full i h]
  have meanX : (∑ i,g i*loss p x i)=R := by
    have e i : g i*loss p x i=g i*R := by
      by_cases z : g i=0
      · rw [z,zero_mul,zero_mul]
      · rw [tight i (lt_of_le_of_ne (ng i) (Ne.symm z))]
    rw [sum_congr rfl (fun i _ ↦ e i),←sum_mul,total,one_mul]
  refine ⟨mass,fun i ↦ ⟨px i,ng i⟩,totX,total,fun i ↦ ⟨budget i,tight i⟩,?_⟩
  intro u tu
  have mean y : (∑ i,g i*loss p y i)=(∑ i,((y i-p i)^2/p i+g i*corr y i)) := by
    dsimp only [loss,corr]; simp only [mul_add,sum_add_distrib,←sum_mul,total,one_mul]
  have e i : (u i-p i)^2/p i+g i*corr u i=((x i-p i)^2/p i+g i*corr x i)+
      (u i-x i)^2/p i+(2*v-1)*(u i-x i) := by
    dsimp only [g,x,corr]; field_simp [(pos i).1.ne',(live i).ne']; ring
  have id : (∑ i,g i*loss p u i)=R+∑ i,(u i-x i)^2/p i := by
    rw [mean,sum_congr rfl (fun i _ ↦ e i),sum_add_distrib,sum_add_distrib,←mean,
      meanX,←mul_sum,sum_sub_distrib,tu,totX]; ring
  refine ⟨id,?_⟩; constructor
  · intro ok
    have le := sum_le_sum (s:=(univ : Finset I))
      (fun i _ ↦ mul_le_mul_of_nonneg_left (ok i) (ng i))
    rw [id,←sum_mul,total,one_mul] at le
    have n i (_ : i∈(univ : Finset I)) := div_nonneg (sq_nonneg (u i-x i)) (pos i).1.le
    have z := (sum_eq_zero_iff_of_nonneg n).mp (le_antisymm (by linarith only [le]) (sum_nonneg n))
    funext i; have h := (div_eq_zero_iff.mp (z i (mem_univ _))).resolve_right (pos i).1.ne'
    nlinarith only [h]
  · rintro rfl; exact budget

end MathlibExt.Probability.OneLabelBlackoutForecastCenter
