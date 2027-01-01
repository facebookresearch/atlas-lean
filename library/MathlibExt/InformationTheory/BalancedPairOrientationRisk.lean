/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Orienting matched contrasts when treatment signs must balance across pairs.**
Suppose the two choices in each matched pair have opposite signed deviations, of known
magnitude. There are at least two pairs, and each assignment sign has mean zero. Across
pairs the assignment signs have unit second moment, common off-diagonal
second moment and zero total. Thus each second-moment row sums to zero. The best orientation
of the pairs puts deviations of one sign together. Compared with that design, any other
orientation increases the variance of the total by four times the product of its positive
and negative magnitude sums divided by the number of pairs minus one. Exactly the
orientations without a mixture of positive and negative deviations attain the bound.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.51, p. 186 (sampling subject to finite-population balance).
Proved here: the orientation penalty for globally balanced pair assignment.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem balanced_pair_orientation_risk {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) (k : ℝ) (hn : 1 < Fintype.card I)
    (row : ∀ i : I, (∑ j : I, if i = j then (1:ℝ) else k) = 0) :
    let N : ℝ := Fintype.card I
    let V := fun (x : I → ℝ) => ∑ i,∑ j,(if i=j then 1 else k)*(x i*x j)
    k= -1/(N-1) ∧ ∀ (b : I → Bool),let P := ∑ i,if b i then d i else 0
      let Q := ∑ i,if b i then 0 else d i; let x := fun i => if b i then d i else -d i
      V d=(N*(∑ i,(d i)^2)-(P+Q)^2)/(N-1) ∧ V x-V d=4*P*Q/(N-1) ∧
        V d≤V x ∧ (V x=V d ↔ (∀ i,0<d i → b i=true) ∨ (∀ i,0<d i → b i=false)) := by
  classical
  intro N V; have np : 0<N-1 := by dsimp only [N]; exact sub_pos.mpr (by exact_mod_cast hn)
  have ne : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let i := Classical.choice ne
  have one j : (if i=j then (1:ℝ) else k)=k+(if j=i then 1-k else 0) := by
    by_cases e : j=i <;> simp [e,Ne.symm]
  have e := row i; simp_rw [one,sum_add_distrib] at e; simp only [sum_const,card_univ,
    nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true] at e
  have kval : k= -1/(N-1) := by
    apply (eq_div_iff np.ne').mpr; change N*k+(1-k)=0 at e; linarith only [e]
  have val x : V x=(N*(∑ i,(x i)^2)-(∑ i,x i)^2)/(N-1) := by
    have r i j : (if i=j then 1 else k)*(x i*x j)=k*(x i*x j)+
        (if j=i then (1-k)*(x i)^2 else 0) := by by_cases h : j=i <;> simp [h,Ne.symm]; ring
    dsimp only [V]; simp_rw [r,sum_add_distrib]; simp only [sum_ite_eq',mem_univ,ite_true,←mul_sum,
      ←sum_mul]; rw [kval]; field_simp [np.ne']; ring
  refine ⟨kval,?_⟩; intro b P Q x
  have total : P+Q=∑ i,d i := by dsimp only [P,Q]; rw [←sum_add_distrib]; apply sum_congr rfl
                                 intro j _; cases b j <;> simp
  have signed : P-Q=∑ i,x i := by dsimp only [P,Q,x]; rw [←sum_sub_distrib]; apply sum_congr rfl
                                  intro j _; cases b j <;> simp
  have sq j : (x j)^2=(d j)^2 := by cases h : b j <;> simp [x,h]
  have pp j : 0≤(if b j then d j else 0) := by split <;> simp [hd]
  have qq j : 0≤(if b j then 0 else d j) := by split <;> simp [hd]
  have pn : 0≤P := sum_nonneg (fun j _ => pp j); have qn : 0≤Q := sum_nonneg (fun j _ => qq j)
  have gap : V x-V d=4*P*Q/(N-1) := by
    rw [val x,val d,←total,←signed]; simp_rw [sq]; ring
  have zp : P=0 ↔ ∀ i,0<d i → b i=false := by
    dsimp only [P]; rw [sum_eq_zero_iff_of_nonneg (fun j _ => pp j)]; constructor
    · intro h j pos; have l := h j (mem_univ j); cases eq : b j <;> simp_all
    · intro h j _; rcases (hd j).eq_or_lt with z|p
      · rw [←z]; simp
      · simp [h j p]
  have zq : Q=0 ↔ ∀ i,0<d i → b i=true := by
    dsimp only [Q]; rw [sum_eq_zero_iff_of_nonneg (fun j _ => qq j)]; constructor
    · intro h j pos; have l := h j (mem_univ j); cases eq : b j <;> simp_all
    · intro h j _; rcases (hd j).eq_or_lt with z|p
      · rw [←z]; simp
      · simp [h j p]
  have diff : 0≤4*P*Q/(N-1) := by positivity
  refine ⟨by rw [val,total],gap,sub_nonneg.mp (gap ▸ diff),?_⟩
  rw [←sub_eq_zero,gap,div_eq_zero_iff,mul_eq_zero,mul_eq_zero]; simp [np.ne',zp,zq,or_comm]

end InformationTheory
