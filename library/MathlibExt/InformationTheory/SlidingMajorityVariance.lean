/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Overlapping majority windows lose precision even after local calibration.**
Slide a three-bit majority rule along an iid Bernoulli stream of bias $0<p<1$. A mean of the
output bits estimates $m=3p^2-2p^3$; the slope in $p$ is $6p(1-p)$. Outputs one or two
steps apart need not be independent. For $n\ge2$ windows, the count variance per window,
after the two boundary corrections, has leading coefficient strictly larger than $p(1-p)$
times the squared slope.
Writing $v=p(1-p)$, the exact excess is $5(1-2p)^2v^2+4v^3$, positive even for a fair coin.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.7, p. 662 (Bernoulli parameter estimation).
Proved here: the two overlap covariances, finite count variance and slope-adjusted loss.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem sliding_majority_variance (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    let E := fun f : Bool → ℝ => (1-p)*f false+p*f true
    let H := fun (a b c : Bool) => if (a && b)||(b && c)||(a && c) then (1:ℝ) else 0
    let m := 3*p^2-2*p^3; let v := p*(1-p)
    let C₁ := E fun a => E fun b => E fun c => E fun d => H a b c*H b c d
    let C₂ := E fun a => E fun b => E fun c => E fun d => E fun e => H a b c*H c d e
    let cov := fun j : ℕ => if j=0 then m*(1-m) else if j=1 then C₁-m^2 else
      if j=2 then C₂-m^2 else 0
    let V := cov 0+2*cov 1+2*cov 2
    let C₃ := E fun a => E fun b => E fun c => E fun d => E fun e => E fun f => H a b c*H d e f
    C₃=m^2 ∧ (E fun a => E fun b => E fun c => H a b c)=m ∧ cov 1=p^2+2*p^3*(1-p)-m^2 ∧
      cov 2=4*v^3 ∧ V-(6*v)^2*v=5*(1-2*p)^2*v^2+4*v^3 ∧ (6*v)^2*v<V ∧
      ∀ k : ℕ,let n := k+2
        (∑ i ∈ range n,∑ j ∈ range n,cov (Nat.dist i j))=n*V-2*cov 1-4*cov 2 := by
  intro E H m v C₁ C₂ cov V C₃
  have mean : (E fun a => E fun b => E fun c => H a b c)=m := by simp [E,H,m]; ring
  have c1 : cov 1=p^2+2*p^3*(1-p)-m^2 := by simp [cov,E,H,C₁]; ring
  have c2 : cov 2=4*v^3 := by simp [cov,E,H,C₂,v,m]; ring
  have excess : V-(6*v)^2*v=5*(1-2*p)^2*v^2+4*v^3 := by
    dsimp only [V]; rw [c1,c2]; simp [cov,m,v]; ring
  have vp : 0<v := mul_pos hp.1 (sub_pos.mpr hp.2)
  have non := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤5) (sq_nonneg (1-2*p))) (sq_nonneg v)
  have independent : C₃=m^2 := by simp [C₃,E,H,m]; ring
  refine ⟨independent,mean,c1,c2,excess,by linarith only [excess,non,pow_pos vp 3],?_⟩
  intro k n
  have side (l : ℕ) (hl : 2≤l) : (∑ j ∈ range l,cov (Nat.dist j l))=cov 1+cov 2 := by
    have pt j (hj : j∈range l) : cov (Nat.dist j l)=(if j=l-1 then cov 1 else 0)+
        (if j=l-2 then cov 2 else 0) := by
      have lt := mem_range.mp hj
      have d : Nat.dist j l=l-j := by simp [Nat.dist_eq_sub_of_le lt.le]
      rw [d]; by_cases h : j=l-1
      · rw [show l-j=1 by omega]; simp [h,show l-1≠l-2 by omega]
      · by_cases h₂ : j=l-2
        · rw [show l-j=2 by omega]; simp [h₂,show l-2≠l-1 by omega]
        · simp [cov,h,h₂,show l-j≠0 by omega,show l-j≠1 by omega,show l-j≠2 by omega]
    rw [sum_congr rfl pt,sum_add_distrib]; simp [show l-1<l by omega,show l-2<l by omega]
  change (∑ i ∈ range (k+2),∑ j ∈ range (k+2),cov (Nat.dist i j))=_
  dsimp only [n]; induction k with
  | zero => norm_num [sum_range_succ,Nat.dist,V]; ring
  | succ k ih =>
    let l := k+2
    have rev : (∑ i ∈ range l,cov (Nat.dist l i))=cov 1+cov 2 := by
      simp_rw [Nat.dist_comm l]; exact side l (by omega)
    change (∑ i ∈ range (l+1),∑ j ∈ range (l+1),cov (Nat.dist i j))=_
    rw [sum_range_succ]; simp_rw [sum_range_succ]
    rw [sum_add_distrib,side l (by omega),rev,Nat.dist_self]
    change (∑ i ∈ range (k+2),∑ j ∈ range (k+2),cov (Nat.dist i j))+_+_=_
    rw [ih]; dsimp only [V,l]; push_cast; ring

end InformationTheory
