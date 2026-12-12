/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Lag-one sum-digit covariance detects a fair input in stationary binary addition.**
Add two independent binary streams with iid digits of biases $p,q\in(0,1)$, from low
to high significance. Equal input bits set the outgoing carry to their common value
and emit the incoming carry; differing inputs preserve the carry and emit its opposite.
With an initial carry independent of the two streams jointly and of stationary bias
$r=pq/(pq+(1-p)(1-q))$ and disagreement chance
$d=p(1-q)+(1-p)q$, adjacent output digits have covariance $-d(1-2d)r(1-r)$.
Zero covariance already implies uniform probabilities of every finite output word;
both properties are equivalent to one of the two input streams being fair.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, describes independently biased bits. The
stationary carry calculation, adjacent sum-digit criterion and full word law for binary addition
are proved here. -/
theorem stationary_sum_bit_covariance (p q : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    let a := p*q
    let b := (1-p)*(1-q)
    let d := p*(1-q)+(1-p)*q
    let r := a/(a+b)
    let W := fun l : List Bool => l.foldr (fun x (f : Bool → ℝ) c =>
      if x=c then a*f true+b*f false else d*f c) (fun _ => 1)
    let L := fun l => (1-r)*W l false+r*W l true
    let cov := L [true,true]-(L [true])^2
    (1-r)*a+r*(a+d)=r ∧ cov= -d*(1-2*d)*r*(1-r) ∧
      (cov=0 ↔ p=1/2 ∨ q=1/2) ∧ (cov=0 ↔ ∀ l : List Bool,L l=(1/2:ℝ)^l.length) := by
  intro a b d r W L cov
  have pa : 0<a := mul_pos hp.1 hq.1
  have pb : 0<b := mul_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2)
  have pd : 0<d := add_pos (mul_pos hp.1 (sub_pos.mpr hq.2)) (mul_pos (sub_pos.mpr hp.2) hq.1)
  have total : a+b+d=1 := by dsimp only [a,b,d]; ring
  have pr : 0<r := div_pos pa (add_pos pa pb)
  have rr : r<1 := (div_lt_one (add_pos pa pb)).mpr (by linarith only [pb])
  have eq : r*(a+b)=a := div_mul_cancel₀ _ (add_pos pa pb).ne'
  have swap : a=r*(1-d) := by rw [←show a+b=1-d by linarith only [total],eq]
  have unit : b=1-d-a := by linarith only [total]
  have stationary : (1-r)*a+r*(a+d)=r := by nlinarith only [swap]
  have formula : cov= -d*(1-2*d)*r*(1-r) := by
    dsimp only [cov,L,W,List.foldr]; norm_num; rw [unit,swap]; ring
  have dd : 1-2*d=(1-2*p)*(1-2*q) := by dsimp only [d]; ring
  have iff' : cov=0 ↔ p=1/2 ∨ q=1/2 := by
    rw [formula,dd]; constructor
    · intro z; have z1 := (mul_eq_zero.mp z).resolve_right (sub_pos.mpr rr).ne'
      have z2 := (mul_eq_zero.mp z1).resolve_right pr.ne'
      rcases mul_eq_zero.mp ((mul_eq_zero.mp z2).resolve_left (neg_ne_zero.mpr pd.ne')) with x|x
      · left; linarith only [x]
      · right; linarith only [x]
    · rintro (z|z) <;> rw [z] <;> ring
  refine ⟨stationary,formula,iff',⟨?_,?_⟩⟩
  · intro z; have fair := iff'.mp z
    have half : d=1/2 := by rcases fair with e|e <;> rw [e] at dd <;> linarith only [dd]
    have all l (c : Bool) : W l c=(1/2:ℝ)^l.length := by
      induction l generalizing c with
      | nil => simp [W]
      | cons x l ih =>
        change (if x=c then a*W l true+b*W l false else d*W l c)=_
        simp only [ih,List.length_cons,pow_succ]; split_ifs
        · rw [←add_mul,show a+b=1/2 by linarith only [total,half]]; ring
        · rw [half]; ring
    intro l; dsimp only [L]; rw [all,all]; ring
  · intro all; dsimp only [cov]; rw [all,all]; norm_num

end MathlibExt.Probability
