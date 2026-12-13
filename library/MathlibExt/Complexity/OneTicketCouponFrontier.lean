/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Finset

/-- **A one-ticket coupon desk can beat two diversified desks only above one miss-rate cutoff.**
Two coupons are outstanding. Each ticket independently obtains its designated coupon with
probability $1-x$, $0<x<1$. Compare $(u,v)$ tickets with $(1,u+v-1+h)$ tickets, $u,v\ge2$
and integer $h\ge0$, by the probability of obtaining both coupons. If $h\le(u-1)(v-1)$,
the one-ticket plan always loses. Otherwise there is a unique interior cutoff: it loses
below, ties at, and wins above that miss rate. Increasing $h$ strictly lowers the cutoff
in the regime where it exists. This also orders deadlines for repeated independent rounds
by substituting the probability of missing on every round for $x$. The regression counts
actual ticket outcomes, including strict domination at the capacity boundary.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite-coordinate sampling.
The capacity threshold, single crossing and monotonic cutoffs are derived here. -/
theorem one_ticket_coupon_frontier (a b : ℕ) :
    let u := a+2; let v := b+2; let d := u+v-1
    let extra := (a+1)*(b+1)
    let gap := fun (h : ℕ) (x : ℝ) => (1-x)*(1-x^(d+h))-(1-x^u)*(1-x^v)
    (∀ h≤extra,∀ x∈Ioo (0:ℝ) 1,gap h x<0) ∧
      ∃ cut : ℕ → ℝ, (∀ h>extra,cut h∈Ioo (0:ℝ) 1 ∧ gap h (cut h)=0 ∧
        ∀ x∈Ioo (0:ℝ) 1,(gap h x<0 ↔ x<cut h) ∧ (0<gap h x ↔ cut h<x) ∧
          (gap h x=0 ↔ x=cut h)) ∧ StrictAntiOn cut (Ioi extra) := by
  classical
  intro u v d extra gap
  let S := fun (k : ℕ) (x : ℝ) => ∑ j∈range k,x^j
  let left := fun h x => x^d*S h x
  let right := fun x => x*S (a+1) x*S (b+1) x
  have geo k (x : ℝ) : (1-x)*S k x=1-x^k := by
    dsimp only [S]; linear_combination -(geom_sum_mul x k)
  have eq h (x : ℝ) : gap h x=(1-x)^2*(left h x-right x) := by
    have U := geo (a+1) x; have V := geo (b+1) x; have H := geo h x
    dsimp only [gap,left,right]
    have form : (1-x)^2*(x^d*S h x-x*S (a+1) x*S (b+1) x)=
        x^d*(1-x)*(1-x^h)-x*(1-x^(a+1))*(1-x^(b+1)) := by
      rw [←U,←V,←H]; ring
    rw [form]; dsimp only [u,v,d]; rw [show a+2+(b+2)-1=a+b+3 by omega]
    simp only [pow_add,pow_succ]; ring
  have positive k (x : ℝ) (pk : 0<k) (px : 0<x) : 0<S k x :=
    sum_pos (fun j _ => pow_pos px j) ⟨0,mem_range.mpr pk⟩
  let norm := fun (h : ℕ) x => S h x-(∑ i∈range (a+1),∑ j∈range (b+1),1/x^(d-1-i-j))
  have repr h x (px : 0<x) : gap h x=(1-x)^2*x^d*norm h x := by
    rw [eq]; dsimp only [norm,left,right]
    have scaled : x^d*(∑ i∈range (a+1),∑ j∈range (b+1),1/x^(d-1-i-j))=x*S (a+1) x*S (b+1) x := by
      dsimp only [S]; rw [mul_sum]; simp_rw [mul_sum];
      calc _ = ∑ i∈range (a+1),∑ j∈range (b+1),x^(1+i+j) := by
             apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
             have li := mem_range.mp hi; have lj := mem_range.mp hj
             have z : x^d=x^(1+i+j)*x^(d-1-i-j) := by
               rw [←pow_add]; congr 1; dsimp only [d,u,v]; omega
             field_simp [pow_ne_zero _ px.ne']; linear_combination z
           _ = _ := by simpa [pow_add,Finset.sum_mul,mul_assoc] using
                         (Finset.sum_comm (s:=range (a+1)) (t:=range (b+1))
                           (f:=fun i j : ℕ => x*(x^i*x^j)))
    linear_combination (1-x)^2*scaled
  have grow h : StrictMonoOn (norm h) (Ioi (0:ℝ)) := by
    intro x hx y hy xy
    have plus : S h x≤S h y := sum_le_sum fun i _ => pow_le_pow_left₀ hx.le xy.le _
    have less : (∑ i∈range (a+1),∑ j∈range (b+1),1/y^(d-1-i-j)) <
        ∑ i∈range (a+1),∑ j∈range (b+1),1/x^(d-1-i-j) := by
      apply sum_lt_sum_of_nonempty (by simp); intro i hi
      apply sum_lt_sum_of_nonempty (by simp); intro j hj
      have m := mem_range.mp hi; have n := mem_range.mp hj
      apply one_div_lt_one_div_of_lt (pow_pos hx _)
      apply pow_lt_pow_left₀ xy hx.le; dsimp only [d,u,v]; omega
    dsimp only [norm]; linarith only [plus,less]
  have atOne h : norm h 1=(h:ℝ)-extra := by simp [norm,S,extra]; ring
  have sign h x (box : x∈Ioo (0:ℝ) 1) :
      (gap h x<0 ↔ norm h x<0) ∧ (0<gap h x ↔ 0<norm h x) ∧ (gap h x=0 ↔ norm h x=0) := by
    rw [repr _ _ box.1]; have z := mul_pos (sq_pos_of_pos (sub_pos.mpr box.2)) (pow_pos box.1 d)
    constructor
    · constructor; · exact fun e => neg_of_mul_neg_right e z.le
      exact mul_neg_of_pos_of_neg z
    · exact ⟨mul_pos_iff_of_pos_left z,by simp [z.ne']⟩
  constructor
  · intro h le x box; apply (sign h x box).1.mpr
    have l := grow h box.1 zero_lt_one box.2; rw [atOne] at l
    linarith only [l,(show (h:ℝ)≤extra by exact_mod_cast le)]
  · have root h (gt : extra<h) : ∃ x∈Ioo (0:ℝ) 1,norm h x=0 := by
      have atTop : 0<norm h 1 := by rw [atOne]; exact sub_pos.mpr (by exact_mod_cast gt)
      let z : ℝ := 1/((h:ℝ)+2); have pz : 0<z := by dsimp only [z]; positivity
      have small : z<1 := by
        dsimp only [z]; apply (div_lt_one (by positivity)).mpr
        linarith only [show (0:ℝ)≤h by positivity]
      have lower : norm h z<0 := by
        have U : S h z≤h := by
          calc S h z ≤ ∑ _j∈range h,(1:ℝ) := sum_le_sum fun j _ => pow_le_one₀ pz.le small.le
               _ = _ := by simp
        have D : 1≤d-1-0-0 := by dsimp only [d,u,v]; omega
        have q := (pow_right_strictAnti₀ pz small).antitone D; rw [pow_one] at q
        have less := one_div_le_one_div_of_le (pow_pos pz _) q
        have inv : 1/z=(h:ℝ)+2 := by simp [z]
        let f := fun i j : ℕ => 1/z^(d-1-i-j)
        have inn : f 0 0≤∑ j∈range (b+1),f 0 j :=
          single_le_sum (fun _ _ => by dsimp [f]; positivity) (mem_range.mpr (by omega))
        have out : (∑ j∈range (b+1),f 0 j)≤∑ i∈range (a+1),∑ j∈range (b+1),f i j :=
          single_le_sum (f:=fun i => ∑ j∈range (b+1),f i j)
            (fun i _ => sum_nonneg fun j _ => by dsimp only [f]; positivity)
            (mem_range.mpr (by omega : 0<a+1))
        rw [inv] at less; dsimp only [norm]; change S h z-(∑ i∈range (a+1),∑ j∈range (b+1),f i j)<0
        change (h:ℝ)+2≤f 0 0 at less; linarith only [U,less,inn,out]
      have cont : ContinuousOn (norm h) (Icc z 1) := by
        dsimp only [norm,S]
        fun_prop (disch := intro x hx; exact pow_ne_zero _ (pz.trans_le hx.1).ne')
      obtain ⟨x,hx,e⟩ := intermediate_value_Icc small.le cont ⟨lower.le,atTop.le⟩
      exact ⟨x,⟨pz.trans_le hx.1,lt_of_le_of_ne hx.2 (by rintro rfl; linarith)⟩,e⟩
    let C := fun h => if p : extra<h then (root h p).choose else 0
    have spec h (p : extra<h) : C h∈Ioo (0:ℝ) 1 ∧ norm h (C h)=0 := by
      simpa only [C,dite_eq_left p] using (root h p).choose_spec
    refine ⟨C,?_,?_⟩
    · intro h gt; obtain ⟨box,e⟩ := spec h gt; refine ⟨box,(sign _ _ box).2.2.mpr e,?_⟩; intro x px
      obtain ⟨n,p,z⟩ := sign h x px; rw [n,p,z,←e];
      exact ⟨(grow h).lt_iff_lt px.1 box.1,(grow h).lt_iff_lt box.1 px.1,
        (grow h).injOn.eq_iff px.1 box.1⟩
    · intro h ph j pj lt; obtain ⟨x,e⟩ := spec h ph; obtain ⟨y,E⟩ := spec j pj
      apply ((grow j).lt_iff_lt y.1 x.1).mp; rw [E]
      have up {n l : ℕ} (lt : n<l) : S n (C h)<S l (C h) := by
        induction l,lt using Nat.le_induction with
        | base => dsimp only [S]; rw [sum_range_succ]; linarith only [pow_pos x.1 n]
        | succ k _ ih =>
          dsimp only [S] at ih ⊢; rw [sum_range_succ]; linarith only [ih,pow_pos x.1 k]
      have s := up lt; dsimp only [norm] at e ⊢; linarith only [s,e]

end MathlibExt.Probability
