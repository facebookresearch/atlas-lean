/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# All shift discrepancies from a saturated neighbor audit

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.1.1, Definition 6.2, p. 169. Vadhan defines statistical difference by testing events. Here the
comparisons are translations of one cyclic law.
-/

@[expose] public section
namespace MathlibExt.Probability.SaturatedShiftHalfArcProfile
open Finset

/-- **Absolute discrepancy under a cyclic shift.**
For masses repeated with period $N$, sum the absolute mass changes from translating by
$k$ slots, taking one full period. For probability masses this is twice the variation
distance between the source and its translate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.1.1, Definition 6.2, p. 169. Vadhan compares finite output laws by statistical difference.
Here one law is obtained from the other by rotating its positions. -/
noncomputable def leak (N : ℕ) (f : ℕ → ℝ) (k : ℕ) := ∑ i∈range N,|f (i+k)-f i|

private theorem rotate (N : ℕ) (f : ℕ → ℝ) (per : ∀ i, f (i + N) = f i) (k : ℕ) :
    (∑ i∈range N,f (i+k))=∑ i∈range N,f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := sum_range_succ' (fun i ↦ f (i+k)) N
    rw [sum_range_succ,add_comm N k,per,zero_add] at a
    rw [←ih]; have e i : f (i+(k+1))=f (i+1+k) := by congr 1; omega
    simp only [e]; linarith only [a]

private theorem triangleSum (h : ℕ) (L : ℝ) :
    (∑ k∈range (2*h), (min k (2*h-k):ℕ)*L)= (h:ℝ)^2*L := by
  rw [←sum_mul]; congr 1
  have two : 2*h=h+h := by omega
  rw [two,sum_range_add]
  have a (i : ℕ) (hi : i∈range h) : min i (h+h-i)=i := by
    have l := mem_range.mp hi; omega
  have b (i : ℕ) (hi : i∈range h) : min (h+i) (h+h-(h+i))=h-i := by have l := mem_range.mp hi; omega
  rw [sum_congr rfl (fun i hi ↦ congrArg (Nat.cast (R:=ℝ)) (a i hi)),
    sum_congr rfl (fun i hi ↦ congrArg (Nat.cast (R:=ℝ)) (b i hi))]
  rw [←sum_add_distrib]; have v (i : ℕ) (hi : i∈range h) : (i:ℝ)+(h-i:ℕ)=h := by
    exact_mod_cast Nat.add_sub_of_le (Nat.le_of_lt (mem_range.mp hi))
  rw [sum_congr rfl v]; simp; ring

/-- **Saturating a one-step discrepancy audit fixes every cyclic phase loss.**
For real weights of sum one, periodic with even period $N=2h>0$, the absolute
mass deviation from the uniform law is at most $h/2$ times the one-step discrepancy.
If equality holds, every shift $k≤N$ has discrepancy exactly $\min(k,N-k)$ times
the one-step value. Each above-average slot is a global maximum, and each below-average
slot is a global minimum. These are full absolute mass sums, without a factor of one
half. The law uniform on the first half of the circle attains the bound nontrivially.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.1.1, Definition 6.2, p. 169. Vadhan defines statistical distance by discrepancies of finite
laws. This statement propagates a saturated one-slot comparison around an even cycle. -/
theorem profile (h : ℕ) (ph : 0 < h) (f : ℕ → ℝ) (per : ∀ i, f (i + 2 * h) = f i)
    (unit : ∑ i ∈ range (2 * h), f i = 1) :
    let N := 2*h; let m := 1/(N:ℝ); let D := ∑ i∈range N,|f i-m|
    (N:ℝ)*D≤(h:ℝ)^2*leak N f 1 ∧
      ((N:ℝ)*D=(h:ℝ)^2*leak N f 1 →
        (∀ k≤N,leak N f k=(min k (N-k):ℕ)*leak N f 1) ∧
        ∀ i<N, (m≤f i → ∀ j<N,f j≤f i) ∧ (f i≤m → ∀ j<N,f i≤f j)) ∧
      (let g := fun i : ℕ ↦ if i%N<h then (h:ℝ)⁻¹ else 0
       (∑ i∈range N,g i)=1 ∧ (∑ i∈range N,|g i-m|)=1 ∧ (h:ℝ)*leak N g 1=2) := by
  intro N m D
  have pN : 0<N := by dsimp [N]; omega
  have p : 0<(N:ℝ) := by exact_mod_cast pN
  have nz := p.ne'; have hR : 0<(h:ℝ) := by exact_mod_cast ph
  have mean : (N:ℝ)*m=1 := by dsimp [m]; field_simp
  have base (k : ℕ) : leak N f k≤(k:ℝ)*leak N f 1 := by
    induction k with
    | zero => simp [leak]
    | succ k ih =>
      let g := fun i ↦ |f (i+1)-f i|
      have period i : g (i+N)=g i := by dsimp only [g]; rw [show i+N+1=i+1+N by omega,per,per]
      have rot := rotate N g period k
      have line i : |f (i+(k+1))-f i|≤g (i+k)+|f (i+k)-f i| := by
        dsimp only [g]; rw [show i+(k+1)=i+k+1 by omega]; exact abs_sub_le _ _ _
      have l := sum_le_sum (s:=range N) (fun i _ ↦ line i); rw [sum_add_distrib,rot] at l
      change leak N f (k+1)≤leak N f 1+leak N f k at l; push_cast; linarith only [l,ih]
  have mirror k (hk : k≤N) : leak N f (N-k)=leak N f k := by
    let g := fun i ↦ |f (i+(N-k))-f i|
    have period i : g (i+N)=g i := by dsimp only [g]; rw [show i+N+(N-k)=i+(N-k)+N by omega,per,per]
    have rot := rotate N g period k
    have e i : g (i+k)=|f (i+k)-f i| := by
      dsimp only [g]; rw [show i+k+(N-k)=i+N by omega,per,abs_sub_comm]
    dsimp only [leak]; change (∑ i∈range N,g i)=_; rw [←rot]; simp only [e]
  let bound := fun k : ℕ ↦ (min k (N-k):ℕ)*leak N f 1
  have up k (hk : k≤N) : leak N f k≤bound k := by
    rcases le_total k (N-k) with le|le
    · simpa only [bound,min_eq_left le] using base k
    · simpa only [bound,min_eq_right le,mirror k hk] using base (N-k)
  let B := fun i ↦ ∑ k∈range N,|f i-f (i+k)|
  have sig i : (∑ k∈range N,(f i-f (i+k)))=(N:ℝ)*(f i-m) := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]; have s := rotate N f per i
    simp_rw [add_comm _ i] at s; rw [s,unit]; linear_combination mean
  have lb i : (N:ℝ)*|f i-m|≤B i := by
    rw [←abs_of_pos p,←abs_mul,←sig]; exact abs_sum_le_sum_abs _ _
  have byPhase : (∑ i∈range N,B i)=∑ k∈range N,leak N f k := by
    dsimp only [B,leak]; rw [sum_comm]; apply sum_congr rfl; intro k _
    exact sum_congr rfl (fun i _ ↦ abs_sub_comm ..)
  have total := triangleSum h (leak N f 1); change (∑ i∈range N,bound i)=_ at total
  have lower := sum_le_sum (s:=range N) (fun i _ ↦ lb i); rw [←mul_sum,byPhase] at lower
  change (N:ℝ)*D≤_ at lower
  have upper := sum_le_sum (s:=range N) (fun k hk ↦ up k (mem_range.mp hk).le)
  refine ⟨lower.trans (upper.trans total.le),?_,?_⟩
  · intro sat
    have whole : (∑ k∈range N,leak N f k)=∑ k∈range N,bound k := by
      linarith only [sat,lower,upper,total]
    have each := (sum_eq_sum_iff_of_le (s:=range N) (fun k hk ↦ up k (mem_range.mp hk).le)).mp whole
    have a : (∑ i∈range N,(N:ℝ)*|f i-m|)=∑ i∈range N,B i := by
      rw [←mul_sum,byPhase,whole,total]; exact sat
    have b := (sum_eq_sum_iff_of_le (fun i _ ↦ lb i)).mp a
    constructor
    · intro k hk; rcases lt_or_eq_of_le hk with lt|rfl
      · exact each k (mem_range.mpr lt)
      · simp [leak,per,N]
    · intro i hi; have v := b i (mem_range.mpr hi)
      have shift (j : ℕ) (hj : j<N) : ∃ k<N,f (i+k)=f j := by
        rcases le_or_gt i j with le|lt
        · exact ⟨j-i,by omega,by rw [Nat.add_sub_of_le le]⟩
        · refine ⟨N-i+j,by omega,?_⟩; rw [show i+(N-i+j)=j+N by omega,per]
      constructor
      · intro hm j hj; obtain ⟨k,hk,jv⟩ := shift j hj
        rw [abs_of_nonneg (sub_nonneg.mpr hm),←sig] at v
        have pos u (_ : u∈range N) := le_abs_self (f i-f (i+u))
        have ksat := (sum_eq_sum_iff_of_le pos).mp v k (mem_range.mpr hk)
        rw [jv] at ksat; exact sub_nonneg.mp (abs_eq_self.mp ksat.symm)
      · intro hm j hj; obtain ⟨k,hk,jv⟩ := shift j hj
        have neg : (∑ u∈range N,-(f i-f (i+u)))=B i := by
          rw [sum_neg_distrib,sig]; rw [abs_of_nonpos (sub_nonpos.mpr hm)] at v; linarith only [v]
        have low u (_ : u∈range N) := neg_le_abs (f i-f (i+u))
        have ksat := (sum_eq_sum_iff_of_le low).mp neg k (mem_range.mpr hk)
        rw [jv] at ksat; exact sub_nonpos.mp (abs_eq_neg_self.mp ksat.symm)
  · intro g
    have two : N=h+h := by dsimp [N]; omega
    have left (i : ℕ) (hi : i∈range h) : g i=(h:ℝ)⁻¹ := by
      have l := mem_range.mp hi; have sm : i<N := by omega
      dsimp [g]; rw [Nat.mod_eq_of_lt sm,ite_eq_left l]
    have right (i : ℕ) (hi : i∈range h) : g (h+i)=0 := by
      have l := mem_range.mp hi; have sm : h+i<N := by omega
      dsimp [g]; rw [Nat.mod_eq_of_lt sm,ite_eq_right (by omega)]
    have De : m=1/(2*(h:ℝ)) := by simp [m,N]
    have m0 : 0≤m := by dsimp [m]; positivity
    have hm : (h:ℝ)⁻¹-m=m := by rw [De]; field_simp; ring
    have mass : (∑ i∈range N,g i)=1 := by
      rw [two,sum_range_add,sum_congr rfl left,sum_congr rfl right]; simp [hR.ne']
    have mags i (hi : i∈range N) : |g i-m|=m := by
      by_cases l : i<h
      · rw [left i (mem_range.mpr l),hm,abs_of_nonneg m0]
      · have t : i=h+(i-h) := by omega
        have bnd := mem_range.mp hi
        rw [t,right _ (mem_range.mpr (by omega)),zero_sub,abs_neg,abs_of_nonneg m0]
    have delta i (hi : i∈range N) : |g (i+1)-g i|=
        (if i=h-1 then (h:ℝ)⁻¹ else 0)+(if i=N-1 then (h:ℝ)⁻¹ else 0) := by
      have l := mem_range.mp hi; dsimp only [g]; rw [Nat.mod_eq_of_lt l]; by_cases last : i+1=N
      · rw [last,Nat.mod_self]; split_ifs <;> first | omega | simp [abs_of_pos (inv_pos.mpr hR)]
      · rw [Nat.mod_eq_of_lt (show i+1<N by omega)]
        split_ifs <;> first | omega | simp [abs_of_pos (inv_pos.mpr hR)]
    refine ⟨mass,?_,?_⟩
    · rw [sum_congr rfl mags,sum_const,card_range,nsmul_eq_mul,mean]
    · dsimp only [leak]; rw [sum_congr rfl delta,sum_add_distrib]
      simp [show h-1<N by omega,show N-1<N by omega]; field_simp [hR.ne']; ring

end MathlibExt.Probability.SaturatedShiftHalfArcProfile
