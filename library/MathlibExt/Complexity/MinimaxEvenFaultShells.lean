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

@[expose] public section
namespace MathlibExt.Probability
open Finset

/-- **Neighboring imbalance shells are optimal for detecting either two or four sign faults.**
On $n=2m$ sites choose a uniformly relabelled parity probe. Its squared sign imbalance
has the form $z=(2j)^2$, $0\le j\le m$. An independent fair choice between a probe and its
complement makes every singleton neutral without affecting even faults. The adversary
chooses two or four flipped sites without seeing the random probe. Minimize the larger
expected parity sign, equivalently maximize the smaller detection probability. Write
$a=(2k)^2\le n-2<b=(2k+2)^2$ with
$k\ge1$. Every optimal size lottery is supported on these two shells with mean squared imbalance
$a+t(b-a)$, where $t=D/(D+E)$, $D=(n^2-a)(n-2-a)$ and $E=(n^2-b)(b-n+2)$.
The two-shell lottery attains the bound; a pure shell suffices exactly when $a=n-2$.
The displayed pair and quartet signs use their common positive denominator
$n(n-1)(n-2)(n-3)$ as scale. The regression counts fault detections for real probe subsets.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, relates Boolean noise stability to its Fourier
levels. The finite-shell minimax probe and its equality cases are derived here. -/
theorem minimax_even_fault_shells {I : Type*} [Fintype I] (m k : ℕ) (pk : 1 ≤ k)
    (w : I → ℝ) (pw : ∀ i, 0 < w i) (mass : (∑ i, w i) = 1) (d : I → ℕ) (room : ∀ i, d i ≤ m) :
    let n : ℝ := 2*m
    let sq := fun j : ℕ => (2*(j:ℝ))^2
    let a := sq k; let b := sq (k+1); let z := fun i => sq (d i)
    let P := fun u : ℝ => (n-2)*(n-3)*(u-n)
    let Q := fun u : ℝ => u^2-(6*n-8)*u+3*n*(n-2)
    let D := (n^2-a)*(n-2-a); let E := (n^2-b)*(b-(n-2)); let t := D/(D+E)
    let y := (1-t)*a+t*b; let v := P y
    a≤n-2 → n-2<b → t∈Set.Ico (0:ℝ) 1 ∧ k+1≤m ∧ (t=0 ↔ a=n-2) ∧
      (1-t)*P a+t*P b=v ∧ (1-t)*Q a+t*Q b=v ∧
      (∀ i,z i≤n^2) ∧ v≤max (∑ i,w i*P (z i)) (∑ i,w i*Q (z i)) ∧
      (max (∑ i,w i*P (z i)) (∑ i,w i*Q (z i))=v ↔
        (∑ i,w i*z i)=y ∧ ∀ i,d i=k ∨ d i=k+1) := by
  intro n sq a b z P Q D E t y v lo hi
  have K : 1≤(k:ℝ) := by exact_mod_cast pk
  have rise {i j : ℕ} (h : i<j) : sq i<sq j := by
    apply pow_lt_pow_left₀ (by exact_mod_cast (show 2*i<2*j by omega)) (by positivity) (by decide)
  have ab : a<b := rise (Nat.lt_succ_self k)
  have nr : 2*((k:ℝ)+1)<n := by
    dsimp only [a,sq] at lo
    nlinarith only [lo,K,mul_nonneg (sub_nonneg.mpr K) (show 0≤(k:ℝ) by positivity)]
  have km : k+1≤m := by dsimp only [n] at nr; exact_mod_cast (show (k:ℝ)+1≤m by linarith only [nr])
  have bn : b<n^2 := by apply pow_lt_pow_left₀ _ (by positivity) (by decide); simpa using nr
  have d0 : 0≤D := mul_nonneg (sub_pos.mpr (ab.trans bn)).le (sub_nonneg.mpr lo)
  have ep : 0<E := mul_pos (sub_pos.mpr bn) (sub_pos.mpr hi)
  have total := add_pos_of_nonneg_of_pos d0 ep
  have fit : t*(D+E)=D := div_mul_cancel₀ _ total.ne'
  have rate : t∈Set.Ico (0:ℝ) 1 := ⟨div_nonneg d0 total.le,(div_lt_one total).mpr (by linarith)⟩
  have left : t=0 ↔ a=n-2 := by
    change D/(D+E)=0 ↔ _; rw [div_eq_zero_iff]; simp only [total.ne',or_false]
    dsimp only [D]; rw [mul_eq_zero]; simp only [sub_ne_zero.mpr (ab.trans bn).ne',false_or]
    constructor <;> intro l <;> linarith only [l]
  have pa : (1-t)*P a+t*P b=v := by dsimp only [P,v,y]; ring
  have fa : Q a-P a=D := by dsimp only [P,Q,D]; ring
  have fb : Q b-P b= -E := by dsimp only [P,Q,E]; ring
  have qb : (1-t)*Q a+t*Q b=v := by linear_combination pa+(1-t)*fa+t*fb-fit
  let c := a+b-(6*n-8); let u := (n-2)*(n-3)
  have slope : c<0 := by
    dsimp only [c,a,b,sq] at lo ⊢; push_cast at *
    nlinarith only [lo,K,mul_nonneg (sub_nonneg.mpr K) (show 0≤(k:ℝ) by positivity)]
  have plus : 0<u := mul_pos (by linarith only [nr,K]) (by linarith only [nr,K])
  let av := fun f : ℝ → ℝ => ∑ i,w i*f (z i)
  let mid := ∑ i,w i*z i; let loss := fun x : ℝ => (x-a)*(x-b)
  have positive i : 0≤loss (z i) := by
    rcases le_or_gt (d i) k with l|r
    · have e : z i≤a := by
        rcases l.eq_or_lt with eq|lt; · exact le_of_eq (congrArg sq eq)
        exact (rise lt).le
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr e) (sub_nonpos.mpr (e.trans ab.le))
    · have e : b≤z i := by
        rcases (Nat.succ_le_of_lt r).eq_or_lt with eq|lt; · exact le_of_eq (congrArg sq eq)
        exact (rise lt).le
      exact mul_nonneg (sub_nonneg.mpr (ab.le.trans e)) (sub_nonneg.mpr e)
  have rem : 0≤av loss := sum_nonneg fun i _ => mul_nonneg (pw i).le (positive i)
  have A : av P=v+u*(mid-y) := by
    calc av P = ∑ i,(w i*(v-u*y)+u*(w i*z i)) := by
           apply sum_congr rfl; intro i _; dsimp only [P,v,u]; ring
         _ = _ := by rw [sum_add_distrib,←sum_mul,←mul_sum,mass,one_mul]; dsimp only [mid]; ring
  have H (x : ℝ) : Q x=v+c*(x-y)+loss x := by
    dsimp only [Q,c,loss,y] at qb ⊢; linear_combination qb
  have B : av Q=v+c*(mid-y)+av loss := by
    calc av Q = ∑ i,(w i*(v-c*y)+c*(w i*z i)+w i*loss (z i)) := by
           apply sum_congr rfl; intro i _; rw [H]; ring
         _ = _ := by
           rw [sum_add_distrib,sum_add_distrib,←sum_mul,←mul_sum,mass,one_mul]
           dsimp only [mid,av]; ring
  have zero : av loss=0 ↔ ∀ i,d i=k ∨ d i=k+1 := by
    constructor
    · intro e i
      have zeroSum := sum_eq_zero_iff_of_nonneg
        (fun j (_ : j∈univ) => mul_nonneg (pw j).le (positive j))
      have eq := zeroSum.mp e i (mem_univ i)
      have or := mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (pw i).ne')
      have inj {i j : ℕ} (e : sq i=sq j) : i=j := by
        rcases lt_trichotomy i j with l|l|l; · exact False.elim ((rise l).ne e)
        · exact l
        · exact False.elim ((rise l).ne e.symm)
      exact or.imp (fun l => inj (sub_eq_zero.mp l)) (fun l => inj (sub_eq_zero.mp l))
    · intro h; apply sum_eq_zero; intro i _; rcases h i with l|l <;> simp [loss,z,a,b,l]
  refine ⟨rate,km,left,pa,qb,?_,?_,?_⟩
  · intro i; apply pow_le_pow_left₀ (by positivity) _; dsimp only [n]
    exact_mod_cast (show 2*d i≤2*m by have := room i; omega)
  · change v≤max (av P) (av Q); rw [A,B]; rcases le_total y mid with l|l
    · exact (by nlinarith only [mul_nonneg plus.le (sub_nonneg.mpr l)] : v≤_).trans
        (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      nlinarith only [mul_nonneg_of_nonpos_of_nonpos slope.le (sub_nonpos.mpr l),rem]
  · change max (av P) (av Q)=v ↔ _; rw [←zero,A,B]; constructor
    · intro e; have p := (le_max_left _ _).trans e.le; have q := (le_max_right _ _).trans e.le
      have m0 : mid=y := by
        rcases lt_trichotomy mid y with h|h|h
        · nlinarith only [mul_pos_of_neg_of_neg slope (sub_neg.mpr h),rem,q]
        · exact h
        · nlinarith only [mul_pos plus (sub_pos.mpr h),p]
      exact ⟨m0,by rw [m0,sub_self,mul_zero,add_zero] at q; linarith only [q,rem]⟩
    · rintro ⟨eq,l⟩; change mid=y at eq; simp [eq,l]

end MathlibExt.Probability
