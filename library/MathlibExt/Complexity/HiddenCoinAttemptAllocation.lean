/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

private lemma discreteSupport (f : ℕ → ℝ) (d : ℕ → ℝ) (e : ∀ k, f (k + 1) = f k + d k)
    (mono : Monotone d) (k : ℕ) (l : ℝ) (hi : l ≤ d k) (lo : ∀ j < k, d j ≤ l) (m : ℕ) :
    f k+((m:ℝ)-k)*l≤f m := by
  by_cases h : k≤m
  · induction m,h using Nat.le_induction with
    | base => simp
    | succ m km ih => rw [e]; push_cast; linarith only [ih,hi.trans (mono km)]
  · have mk : m≤k := by omega
    suffices ∀ b≤k,m≤b → f b≤f m+((b:ℝ)-m)*l by linarith only [this k le_rfl mk]
    intro b hb mb; induction b,mb using Nat.le_induction with
    | base => simp
    | succ b mb ih => rw [e]; push_cast; linarith only [ih (by omega),lo b (by omega)]

/-- **One failure-path schedule is optimal at every horizon for persistent hidden-rate coins.**
Fix a finite nonempty set of arms. Each arm draws a private failure chance in $(0,1]$ once, from its
own finite known law. Arm draws are independent, and repeated trials are independent given those
chances. A schedule matters only until its first success. After $k$ failures on an arm its next
failure probability is the ratio of consecutive prior moments. Always choosing a smallest such ratio
gives a nested sequence of allocations: at every budget it minimizes the probability that all
attempts fail over all allocations of that budget. Ties need no particular ordering.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, introduces finite product laws with positive
atom masses. The common optimal first-success allocation across horizons under persistent latent
failure rates is proved here. -/
theorem hidden_coin_attempt_allocation {I J : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype J] (p x : I → J → ℝ) (pn : ∀ i j, 0 ≤ p i j) (one : ∀ i, (∑ j, p i j) = 1)
    (chance : ∀ i j, x i j ∈ Set.Ioc (0 : ℝ) 1) :
    let S := fun i (k : ℕ) => ∑ j,p i j*(x i j)^k
    let q := fun i k => S i (k+1)/S i k
    let value := fun (b : I → ℕ) => ∏ i,S i (b i)
    (∀ i,Monotone (q i)) ∧
      ∃ alloc : ℕ → I → ℕ,(∀ i,alloc 0 i=0) ∧
        (∀ t,∃ i,(∀ j,q i (alloc t i)≤q j (alloc t j)) ∧
          ∀ j,alloc (t+1) j=alloc t j+(if j=i then 1 else 0)) ∧
        ∀ t,(∑ i,alloc t i)=t ∧ ∀ b : I → ℕ,(∑ i,b i)=t → value (alloc t)≤value b := by
  classical
  intro S q value
  have pos i k : 0<S i k := by
    obtain ⟨j,_,jp⟩ := (sum_pos_iff_of_nonneg (fun j _ => pn i j)).mp (show 0<∑ j,
      p i j by rw [one]; norm_num)
    exact sum_pos' (fun j _ => mul_nonneg (pn i j) (pow_pos (chance i j).1 k).le) ⟨j,mem_univ _,
      mul_pos jp (pow_pos (chance i j).1 k)⟩
  have mono i : Monotone (q i) := monotone_nat_of_le_succ fun k => by
    apply (div_le_div_iff₀ (pos i k) (pos i (k+1))).mpr
    let w := fun j => p i j*(x i j)^k
    have moment a : (∑ j,w j*(x i j)^a)=S i (k+a) := by simp [S,w,pow_add,mul_assoc]
    have var := sum_nonneg (s := univ) (fun j _ => mul_nonneg (mul_nonneg (pn i j) (pow_pos (chance
      i j).1 k).le) (sq_nonneg (x i j-q i k)))
    have cell j : w j*(x i j-q i k)^2=w j*x i j^2-2*q i k*(w j*(x i j)^1)+q i k^2*w j := by ring
    change 0≤∑ j,w j*(x i j-q i k)^2 at var
    simp_rw [cell,sum_add_distrib,sum_sub_distrib,←mul_sum,moment] at var
    have eq : q i k*S i k=S i (k+1) := div_mul_cancel₀ _ (pos i k).ne'
    change 0≤S i (k+2)-2*q i k*S i (k+1)+q i k^2*S i k at var
    nlinarith only [mul_nonneg (pos i k).le var,congrArg (·*S i (k+1)) eq,congrArg (·^2) eq]
  choose pick best using fun a : I → ℕ => show ∃ i,∀ j,q i (a i)≤q j (a j) from by
    obtain ⟨i,_,h⟩ := exists_min_image univ (fun j => q j (a j)) univ_nonempty
    exact ⟨i,fun j => h j (mem_univ _)⟩
  let a : ℕ → I → ℕ := Nat.rec (fun _ => 0) (fun _ b j => b j+(if j=pick b then 1 else 0))
  have step t j : a (t+1) j=a t j+(if j=pick (a t) then 1 else 0) := rfl
  have increasing t i : a t i≤a (t+1) i := by rw [step]; omega
  have total t : (∑ i,a t i)=t := by
    induction t with | zero => simp [a] | succ t ih => simp [step,sum_add_distrib,ih]
  have past (t : ℕ) : ∀ (i : I) (k : ℕ),k<a t i → ∀ j : I,q i k≤q j (a t j) := by
    induction t with
    | zero => intro i k hk; change k<0 at hk; omega
    | succ t ih =>
      intro i k hk j; have compare := Nat.lt_or_ge k (a t i)
      rcases compare with old|newer
      · exact (ih i k old j).trans (mono j (increasing t j))
      · rw [step] at hk; by_cases eq : i=pick (a t)
        · rw [ite_eq_left eq] at hk; have id : k=a t i := by omega
          rw [id,eq]; exact (best (a t) j).trans (mono j (increasing t j))
        · rw [ite_eq_right eq,add_zero] at hk; omega
  refine ⟨mono,a,fun _ => rfl,fun t => ⟨_,best _,step t⟩,fun t => ⟨total t,?_⟩⟩; intro b hb
  let l := log (q (pick (a t)) (a t (pick (a t))))
  have pQ i k : 0<q i k := div_pos (pos ..) (pos ..)
  have stepLog i k : log (S i (k+1))=log (S i k)+log (q i k) := by
    rw [show log (q i k)=_ from log_div (pos i (k+1)).ne' (pos i k).ne']; ring
  have row i := discreteSupport (fun k => log (S i k)) (fun k => log (q i k)) (stepLog i)
    (fun j k jk => log_le_log (pQ ..) (mono i jk)) (a t i) l (log_le_log (pQ ..) (best _ i))
    (fun j hj => log_le_log (pQ ..) (past t i j hj _)) (b i)
  have cmp := sum_le_sum (s := univ) (fun i _ => row i)
  rw [sum_add_distrib,←sum_mul,sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum,hb,total,sub_self,
    zero_mul,add_zero] at cmp
  apply (log_le_log_iff (prod_pos fun i _ => pos ..) (prod_pos fun i _ => pos ..)).mp
  simpa only [value,log_prod (fun i _ => (pos ..).ne')] using cmp

end MathlibExt.Probability
