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
open Finset
open scoped BigOperators

/-- **Prescribed optimal restart switches determine a finite survival prefix.**
Attempts have iid positive integer durations $T$. At cutoff $k$ spend $\min(T,k+1)$ ticks
and restart on $T>k+1$, whose probability is $s_k$. The time spent in one attempt has
mean $A_k=1+\sum_{i<k}s_i$. Charge a delay $z$
after each failed attempt. Given $s_0\in(0,1)$ and strictly increasing positive switch
penalties $b_k$, there is exactly one interior survival prefix with successive policies
tying at their assigned penalties. It decreases strictly. At any penalty, the optimal
indices in the menu $0,\ldots,n$ are precisely those bracketed by their neighboring switches;
the distribution of the remaining mass beyond the last observed cutoff is not specified.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law.
Realization and inversion of an increasing sequence of optimal cutoff switches for independent
restarts is proved here. -/
theorem restart_switch_schedule (n : ℕ) (r : ℝ) (pr : r ∈ Set.Ioo (0 : ℝ) 1) (b : ℕ → ℝ)
    (pb : 0 < b 0) (inc : StrictMono b) :
    let F : ℕ → ℝ × ℝ := Nat.rec (motive := fun _ => ℝ × ℝ) ((1:ℝ),r)
      (fun k v => (v.1+v.2,v.2-v.2*(1-v.2)/(v.1+b k)))
    let S := fun k => (F k).2; let A := fun (s : ℕ → ℝ) k => 1+∑ i∈range k,s i
    let R := fun s k z => (A s k+z*s k)/(1-s k)
    let fit := fun s => s 0=r ∧ (∀ i≤n,s i∈Set.Ioo (0:ℝ) 1) ∧ ∀ i<n,R s i (b i)=R s (i+1) (b i)
    fit S ∧ (∀ i<n,S (i+1)<S i) ∧ (∀ s,fit s ↔ ∀ i≤n,s i=S i) ∧
      ∀ z : ℝ,∀ k≤n,(∀ j≤n,R S k z≤R S j z) ↔
        (∀ i,i+1=k → b i≤z) ∧ (k<n → z≤b k) := by
  intro F S A R fit
  have a0 s : A s 0=1 := by simp [A]
  have step s k : A s (k+1)=A s k+s k := by dsimp only [A]; rw [sum_range_succ]; ring
  have box k : 1≤(F k).1 ∧ S k∈Set.Ioo (0:ℝ) 1 := by
    induction k with
    | zero => exact ⟨le_rfl,pr⟩
    | succ k ih =>
      have fee := pb.trans_le (inc.monotone (Nat.zero_le k))
      have d : 0<(F k).1+b k := by linarith only [ih.1,fee]
      have lt : S k*(1-S k)/((F k).1+b k)<S k := (div_lt_iff₀ d).mpr (by
        have v : 1-S k<(F k).1+b k := by linarith only [ih.1,ih.2.1,fee]
        exact mul_lt_mul_of_pos_left v ih.2.1)
      change 1≤(F k).1+S k ∧ S k-S k*(1-S k)/((F k).1+b k)∈Set.Ioo (0:ℝ) 1
      exact ⟨by linarith only [ih.1,ih.2.1],sub_pos.mpr lt,by
        linarith only [ih.2.2,div_pos (mul_pos ih.2.1 (sub_pos.mpr ih.2.2)) d]⟩
  have area k : A S k=(F k).1 := by
    induction k with
    | zero => exact a0 _
    | succ k ih => rw [step,ih]
  have dec k : 0<S k-S (k+1) := by
    change 0<S k-(S k-S k*(1-S k)/((F k).1+b k)); rw [sub_sub_cancel]
    exact div_pos (mul_pos (box k).2.1 (sub_pos.mpr (box k).2.2))
      (by linarith only [(box k).1,pb.trans_le (inc.monotone (Nat.zero_le k))])
  have prod k : (S k-S (k+1))*(A S k+b k)=S k*(1-S k) := by
    rw [area]; change (S k-(S k-S k*(1-S k)/((F k).1+b k)))*_= _
    rw [sub_sub_cancel,div_mul_cancel₀]
    linarith only [(box k).1,pb.trans_le (inc.monotone (Nat.zero_le k))]
  have relation k z : (R S k z-R S (k+1) z)*((1-S k)*(1-S (k+1)))=(S k-S (k+1))*(z-b k) := by
    have a : R S k z*(1-S k)=A S k+z*S k := div_mul_cancel₀ _ (sub_pos.mpr (box k).2.2).ne'
    have b : R S (k+1) z*(1-S (k+1))=A S k+S k+z*S (k+1) := by
      rw [←step]; exact div_mul_cancel₀ _ (sub_pos.mpr (box (k+1)).2.2).ne'
    linear_combination (1-S (k+1))*a-(1-S k)*b+prod k
  have next k z : (R S k z≤R S (k+1) z ↔ z≤b k) ∧ (R S (k+1) z≤R S k z ↔ b k≤z) := by
    have d := mul_pos (sub_pos.mpr (box k).2.2) (sub_pos.mpr (box (k+1)).2.2)
    have eq := relation k z
    have cmp : R S k z-R S (k+1) z=(S k-S (k+1))*(z-b k)/((1-S k)*(1-S (k+1))) :=
      (eq_div_iff d.ne').mpr eq
    let v := (S k-S (k+1))/((1-S k)*(1-S (k+1)))
    have pv : 0<v := div_pos (dec k) d
    have cmp' : R S k z-R S (k+1) z=v*(z-b k) := by rw [cmp]; dsimp only [v]; ring
    constructor
    · rw [←sub_nonpos,cmp',←mul_zero v, mul_le_mul_iff_right₀ pv,sub_nonpos]
    · rw [←sub_nonneg,cmp',←mul_zero v, mul_le_mul_iff_right₀ pv,sub_nonneg]
  have works : fit S := ⟨rfl,fun i _ => (box i).2,fun i _ => le_antisymm
    ((next i (b i)).1.mpr le_rfl) ((next i (b i)).2.mpr le_rfl)⟩
  refine ⟨works,fun k _ => sub_pos.mp (dec k),fun s => ⟨?_,?_⟩,fun z k hk => ⟨?_,?_⟩⟩
  · intro ok i; induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi; cases i with
      | zero => exact ok.1
      | succ j =>
        have same := ih j (by omega) (by omega)
        have a : A s j=A S j := by
          dsimp only [A]; congr 1; apply sum_congr rfl; intro k hk
          have v := mem_range.mp hk; exact ih k (by omega) (by omega)
        have v := ok.2.2 j (by omega); dsimp only [R] at v; rw [step,same,a] at v
        have z := (div_eq_div_iff (sub_pos.mpr (box j).2.2).ne'
          (sub_pos.mpr (ok.2.1 _ hi).2).ne').mp v
        have non : 0<A S j+b j := by
          rw [area]; linarith only [(box j).1,pb.trans_le (inc.monotone (Nat.zero_le j))]
        apply mul_right_cancel₀ non.ne'; linear_combination -z+prod j
  · intro eq; have same k (hk : k≤n) : A s k=A S k := by
      dsimp only [A]; congr 1
      exact sum_congr rfl (fun i hi => eq i ((mem_range.mp hi).trans_le hk).le)
    refine ⟨eq 0 (Nat.zero_le n),fun i hi => eq i hi ▸ works.2.1 i hi,fun i hi => ?_⟩
    dsimp only [R]; rw [same i hi.le,same (i+1) (by omega),eq i hi.le,eq (i+1) (by omega)]
    exact works.2.2 i hi
  · intro best; refine ⟨?_,fun lt => (next k z).1.mp (best (k+1) (by omega))⟩
    rintro i rfl; exact (next i z).2.mp (best i (by omega))
  · rintro ⟨left,right⟩ j hj; rcases le_total j k with jk|kj
    · have path (v : ℕ) (jv : j≤v) : (∀ i, j ≤ i → i < v → b i ≤ z) → R S v z≤R S j z := by
        induction v,jv using Nat.le_induction with
        | base => exact fun _ => le_rfl
        | succ v hv ih =>
          intro all; exact ((next v z).2.mpr (all v hv (by omega))).trans
            (ih (fun i ji iv => all i ji (by omega)))
      apply path k jk; intro i _ ik; have kn : k-1+1=k := by omega
      exact (inc.monotone (by omega : i≤k-1)).trans (left (k-1) kn)
    · have path (v : ℕ) (kv : k≤v) : (∀ i, k ≤ i → i < v → z ≤ b i) → R S k z≤R S v z := by
        induction v,kv using Nat.le_induction with
        | base => exact fun _ => le_rfl
        | succ v hv ih =>
          intro all; exact (ih (fun i ki iv => all i ki (by omega))).trans
            ((next v z).1.mpr (all v hv (by omega)))
      exact path j kj (fun i ki ij => (right (by omega)).trans (inc.monotone ki))

end MathlibExt.Probability
