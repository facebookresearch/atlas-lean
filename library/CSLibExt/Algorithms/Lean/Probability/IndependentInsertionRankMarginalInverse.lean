/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic

/-! # Recovering independent insertion ranks from tagged final positions -/

@[expose] public section
namespace InsertLaw
open Finset

/-- **A prefix reading is the probability that the named tag finishes before a cut.**
Start with an empty list. Arrival $s$ chooses among ranks zero through $s$ with its
own fresh law. When the insertion rank is below the cut, an older tag ends below the
cut if and only if it was below the preceding cut. A tag not yet present contributes zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives finite independent
random steps. The rank observation is local. Defined here. -/
def below (w : (s : Nat) → Fin (s + 1) → ℚ) : Nat → Nat → Nat → ℚ
  | 0,_,_ => 0
  | s+1,i,k => if i=s then ∑ j ∈ Finset.univ.filter (fun j : Fin (s+1) => j.val<k),w s j
    else ∑ j : Fin (s+1),w s j*below w s i (if j.val<k then k-1 else k)

/-- **The one-tag marginal laws at the terminal time identify every independent insertion law.**
Each insertion rank distribution is nonnegative and normalized. Only the probability
of each named tag falling before each cut is given; there is no joint permutation
sample or intermediate snapshot. Deterministic insertions and gaps in the support
are allowed. Rates beyond the observation horizon are not identified.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives finite random paths. The
insertion-marginal inverse is local. Proved here. -/
theorem identify (w v : (s : Nat) → Fin (s + 1) → ℚ) (n : Nat)
    (pw : ∀ s < n, ∀ i, 0 ≤ w s i) (nw : ∀ s < n, ∑ i, w s i = 1)
    (nv : ∀ s < n, ∑ i, v s i = 1) :
    (∀ i<n,∀ k,below w n i k=below v n i k) ↔ ∀ s<n,w s=v s := by
  have older p x s i k (ne : i≠s) (eq : below p s i=x) (norm : ∑ j,p s j=1) :
      let F := ∑ j ∈ univ.filter (fun j : Fin (s+1) => j.val<k),p s j
      below p (s+1) i k=F*x (k-1)+(1-F)*x k := by
    intro F; rw [below,ite_eq_right ne]; simp only [eq]
    have H j : p s j*x (if j.val<k then k-1 else k)=
        if j.val<k then p s j*x (k-1) else p s j*x k := by split_ifs <;> rfl
    simp_rw [H]; rw [sum_ite,←sum_mul,←sum_mul]; change F*_+_*_=F*_+_ * _
    have total := sum_filter_add_sum_filter_not univ (fun j : Fin (s+1) => j.val<k) (p s)
    rw [norm] at total; dsimp only [F]; linear_combination (x k)*total
  induction n with
  | zero => simp
  | succ n ih =>
    let F := fun k => ∑ j ∈ univ.filter (fun j : Fin (n+1) => j.val<k),w n j
    have diff (p : Fin (n+1) → ℚ) (a : Fin (n+1)) :
        (∑ j ∈ univ.filter (fun j : Fin (n+1) => j.val<a.val+1),p j)=
          (∑ j ∈ univ.filter (fun j : Fin (n+1) => j.val<a.val),p j)+(p a : ℚ) := by
      have sets : univ.filter (fun j : Fin (n+1) => j.val<a.val+1)=
          insert a (univ.filter (fun j : Fin (n+1) => j.val<a.val)) := by
        ext j; simp; omega
      rw [sets,sum_insert (by simp)]; ring
    constructor
    · intro obs
      have recent k := obs n (by omega) k; simp only [below,ite_true] at recent
      have rates : w n=v n := by
        funext a; have u := recent (a.val+1); rw [diff,diff] at u; linarith [recent a.val]
      have mono (k : Nat) : F k≤F (k+1) := sum_le_sum_of_subset_of_nonneg
        (fun j m => mem_filter.mpr ⟨mem_univ _,by have := (mem_filter.mp m).2; omega⟩)
        (fun j _ _ => pw n (by omega) j)
      have cap (k : Nat) : F k≤1 := by
        rw [←nw n (by omega)]; exact sum_le_sum_of_subset_of_nonneg (filter_subset ..)
          (fun j _ _ => pw n (by omega) j)
      have restore i (lt : i<n) : ∀ k,below w n i k=below v n i k := by
        have eq k := obs i (by omega) k
        simp_rw [older w _ n i _ lt.ne rfl (nw n (by omega)),
          older v _ n i _ lt.ne rfl (nv n (by omega)),←rates] at eq
        change ∀ k,F k*below w n i (k-1)+(1-F k)*below w n i k=
          F k*below v n i (k-1)+(1-F k)*below v n i k at eq
        intro k; induction k with
        | zero => simpa [F] using eq 0
        | succ k ih' =>
          by_cases one : F (k+1)=1
          · have next : F (k+1+1)=1 := le_antisymm (cap _) (one ▸ mono (k+1))
            have h := eq (k+1+1); simpa only [next,one_mul,sub_self,zero_mul,add_zero,
              Nat.add_sub_cancel] using h
          · have h := eq (k+1); simp only [Nat.add_sub_cancel,ih',add_right_inj] at h
            exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm one)) h
      have prev := (ih (fun s h => pw s (by omega)) (fun s h => nw s (by omega))
        (fun s h => nv s (by omega))).1 restore
      intro s sn; by_cases e : s=n; · subst s; exact rates
      exact prev s (by omega)
    · intro rates i ilt k; have last := rates n (by omega)
      by_cases ie : i=n
      · subst i; simp [below,last]
      · have prev := (ih (fun s h => pw s (by omega)) (fun s h => nw s (by omega))
          (fun s h => nv s (by omega))).2 (fun s h => rates s (by omega)) i (by omega)
        simp [below,ie,last,prev]

end InsertLaw
