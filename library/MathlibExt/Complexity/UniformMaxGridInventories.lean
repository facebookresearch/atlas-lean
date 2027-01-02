/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real Set
open scoped BigOperators

/-- **Feasible endpoint counts for independent uniform maxima observed on a log grid.**
For $0≤j<n$ put $N_j$ uniform draws in bin $j$ with upper endpoints $e^{j+u_{ji}}$,
where $0<u_{ji}<1$ and the lower endpoint is zero. All draws are mutually independent
across and within bins; use CDF one for an empty collection. For the maximum, let $d_k$ be the
increase of its log CDF from $e^k$ to $e^{k+1}$. With $T_k$ the number of endpoints
in bins strictly above $k$, the data fit the candidate counts precisely if $d_k=T_k$
for empty bins and $T_k<d_k<T_k+N_k$ otherwise. Every fit fixes the sum of the log
offsets in bin $k$ to $d_k-T_k$; assigning their common average realizes all feasible
data. The last CDF is one, so the increments determine all grid readings.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law. The exact
ambiguity of support endpoints of independent uniform maxima on a finite logarithmic inspection
grid is proved here. -/
theorem uniform_max_grid_inventories (n : ℕ) (N : ℕ → ℕ) (d : ℕ → ℝ) :
    let F := fun (u : ℕ → ℕ → ℝ) (k : ℕ) => ∏ j∈range n,∏ i∈range (N j),
      min 1 (exp ((k:ℝ)-j-u j i))
    let T := fun k => ∑ j∈range n,if k<j then (N j:ℝ) else 0
    let valid := fun u : ℕ → ℕ → ℝ => ∀ j<n,∀ i<N j,u j i∈Set.Ioo 0 1
    let read := fun u => ∀ k<n,log (F u (k+1))-log (F u k)=d k
    let ok := ∀ k<n,if N k=0 then d k=T k else d k∈Set.Ioo (T k) (T k+N k)
    (∀ u,valid u → F u n=1 ∧ (read u ↔ ∀ k<n,(∑ i∈range (N k),u k i)=d k-T k)) ∧
      ((∃ u,valid u ∧ read u) ↔ ok) := by
  classical
  intro F T valid read ok
  let g := fun (u : ℕ → ℕ → ℝ) (k j i : ℕ) => min 0 ((k:ℝ)-j-u j i)
  have lc u k : log (F u k)=∑ j∈range n,∑ i∈range (N j),g u k j i := by
    have cell j i : min 1 (exp ((k:ℝ)-j-u j i))=exp (g u k j i) := by
      dsimp only [g]; by_cases h : 0≤(k:ℝ)-j-u j i
      · rw [min_eq_left h,min_eq_left (one_le_exp h),exp_zero]
      · rw [min_eq_right (le_of_not_ge h),min_eq_right (exp_le_one_iff.mpr (le_of_not_ge h))]
    dsimp only [F]; simp_rw [cell,←exp_sum,log_exp]
  have compute u (hu : valid u) : F u n=1 ∧
      ∀ k<n,log (F u (k+1))-log (F u k)=T k+∑ i∈range (N k),u k i := by
    constructor
    · dsimp only [F]; apply prod_eq_one; intro j hj; apply prod_eq_one; intro i hi
      have lu := (hu j (mem_range.mp hj) i (mem_range.mp hi)).2
      have h : (j:ℝ)+1≤n := by exact_mod_cast mem_range.mp hj
      rw [min_eq_left (one_le_exp (by linarith only [h,lu]))]
    · intro k hk
      have cell j (hj : j∈range n) i (hi : i∈range (N j)) :
          g u (k+1) j i-g u k j i=(if k<j then 1 else 0)+(if j=k then u k i else 0) := by
        obtain ⟨l,r⟩ := hu j (mem_range.mp hj) i (mem_range.mp hi)
        dsimp only [g]; push_cast; rcases lt_trichotomy k j with lt|rfl|gt
        · have h : (k:ℝ)+1≤j := by exact_mod_cast lt
          rw [ite_eq_left lt,ite_eq_right lt.ne',min_eq_right (by linarith),
            min_eq_right (by linarith)]; ring
        · simp only [lt_self_iff_false,ite_false,ite_true,sub_self,zero_sub,zero_add]
          rw [min_eq_left (by linarith),min_eq_right (by linarith)]; ring
        · have h : (j:ℝ)+1≤k := by exact_mod_cast gt
          rw [ite_eq_right gt.not_gt,ite_eq_right gt.ne,min_eq_left (by linarith),
            min_eq_left (by linarith)]; ring
      rw [lc,lc,←sum_sub_distrib]; dsimp only [T]; trans
        ∑ j∈range n,((if k<j then (N j:ℝ) else 0)+(if j=k then ∑ i∈range (N k),u k i else 0))
      · apply sum_congr rfl; intro j hj
        rw [←sum_sub_distrib,sum_congr rfl (cell j hj),sum_add_distrib]
        by_cases eq : j=k; · subst j; simp
        simp only [eq,ite_false,sum_const_zero,add_zero]; split_ifs <;> simp
      · rw [sum_add_distrib]; simp [hk]
  have main u (hu : valid u) : F u n=1 ∧ (read u ↔ ∀ k<n,(∑ i∈range (N k),u k i)=d k-T k) := by
    obtain ⟨endVal,v⟩ := compute u hu
    refine ⟨endVal,⟨fun h k hk => ?_,fun h k hk => ?_⟩⟩
    · linarith only [v k hk,h k hk]
    · rw [v k hk,h k hk]; ring
  refine ⟨main,⟨?_,?_⟩⟩
  · rintro ⟨u,hu,rd⟩ k hk; have eq := (main u hu).2.mp rd k hk
    by_cases h : N k=0; · simp [h] at eq ⊢; linarith only [eq]
    rw [ite_eq_right h]
    have non : (range (N k)).Nonempty := ⟨0,mem_range.mpr (Nat.pos_of_ne_zero h)⟩
    have lo := sum_pos (fun i hi => (hu k hk i (mem_range.mp hi)).1) non
    have hi := sum_lt_sum_of_nonempty non (fun i hi => (hu k hk i (mem_range.mp hi)).2)
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at hi
    constructor <;> linarith only [eq,lo,hi]
  · intro good; let u := fun (k _i : ℕ) => (d k-T k)/N k
    have hu : valid u := by
      intro k hk i hi; have ne : N k≠0 := by omega
      have h := good k hk; rw [ite_eq_right ne] at h
      have p : (0:ℝ)<N k := by exact_mod_cast Nat.pos_of_ne_zero ne
      exact ⟨div_pos (sub_pos.mpr h.1) p,(div_lt_one p).mpr (by linarith only [h.2])⟩
    refine ⟨u,hu,(main u hu).2.mpr (fun k hk => ?_)⟩
    dsimp only [u]; rw [sum_const,card_range,nsmul_eq_mul]; by_cases ne : N k=0
    · have h := good k hk; rw [ite_eq_left ne] at h; rw [ne,h]; simp
    · field_simp [show (N k:ℝ)≠0 by exact_mod_cast ne]

end MathlibExt.Probability
