/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Flat ticket allocation against arbitrary surviving subsets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan models flat sources as uniform distributions on subsets. The
robust integer allocation and sharp event-size envelope are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.FlatTicketSurvivorMajorization
open Finset

/-- **Tickets in the first $k$ output bins of an inventory.** Bins may be sorted
by nonincreasing initial load. Keeping a fixed total number of tickets gives a new
flat source on a subset; its probability of an event is its retained count divided
by that fixed total. We compare counts to avoid rounding probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan uses uniform distributions on subsets as flat sources. The
cumulative output inventory for a ticket allocation is defined here. -/
private def cumulative (c : ℕ → ℕ) (k : ℕ) := ∑ i∈range k,c i

private theorem top (c : ℕ → ℕ) (down : Antitone c) (E : Finset ℕ) (k : ℕ) (sz : E.card = k) :
    (∑ i∈E,c i)≤cumulative c k := by
  classical
  let A := range k; have eq : (E\A).card=(A\E).card := by
    rw [card_sdiff,card_sdiff,inter_comm E A,sz]; simp [A]
  have p := sum_le_sum (s:=E\A) (fun i h ↦ down (show k ≤ i by
    have z := (mem_sdiff.mp h).2; exact Nat.le_of_not_gt (fun e ↦ z (mem_range.mpr e))))
  have q := sum_le_sum (s:=A\E)
    (fun i h ↦ down (show i ≤ k from (mem_range.mp (mem_sdiff.mp h).1).le))
  simp only [sum_const,smul_eq_mul,eq] at p q
  have a := sum_sdiff (f:=c) (inter_subset_left (s₁:=E) (s₂:=A))
  have b := sum_sdiff (f:=c) (inter_subset_right (s₁:=E) (s₂:=A))
  have U : E\(E∩A)=E\A := by ext i; simp
  have V : A\(E∩A)=A\E := by ext i; simp
  rw [U] at a; rw [V] at b; change _≤∑ i∈A,c i; omega

/-- **Balanced integer loads simultaneously minimize all post-loss event envelopes.**
There are $n$ bins and $nq+r$ initial tickets with $r<n$. Keep any $s>0$ tickets.
For each event size $k$, the maximum possible surviving count is the smaller of $s$
and the original top-$k$ total. The balanced loads $q+1$ in $r$ bins and $q$ in the
others attain the smallest envelope simultaneously at every $k$. An inventory ties
this entire robust profile exactly when its uncapped prefix matches at every rank
where the balanced prefix is below $s$; saturated ranks need no further matching.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan defines flat sources on subsets. The minimax sorted integer
allocation and its surviving-profile tie criterion are derived here. -/
theorem optimum (n q r s : ℕ) (rem : r < n) (kept : 0 < s ∧ s ≤ n * q + r) :
    let b := fun i ↦ q+(if i<r then 1 else 0)
    let legal := fun (c : ℕ → ℕ) ↦ Antitone c ∧ (∑ j ∈ range n, c j)=n*q+r
    let surv := fun (c : ℕ → ℕ) k ↦ {v : ℕ | ∃ y : ℕ → ℕ,∃ E : Finset ℕ,E⊆range n ∧ E.card=k ∧
      (∀ i<n,y i≤c i) ∧ (∑ j ∈ range n, y j)=s ∧ v=∑ i∈E,y i}
    legal b ∧ (∀ c,legal c → ∀ k≤n,IsGreatest (surv c k) (min s ((∑ j ∈ range k, c j))) ∧
      min s ((∑ j ∈ range k, b j))≤min s ((∑ j ∈ range k, c j))) ∧
      ∀ c,legal c → ((∀ k≤n,min s ((∑ j ∈ range k, c j))=min s ((∑ j ∈ range k, b j))) ↔
        ∀ k≤n,(∑ j ∈ range k, b j)<s → (∑ j ∈ range k, c j)=k*q+min k r) := by
  classical
  simp -zeta only [← cumulative.eq_def]
  intro b legal surv
  have step c k : cumulative c (k+1)=cumulative c k+c k := sum_range_succ ..
  have bal k : cumulative b k=k*q+min k r := by
    induction k with
    | zero => simp [cumulative]
    | succ k ih => rw [step,ih]; dsimp only [b]; split_ifs <;> rw [Nat.succ_mul] <;> omega
  have lb : legal b := by
    refine ⟨?_,by rw [bal,min_eq_right rem.le]⟩
    intro i j ij; dsimp only [b]; split_ifs <;> omega
  have major c (leg : legal c) k (kn : k≤n) : cumulative b k≤cumulative c k := by
    rw [bal]; by_cases h : ∀ i<k,q+1≤c i
    · have e := sum_le_sum (s:=range k) (fun i hi ↦ h i (mem_range.mp hi))
      change _≤cumulative c k at e
      simp only [sum_const,card_range,smul_eq_mul,Nat.mul_add,Nat.mul_one] at e; omega
    · push Not at h; obtain ⟨i,ik,small⟩ := h
      have e := sum_le_sum (s:=range (n-k))
        (fun j _ ↦ (leg.1 (show i≤k+j by omega)).trans (by omega : c i≤q))
      simp only [sum_const,card_range,smul_eq_mul] at e
      have total := sum_range_add c k (n-k); rw [show k+(n-k)=n by omega] at total
      change cumulative c n=cumulative c k+_ at total; rw [leg.2] at total
      have z : k*q+(n-k)*q=n*q := by rw [←Nat.add_mul]; congr 1; omega
      omega
  refine ⟨lb,?_,?_⟩
  · intro c leg k kn; refine ⟨⟨?_,?_⟩,min_le_min_left _ (major _ leg _ kn)⟩
    · let y := fun i ↦ min s (cumulative c (i+1))-min s (cumulative c i)
      have cp i : cumulative y i=min s (cumulative c i) := by
        induction i with
        | zero => simp [cumulative]
        | succ i ih => rw [step,ih]; dsimp only [y]; rw [step]; omega
      refine ⟨y,range k,range_mono kn,card_range k,?_,?_,(cp k).symm⟩
      · intro i _; dsimp only [y]; rw [step]; omega
      · rw [cp,leg.2,min_eq_left kept.2]
    · rintro _ ⟨y,E,sub,sz,load,total,rfl⟩; apply le_min
      · rw [←total]; exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ Nat.zero_le _)
      · exact (sum_le_sum (fun i hi ↦ load i (mem_range.mp (sub hi)))).trans (top _ leg.1 E k sz)
  · intro c leg; constructor
    · intro eq k kn unsat; have e := eq k kn; rw [min_eq_right unsat.le] at e
      have z := bal k; omega
    · intro eq k kn; by_cases h : cumulative b k<s
      · rw [eq k kn h,bal]
      · have z := major c leg k kn; omega

end MathlibExt.InformationTheory.FlatTicketSurvivorMajorization
