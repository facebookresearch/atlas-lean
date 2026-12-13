/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

private def pairBin (p q : ℕ → ℤ) (k : ℕ) := ∑ i ∈ range (k+1), p i * q (k-i)

private theorem turnBin (p q : ℕ → ℤ) (k : ℕ) : pairBin p q k = pairBin q p k := by
  unfold pairBin
  rw [←sum_range_reflect (fun i => q i*p (k-i)) (k+1)]
  apply sum_congr rfl; intro i hi; have ik := mem_range_succ_iff.mp hi
  simp only [Nat.add_one_sub_one,Nat.sub_sub_self ik,mul_comm]

private theorem edgeBin (p q : ℕ → ℤ) (a b : ℕ)
    (pa : ∀ i < a, p i = 0) (qb : ∀ j < b, q j = 0) :
    (∀ k<a+b,pairBin p q k=0) ∧ pairBin p q (a+b)=p a*q b := by
  constructor
  · intro k hk; apply sum_eq_zero; intro i hi; have ik := mem_range_succ_iff.mp hi
    by_cases left : i<a
    · rw [pa i left,zero_mul]
    · rw [qb _ (by omega),mul_zero]
  · dsimp only [pairBin]; rw [sum_eq_single a];
    · congr 2; omega
    · intro j hj ne; have jle := mem_range_succ_iff.mp hj
      rcases lt_or_gt_of_ne ne with lt|gt
      · rw [pa _ lt,zero_mul]
      · rw [qb _ (by omega),mul_zero]
    · intro no; exact False.elim (no (mem_range_succ_iff.mpr (by omega)))

/-- **The first long trip that separates folded address inventories has an exact location.**
Two ticket inventories on integer sites $0,\ldots,N$ have identical folded counts: at
each site the count plus its mirror count agrees. Draw two tickets independently and
record their absolute separation. For a positive gap $N-k$, $B_k$ below counts pairs
in increasing order; counting both directions doubles it. The folded survey also fixes
the common total ticket count, so counts and probabilities give the same comparisons.
Suppose the rival first differs from the direct inventory at site $r$ and from its
reflection at $s$, where $0<r<s$ and $r+s<N$. Reading from the longest trip down, every
bin before $r+s$ agrees. At $r+s$ the difference is the product of the two first
mismatches, so that bin separates them. This delay can actually occur with every site
occupied: for any $0<r<s$ and $2s<N$, two positive inventories have precisely this
first separating bin. In the general comparison the proof does not use nonnegative ticket
counts, $0<r$, or $r<s$; these specify physical inventories and distinct interior sites.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies the independent ticket draws. The first
separating distance and the fully occupied examples are proved here. -/
theorem folded_trip_first_separation :
    let bin := fun N (p : ℕ → ℤ) k => ∑ i∈range (k+1),p i*p (N-(k-i))
    let same := fun N (p q : ℕ → ℤ) => ∀ i≤N,p i+p (N-i)=q i+q (N-i)
    let first := fun (p q : ℕ → ℤ) j => (∀ i<j,p i=q i) ∧ p j≠q j
    (∀ (N r s : ℕ) (_hr : 0<r) (_rs : r<s),r+s<N → ∀ (p q : ℕ → ℤ)
      (_nn : ∀ i≤N,0≤p i ∧ 0≤q i),same N p q → first p q r → first (fun i => p (N-i)) q s →
      (∀ k<r+s,bin N p k=bin N q k) ∧
        bin N p (r+s)-bin N q (r+s)=(p r-q r)*(p (N-s)-q s) ∧
        bin N p (r+s)≠bin N q (r+s)) ∧
      ∀ N r s : ℕ,0<r → r<s → 2*s<N → ∃ p q : ℕ → ℤ,(∀ i≤N,0<p i ∧ 0<q i) ∧
        same N p q ∧ first p q r ∧ first (fun i => p (N-i)) q s ∧
        (∀ k<r+s,bin N p k=bin N q k) ∧ bin N p (r+s)-bin N q (r+s)= -1 := by
  intro bin same first
  have law (N : ℕ) (p q : ℕ → ℤ) (h : same N p q) k (hk : k≤N) :
      bin N p k-bin N q k=pairBin (fun i => p i-q i) (fun i => p (N-i)-q i) k := by
    have atbin i (hi : i∈range (k+1)) : p i*p (N-(k-i))-q i*q (N-(k-i))=
        (p i-q i)*(p (N-(k-i))-q (k-i))+p i*q (k-i)-q i*p (k-i) := by
      have e := h (k-i) (by omega); linear_combination (q i)*e
    dsimp only [bin,pairBin]; rw [←sum_sub_distrib]
    have z := sum_congr rfl atbin; rw [z,sum_sub_distrib,sum_add_distrib]
    have com := turnBin p q k; dsimp only [pairBin] at com; linarith only [com]
  have cut N r s (p q : ℕ → ℤ) (bound : r+s<N) (fold : same N p q) (one : first p q r)
      (two : first (fun i => p (N-i)) q s) :
      (∀ k<r+s,bin N p k=bin N q k) ∧
      bin N p (r+s)-bin N q (r+s)=(p r-q r)*(p (N-s)-q s) := by
    have z := edgeBin (fun i => p i-q i) (fun i => p (N-i)-q i) r s
      (fun i hi => sub_eq_zero.mpr (one.1 i hi)) (fun i hi => sub_eq_zero.mpr (two.1 i hi))
    refine ⟨?_,(law _ _ _ fold _ bound.le).trans z.2⟩
    intro k hk; exact sub_eq_zero.mp ((law _ _ _ fold _ (by omega)).trans (z.1 k hk))
  constructor
  · intro N r s _ _ bound p q _ fold one two
    have z := cut N r s p q bound fold one two
    exact ⟨z.1,z.2,fun e => (mul_ne_zero (sub_ne_zero.mpr one.2) (sub_ne_zero.mpr two.2))
      (by rw [←z.2,e,sub_self])⟩
  · intro N r s hr rs size
    let p := fun i : ℕ => 1+(if i=r then (1:ℤ) else 0)+(if i=s then 1 else 0)
    let q := fun i : ℕ => 1+(if i=N-r then (1:ℤ) else 0)+(if i=s then 1 else 0)
    have h : same N p q := by intro i hi; dsimp [p,q]; split_ifs <;> omega
    have one : first p q r := by
      constructor
      · intro i hi; dsimp [p,q]; split_ifs <;> omega
      · dsimp [p,q]; split_ifs <;> omega
    have two : first (fun i => p (N-i)) q s := by
      constructor
      · intro i hi; dsimp [p,q]; split_ifs <;> omega
      · dsimp [p,q]; split_ifs <;> omega
    have z := cut N r s p q (by omega) h one two
    refine ⟨p,q,fun i _ => ?_,h,one,two,z.1,?_⟩
    · dsimp [p,q]; split_ifs <;> omega
    · rw [z.2]; dsimp [p,q]; split_ifs <;> omega

end MathlibExt.Probability
