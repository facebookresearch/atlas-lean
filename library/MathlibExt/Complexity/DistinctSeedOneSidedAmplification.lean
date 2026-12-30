/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! # Sampling one-sided verifier seeds without replacement -/

@[expose] public section
namespace DistinctTrials

/-- **Fail the repeated one-sided test only when the chosen seed set contains no success.**
For finite sets of available seeds $S$ and unsuccessful seeds $B$, and a natural number $k$,
return all $k$-element subsets of $S$ contained in $B$.
The argument `bad` is the set of unsuccessful seeds for this fixed input. No order is needed:
OR-ing the outcomes is unchanged by any ordering of the selected seeds.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.1, Theorem 7.12, p. 122, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The text amplifies one-sided success; this variant samples distinct seeds. -/
def missed {S : Type*} [DecidableEq S] (bad : Finset S) (k : Nat) (seeds : Finset S) :=
  (seeds.powersetCard k).filter (fun t => t ⊆ bad)

/-- **Without-replacement amplification has an exact failure count and never worsens the rate.**
Fix $N$ available seeds, of which $B$ fail, and sample a uniformly random $k$-subset,
where $0\le k\le N$. The failing subsets number exactly $\binom Bk$ out of $\binom Nk$.
The cross-multiplied bound compares this with the independent failure rate $(B/N)^k$
when $N>0$. Failure is impossible once $k>B$. If no seed can accept, no subset accepts.
The case $k=0$ retains the empty failing selection.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.1, Theorem 7.12, p. 122, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The theorem in the text uses independent repetition. The finite-population comparison here is
a separate sampling variant and is not a randomness-efficiency claim. -/
theorem amplification {S : Type*} [DecidableEq S] (seeds bad : Finset S) (k : Nat)
    (sub : bad ⊆ seeds) (hk : k ≤ seeds.card) :
    (missed bad k seeds).card=bad.card.choose k ∧
    (missed bad k seeds).card*seeds.card^k ≤ (seeds.powersetCard k).card*bad.card^k ∧
    (bad.card<k → missed bad k seeds=∅) ∧
    (bad=seeds → missed bad k seeds=seeds.powersetCard k) := by
  have eq : missed bad k seeds=bad.powersetCard k := by
    ext t; simp only [missed,Finset.mem_filter,Finset.mem_powersetCard]; grind [Finset.Subset.trans]
  have compare (b n j : Nat) (le : b ≤ n) (cap : j ≤ n) :
      b.descFactorial j*n^j ≤ n.descFactorial j*b^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have prev := ih (by omega)
      have one : (b-j)*n ≤ (n-j)*b := by
        by_cases bj : j ≤ b
        · have be := Nat.sub_add_cancel bj; have ne := Nat.sub_add_cancel (show j ≤ n by omega)
          nlinarith [Nat.mul_le_mul_right j le]
        · rw [Nat.sub_eq_zero_of_le (by omega : b≤j)]; simp
      simp only [Nat.descFactorial_succ,pow_succ]
      calc
        _ = (b.descFactorial j*n^j)*((b-j)*n) := by ring
        _ ≤ (n.descFactorial j*b^j)*((n-j)*b) := Nat.mul_le_mul prev one
        _ = _ := by ring
  rw [eq]; refine ⟨Finset.card_powersetCard ..,?_,?_,?_⟩
  · simp only [Finset.card_powersetCard]
    have h := compare bad.card seeds.card k (Finset.card_le_card sub) hk
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose] at h
    rw [Nat.mul_assoc,Nat.mul_assoc] at h; exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos _)
  · intro lt; apply Finset.card_eq_zero.mp
    rw [Finset.card_powersetCard,Nat.choose_eq_zero_of_lt lt]
  · rintro rfl; rfl

end DistinctTrials
