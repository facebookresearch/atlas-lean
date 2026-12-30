/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! # Exact sampling by bisection of a finite cumulative-mass table -/

@[expose] public section
namespace CdfProbe

/-- **Bisect a consecutive domain with a power-of-two number of outcomes.**
Starting at index $l$ with $2^d$ candidates, compare an integer ticket with the cumulative
mass at the middle boundary. Equality goes right. The output records the selected index
and the actual list of queried boundaries, in order.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §15.1.1, pp. 271–272, §15.4, p. 278, and Chapter 15 exercises, Exercise 3, p. 279,
<https://theory.cs.princeton.edu/complexity/book.pdf>. §15.4 gives the sampler: a uniform
ticket and binary search for the first outcome whose cumulative mass reaches it. The
power-of-two block of outcomes, natural-number tickets in place of finite-precision reals and
the recorded list of probed boundaries are supplied here. -/
def search (C : Nat → Nat) (t : Nat) : Nat → Nat → Nat × List Nat
  | 0,l => (l,[])
  | d+1,l => let m := l+2^d
              let ans := search C t d (if t < C m then l else m)
              (ans.1,m :: ans.2)

/-- **The logarithmic probe trace finds the ticket's interval.**
For a natural-valued boundary table $C$ and a ticket from $C(l)$ inclusive to $C(l + 2 ^ d)$
exclusive,
search returns an index $i$ within those $2^d$ outcomes such that $C(i)\le t<C(i+1)$.
Exactly $d$ boundaries were queried. Equal consecutive cumulative values are permitted.
Only oracle probes are counted, not the computation of the cumulative table.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §15.1.1, pp. 271–272, §15.4, p. 278, and Chapter 15 exercises, Exercise 3, p. 279,
<https://theory.cs.princeton.edu/complexity/book.pdf>. §15.4 gives the selection rule; the
finite integer version with the probe count $d$ is proved here. -/
theorem interval (C : Nat → Nat) (t d l : Nat)
    (lo : C l ≤ t) (hi : t < C (l + 2 ^ d)) :
    let r := search C t d l
    l ≤ r.1 ∧ r.1 < l+2^d ∧ C r.1 ≤ t ∧ t < C (r.1+1) ∧ r.2.length = d := by
  induction d generalizing l with
  | zero => simpa [search] using And.intro lo hi
  | succ d ih =>
    have endEq : l+2^(d+1) = l+2^d+2^d := by rw [Nat.pow_succ]; omega
    by_cases left : t < C (l + 2 ^ d)
    · have ⟨a,b,c,e,z⟩ := ih l lo left
      simp only [search,left,↓reduceIte,List.length_cons,endEq,z]; exact ⟨a,by omega,c,e,trivial⟩
    · have ⟨a,b,c,e,z⟩ := ih (l + 2 ^ d) (by omega) (by rwa [←endEq])
      simp only [search,left,↓reduceIte,List.length_cons,endEq,z]; exact ⟨by omega,b,c,e,trivial⟩

/-- **Exact number of uniform tickets for every outcome.**
Suppose $C(0)=0$, $C$ is nondecreasing, and $i<2^d$. Among the natural tickets strictly
below $C(2^d)$, exactly $C(i+1)-C(i)$ select $i$. Thus zero-mass plateaus receive no tickets.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §15.1.1, pp. 271–272, §15.4, p. 278, and Chapter 15 exercises, Exercise 3, p. 279,
<https://theory.cs.princeton.edu/complexity/book.pdf>. §15.4 gives the uniform-ticket sampler;
the exact count of tickets per outcome is proved here. -/
theorem ticket_count (C : Nat → Nat) (mono : Monotone C) (zero : C 0 = 0) (d i : Nat)
    (bound : i < 2 ^ d) :
    ((Finset.range (C (2^d))).filter fun t => (search C t d 0).1 = i).card = C (i+1)-C i := by
  have equal : ((Finset.range (C (2^d))).filter fun t => (search C t d 0).1 = i) =
      Finset.Ico (C i) (C (i+1)) := by
    ext t; simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    have correct (h : t < C (2^d)) := interval C t d 0 (by omega) (by simpa using h)
    constructor
    · rintro ⟨h,j⟩; obtain ⟨_,_,a,b,_⟩ := correct h; rw [j] at a b; exact ⟨a,b⟩
    · rintro ⟨a,b⟩
      have h := b.trans_le (mono (show i+1 ≤ 2^d by omega))
      obtain ⟨_,_,c,e,_⟩ := correct h
      refine ⟨h,?_⟩
      rcases lt_trichotomy ((search C t d 0).1) i with u | u | u
      · have := mono (show (search C t d 0).1+1 ≤ i by omega); omega
      · exact u
      · have := mono (show i+1 ≤ (search C t d 0).1 by omega); omega
  rw [equal,Nat.card_Ico]

end CdfProbe
