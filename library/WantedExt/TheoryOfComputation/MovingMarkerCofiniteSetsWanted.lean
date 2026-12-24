/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.RE
public import Mathlib.Data.Nat.Nth

/-!
# Moving markers and cofiniteness
-/

namespace Cslib.Decidability

open Nat.Partrec (Code)

open Classical in
/-- **Moving markers and cofiniteness.** Let $P$ be a computable predicate on $\mathbb N^3$.
For each $x \in \mathbb N$, start with $B_{x,0} = \varnothing$. At stage $s$, if there is an
$n < s$ with $P(n,s,x)$, take the least such $n$ and form $B_{x,s+1}$ by adjoining to $B_{x,s}$
the $n$-th number outside it, in increasing order starting at index zero. Otherwise leave the
set unchanged. Write $B_x = \bigcup_s B_{x,s}$.

There is a total computable function $f$ assigning to each $x$ a program with domain $B_x$.
For every $x$, the complement of $B_x$ in $\mathbb N$ is finite if and only if some
$n \in \mathbb N$ satisfies $P(n,m,x)$ for infinitely many $m \in \mathbb N$.

Source: [A. W. Miller, *Lecture Notes in Computability Theory*
(proof of Proposition 40.3, p. 105)][miller2008computability] (not read; unverified). -/
public theorem_wanted movingMarker_cofinite_iff (P : ℕ × ℕ × ℕ → Prop) (hP : ComputablePred P) :
    let stage : ℕ → ℕ → Finset ℕ := fun x ↦
      Nat.rec (motive := fun _ ↦ Finset ℕ) ∅ fun s A ↦
        if h : ∃ n < s, P (n, s, x) then insert (Nat.nth (fun k ↦ k ∉ A) (Nat.find h)) A
        else A
    let B : ℕ → Set ℕ := fun x ↦ ⋃ s, (stage x s : Set ℕ)
    (∃ f : ℕ → Code, Computable f ∧ ∀ x, (f x).eval.Dom = B x) ∧
      ∀ x, (B x)ᶜ.Finite ↔ ∃ n, Set.Infinite {m | P (n, m, x)}

end Cslib.Decidability
