/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Freezing prover randomness across a complete interaction -/

@[expose] public section
namespace ProverTapes

/-- **Replay rounds while keeping the same two private seeds throughout.**
In each round the verifier emits a question from its seed and the previous transcript;
the prover answers from its own seed, that question and the same history. Newest rounds
are stored first. Neither party receives the other party's private tape as an argument.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §8.2, Remark 8.6(1), p. 149, <https://theory.cs.princeton.edu/complexity/book.pdf>.
This implements finite seeded interactions for the averaging observation. -/
def play {V P Q A : Type*} (ask : V → List (Q × A) → Q) (answer : P → List (Q × A) → Q → A)
    (v : V) (p : P) : Nat → List (Q × A)
  | 0 => []
  | n+1 => let h := play ask answer v p n; let q := ask v h; (q,answer p h q)::h

/-- **Count accepted verifier tapes for a single prover tape.**
The number of entries $v$ of the verifier seed list (counted with repetition) for which
`ok v` accepts the transcript of `play` with seeds $v$ and $p$ after $n$ rounds. Acceptance may
use the verifier seed as well as the final transcript. The empty list gives zero wins. For a
nonempty list, dividing the count by its length gives the acceptance probability under a uniform
draw of a list position, so repeated seeds count with multiplicity.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §8.2, Remark 8.6(1), p. 149, <https://theory.cs.princeton.edu/complexity/book.pdf>.
This is the fixed-tape acceptance mass underpinning the exercise. -/
def wins {V P Q A : Type*} (vs : List V) (ask : V → List (Q × A) → Q)
    (ans : P → List (Q × A) → Q → A) (ok : V → List (Q × A) → Bool) (n : Nat) (p : P) :=
  (vs.filter (fun v => ok v (play ask ans v p n))).length

/-- **A pure tape attains the mean acceptance or better, and many good tapes may be forced.**
Fix the input and use all pairs of seeds from two lists, with at least one prover tape. Freezing
the prover tape gives a deterministic reply at every history with identical play. At least
one such tape wins on at least the mixture's mean number of verifier tapes. For a cutoff
$k$ no larger than the verifier list size $V$, if $g$ prover tapes beat $k$, their total
wins together with the others cannot exceed $kP+(V-k)g$, where $P$ is the prover list size.
The guarantee is for this input; neither exact equality nor one tape for every input follows.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §8.2, Remark 8.6(1), p. 149, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
remark invokes averaging to obtain a deterministic prover that makes the verifier accept with
the same probability. The at-least-the-mean form and the quantitative threshold bound below
are proved here for the finite lists. -/
theorem fixing {V P Q A : Type*} (vs : List V) (ps : List P) (ne : ps ≠ [])
    (ask : V → List (Q × A) → Q) (ans : P → List (Q × A) → Q → A)
    (ok : V → List (Q × A) → Bool) (n k : Nat) (hk : k ≤ vs.length) :
    let f := wins vs ask ans ok n
    (∀ v p, play ask (fun (_ : Unit) => ans p) v () n=play ask ans v p n) ∧
    (∃ p ∈ ps, (ps.map f).sum ≤ ps.length*f p) ∧
    (ps.map f).sum ≤ k*ps.length+(vs.length-k)*(ps.filter (fun p => k<f p)).length := by
  intro f
  have same (p : P) (v : V) (i : Nat) :
      play ask (fun (_ : Unit) => ans p) v () i=play ask ans v p i := by
    induction i with | zero => rfl | succ i ih => simp [play,ih]
  have mx (u : List P) (h : u ≠ []) : ∃ p ∈ u, ∀ q ∈ u, f q ≤ f p := by
    induction u with
    | nil => contradiction
    | cons p u ih =>
      by_cases eu : u=[]
      · subst u; simp
      obtain ⟨q,m,b⟩ := ih eu; by_cases le : f p ≤ f q
      · exact ⟨q,by simp [m],by intro z hz; rcases List.mem_cons.mp hz with rfl|hz <;> simp_all⟩
      · refine ⟨p,by simp,?_⟩; intro z hz; rcases List.mem_cons.mp hz with rfl|hz
        · exact le_rfl
        · exact le_trans (b z hz) (by omega)
  obtain ⟨p,m,b⟩ := mx ps ne
  have upper (u : List P) (h : ∀ q ∈ u, f q ≤ f p) : (u.map f).sum ≤ u.length*f p := by
    induction u with
    | nil => simp
    | cons x u ih => have := ih (fun q m => h q (by simp [m])); have := h x (by simp)
                     simp [Nat.add_mul]; omega
  have mass (u : List P) :
      (u.map f).sum ≤ k*u.length+(vs.length-k)*(u.filter (fun p => k<f p)).length := by
    induction u with
    | nil => simp
    | cons x u ih => have bound : f x ≤ vs.length := List.length_filter_le ..
                     by_cases good : k<f x <;> simp [good,Nat.mul_add] <;> omega
  exact ⟨fun v q => same q v n,⟨p,m,upper ps b⟩,mass ps⟩

end ProverTapes
