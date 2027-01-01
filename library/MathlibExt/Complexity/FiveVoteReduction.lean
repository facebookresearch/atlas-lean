/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # Fresh majority votes after a randomized reduction -/

@[expose] public section
namespace FiveVote

/-- **Distribution of success counts over independent Boolean trials.**
For zero trials only count zero has mass one. An additional trial either preserves the old
count with mass $1-p$, or increases it by one with mass $p$. This recurrence also fixes the
boundary at zero successes, so no negative count enters the calculation.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.9, Definition 7.19 and the ensuing BPP-closure observation, p. 129; §7.4.1, Theorem
7.10, p. 122, <https://theory.cs.princeton.edu/complexity/book.pdf>. This finite Bernoulli
model is used for the source's independent majority repetition. -/
def mass (p : ℚ) : Nat → Nat → ℚ
  | 0,k => if k=0 then 1 else 0
  | n+1,0 => (1-p)*mass p n 0
  | n+1,k+1 => (1-p)*mass p n (k+1)+p*mass p n k

/-- **Success probability of five independent target votes at one fixed intermediate input.**
At least three of the five answers must agree with its correct label. The success probability
is conditional on that intermediate input; it can differ from one input to another.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.9, Definition 7.19 and the ensuing BPP-closure observation, p. 129; §7.4.1, Theorem
7.10, p. 122, <https://theory.cs.princeton.edu/complexity/book.pdf>. The choice of five and
its explicit probability polynomial are supplied here. -/
def win (p : ℚ) := mass p 5 3 + mass p 5 4 + mass p 5 5

private theorem good (p : ℚ) (lo : 2 / 3 ≤ p) (hi : p ≤ 1) : 64/81 ≤ win p := by
  have expand : win p = 10*p^3-15*p^4+6*p^5 := by norm_num [win,mass]; ring
  rw [expand]
  let a := p-2/3; let b := 1-p
  have apos : 0 ≤ a := by dsimp [a]; linarith
  have bpos : 0 ≤ b := by dsimp [b]; linarith
  -- Bernstein coefficients on [2/3,1] for the excess over its left-end value.
  have eq : 10*p^3-15*p^4+6*p^5-64/81 =
      a*(120*a^0*b^4 + 420*a^1*b^3 + 510*a^2*b^2 + 255*a^3*b^1 + 51*a^4*b^0) := by
    dsimp [a,b]; ring
  rw [←sub_nonneg,eq]; positivity

private theorem atMostOne (p : ℚ) (lo : 0 ≤ p) (hi : p ≤ 1) : win p ≤ 1 := by
  have eq : 1-win p = (1-p)^5 + 5*p*(1-p)^4 + 10*p^2*(1-p)^3 := by norm_num [win,mass]; ring
  have pos : 0 ≤ 1-p := by linarith
  rw [←sub_nonneg,eq]; positivity

/-- **Conditional target amplification leaves a strict success margin after composition.**
Let nonnegative weights on finitely many rows sum to one. A good row is an intermediate instance
whose label
agrees with the source answer. Assume good rows have weight at least two thirds, and each
row's target algorithm has success probability between two thirds and one. Amplify using
five independent target trials after sampling the row. On bad rows success for the source
means the amplified target answer is wrong. The composite probability is at least $128/243$,
which exceeds one half.
Normalization makes this sum a probability; the lower-bound calculation uses only
nonnegativity and the good-row mass. The row and its success rate need not be independent.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.9, Definition 7.19 and the ensuing BPP-closure observation, p. 129; §7.4.1, Theorem
7.10, p. 122, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source observes
closure under randomized reductions. This finite conditional calculation supplies explicit
constants; it is not a uniform runtime formalization. -/
theorem compose {I : Type*} [Fintype I] (weight rate : I → ℚ) (agree : I → Bool)
    (pos : ∀ i, 0 ≤ weight i) (_norm : ∑ i, weight i = 1)
    (major : 2 / 3 ≤ ∑ i, if agree i then weight i else 0)
    (bounds : ∀ i, 2 / 3 ≤ rate i ∧ rate i ≤ 1) :
    128/243 ≤ ∑ i, weight i * (if agree i then win (rate i) else 1-win (rate i)) ∧
    (1/2 : ℚ) < 128/243 := by
  have each (i : I) : (if agree i then weight i else 0)*(64/81) ≤
      weight i*(if agree i then win (rate i) else 1-win (rate i)) := by
    cases e : agree i with
    | true => simpa using mul_le_mul_of_nonneg_left (good _ (bounds i).1 (bounds i).2) (pos i)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, zero_mul]
      have nn : 0 ≤ rate i := by have := (bounds i).1; linarith
      exact mul_nonneg (pos i) (sub_nonneg.mpr (atMostOne _ nn (bounds i).2))
  have le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  rw [←Finset.sum_mul] at le
  exact ⟨le_trans (by nlinarith) le,by norm_num⟩

end FiveVote
