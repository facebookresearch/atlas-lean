/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Notation.Support
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Bounds.Basic

/-! # Spans and periods of coefficient supports -/

@[expose] public section

namespace CoefficientSupport

/-- A natural number `d` is a span of the coefficient sequence `a` if it is positive and
all indices with nonzero coefficient belong to one residue class modulo `d`.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics*
(§IV.6.1, Definition IV.5, p. 266)][flajolet2009analytic]. -/
def HasSpan {R : Type*} [Zero R] (a : ℕ → R) (d : ℕ) : Prop :=
  0 < d ∧ ∃ r : ℕ, ∀ n ∈ Function.support a, n ≡ r [MOD d]

/-- A natural number `p` is a period of the coefficient sequence `a` if it is the greatest
positive span of its nonzero coefficient indices.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics*
(§IV.6.1, Definition IV.5, p. 266)][flajolet2009analytic]. -/
def IsPeriod {R : Type*} [Zero R] (a : ℕ → R) (p : ℕ) : Prop :=
  IsGreatest {d | HasSpan a d} p

/-- A coefficient sequence is aperiodic if its greatest span exists and equals one.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics*
(§IV.6.1, Definition IV.5, p. 266)][flajolet2009analytic]. -/
def IsAperiodic {R : Type*} [Zero R] (a : ℕ → R) : Prop := IsPeriod a 1

/-- Every positive integer is a span of a coefficient sequence with at most one nonzero
index. For a singleton, use its sole index as the residue. For empty support, any residue works.

Source: Derived here from the definition of span in
[P. Flajolet and R. Sedgewick, *Analytic Combinatorics*
(§IV.6.1, Definition IV.5, p. 266)][flajolet2009analytic]. -/
theorem hasSpan_of_subsingleton_support {R : Type*} [Zero R] {a : ℕ → R}
    (hs : (Function.support a).Subsingleton) {d : ℕ} (hd : 0 < d) : HasSpan a d := by
  refine ⟨hd, ?_⟩
  by_cases h : (Function.support a).Nonempty
  · obtain ⟨r, hr⟩ := h
    refine ⟨r, fun n hn => ?_⟩
    rw [hs hn hr]
  · exact ⟨0, fun n hn => (h ⟨n, hn⟩).elim⟩

/-- A coefficient sequence with at most one nonzero index has no greatest span.
For each candidate `p`, the larger number `p + 1` is also a span.

Source: Derived here from the definition of period in
[P. Flajolet and R. Sedgewick, *Analytic Combinatorics*
(§IV.6.1, Definition IV.5, p. 266)][flajolet2009analytic]. -/
theorem not_isPeriod_of_subsingleton_support {R : Type*} [Zero R] {a : ℕ → R}
    (hs : (Function.support a).Subsingleton) (p : ℕ) : ¬ IsPeriod a p := by
  intro hp
  exact Nat.not_succ_le_self p (hp.2 (hasSpan_of_subsingleton_support hs (Nat.succ_pos p)))

end CoefficientSupport
