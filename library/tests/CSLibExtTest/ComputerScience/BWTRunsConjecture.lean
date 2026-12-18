/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.BWTRunsConjecture
public meta import CSLibExt.ComputerScience.BWTRunsConjecture
public import Mathlib.Data.Char
public meta import Mathlib.Data.Char
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Tests for the BWT-runs conjecture

Executed fixtures: the transforms of `a` and `aaaa` followed by the sentinel are `a⊥` and
`aaaa⊥`, with two runs each, and the transform of the empty text is the sentinel alone, one run.
The run count's definition is not exposed outside its module, so the examples take the counts
that the fixtures check as hypotheses, as the run count's own tests do. With these counts, the
examples check that the proposition is neither trivial nor contradictory in its parts: the text
`a`, whose greedy factorization is `a`, forces every witness to be at least `2` at `1`; the zero
function satisfies no instance of the bound; the linear function `n + 1` satisfies the bound for
every nonempty text and every greedy factorization; and the bound required of every text, the
empty one included, fails for every function.
-/

public section

set_option autoImplicit false

namespace CSLibExtTest.ComputerScience.BWTRunsConjecture

open Cslib.Bioinformatics.Indexing Cslib.Algorithms.Lean.LZ77

#guard BWT.bwt ['a'] = [(('a' : Char) : WithBot Char), ⊥]
#guard BWT.runCount ['a'] = 2
#guard BWT.bwt ['a', 'a', 'a', 'a'] =
  [(('a' : Char) : WithBot Char), ↑'a', ↑'a', ↑'a', ⊥]
#guard BWT.runCount ['a', 'a', 'a', 'a'] = 2
#guard BWT.bwt ([] : List Char) = [⊥]
#guard BWT.runCount ([] : List Char) = 1

/-- The greedy factorization of `a` is `a`. -/
private theorem isGreedy_a : IsGreedyFactorization ['a'] [['a']] := by
  refine ⟨⟨rfl, fun i => ?_⟩, fun i => ?_⟩
  · fin_cases i
    exact ⟨by simp, Or.inl rfl⟩
  · fin_cases i
    right
    refine ⟨rfl, fun c _ _ ⟨s, hs, _⟩ => ?_⟩
    simp at hs

/-- With the run count of `a` checked above, every witness of the proposition is at least `2`
at `1`. -/
example (hr : BWT.runCount ['a'] = 2) (h : BWTRunsConjecture) :
    ∃ (f : ℕ → ℝ) (k : ℕ), (f =O[Filter.atTop] fun n => Real.log n ^ k) ∧ 2 ≤ f 1 := by
  obtain ⟨f, k, hf, h⟩ := h
  refine ⟨f, k, hf, ?_⟩
  have := h Char ['a'] (by simp) [['a']] isGreedy_a
  rw [hr] at this
  simpa using this

/-- With the run count of `a` checked above, the zero function satisfies no instance of the
bound. -/
example (hr : BWT.runCount ['a'] = 2) :
    ¬∀ (α : Type) [LinearOrder α] (T : List α), T ≠ [] →
      ∀ phrases : List (List α), IsGreedyFactorization T phrases →
        (BWT.runCount T : ℝ) ≤ phrases.length * (0 : ℝ) := by
  intro h
  have := h Char ['a'] (by simp) [['a']] isGreedy_a
  rw [hr] at this
  norm_num at this

/-- The linear function `n + 1` satisfies the bound for every nonempty text and every greedy
factorization: the transform has `|T| + 1` letters, and a nonempty text has a phrase. -/
example (α : Type) [LinearOrder α] (T : List α) (hT : T ≠ []) (phrases : List (List α))
    (h : IsGreedyFactorization T phrases) :
    (BWT.runCount T : ℝ) ≤ phrases.length * ((T.length : ℝ) + 1) := by
  have h1 : BWT.runCount T ≤ T.length + 1 := by
    rw [BWT.runCount_eq_countP, ← BWT.length_bwt]
    exact List.countP_le_length.trans (List.length_range).le
  have h2 : 0 < phrases.length := by
    obtain ⟨⟨hflat, -⟩, -⟩ := h
    cases phrases with
    | nil => exact absurd hflat.symm (by simpa using hT)
    | cons _ _ => simp
  have h1' : (BWT.runCount T : ℝ) ≤ (T.length : ℝ) + 1 := by exact_mod_cast h1
  have h2' : (1 : ℝ) ≤ phrases.length := by exact_mod_cast h2
  nlinarith [h1', h2']

/-- With the run count of the empty text checked above, the bound required of every text, the
empty one included, fails for every function: the empty text has one run and no phrases. -/
example (hr : BWT.runCount ([] : List Char) = 1) (f : ℕ → ℝ) :
    ¬∀ (α : Type) [LinearOrder α] (T : List α) (phrases : List (List α)),
      IsGreedyFactorization T phrases → (BWT.runCount T : ℝ) ≤ phrases.length * f T.length := by
  intro h
  have := h Char [] [] ⟨⟨rfl, fun i => i.elim0⟩, fun i => i.elim0⟩
  rw [hr] at this
  norm_num at this

end CSLibExtTest.ComputerScience.BWTRunsConjecture
