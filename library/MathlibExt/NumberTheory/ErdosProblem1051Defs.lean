/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1051.lean` (google-deepmind/formal-conjectures, commit
f3327090153c122768736095772cb698175ee31b):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Erdős Problem 1051: definitions

The series and the rapid-growth statement of `WantedExt.NumberTheory.ErdosProblem1051Wanted`,
moved here so that proofs in `MathlibExt` can import them.
-/

public section

namespace MathlibExt.NumberTheory.ErdosProblem1051Wanted

/-- The series `∑ₙ 1 / (aₙ * aₙ₊₁)`. -/
noncomputable def ErdosSeries (a : ℕ → ℤ) : ℝ :=
  ∑' n : ℕ, 1 / ((a n : ℝ) * (a (n + 1) : ℝ))

/-- The statement of Erdős's rapid-growth case: every strictly increasing integer sequence with
`a (n + 1) ≥ C * a n ^ 2` for some `C > 0` and all `n` has an irrational `ErdosSeries`. -/
def rapidGrowthCase : Prop :=
  ∀ (a : ℕ → ℤ), StrictMono a →
    (∃ C > 0, ∀ n, (a (n + 1) : ℝ) ≥ C * (a n : ℝ) ^ 2) →
    Irrational (ErdosSeries a)

/-- **The rapid-growth statement, unfolded.** The rapid-growth statement of Erdős Problem 1051
holds exactly when, for every strictly increasing sequence of integers $a(0) < a(1) < \cdots$ such
that some real number $C > 0$ satisfies $a(n+1) \ge C\,a(n)^2$ for every natural number $n$, the
sum $\sum_{n \ge 0} \frac{1}{a(n)\,a(n+1)}$ is irrational. In this sum a term whose denominator
$a(n)\,a(n+1)$ is $0$ counts as $0$, and the sum of a family of terms that is not summable is $0$.

Source: derived here. -/
theorem rapidGrowthCase_iff : rapidGrowthCase ↔ ∀ (a : ℕ → ℤ), StrictMono a →
    (∃ C > 0, ∀ n, (a (n + 1) : ℝ) ≥ C * (a n : ℝ) ^ 2) → Irrational (ErdosSeries a) := by
  unfold rapidGrowthCase
  exact Iff.rfl

/-- **The Erdős series as a sum.** For every sequence of integers $a(0), a(1), \dots$, the Erdős
series of $a$ is the real sum $\sum_{n \ge 0} \frac{1}{a(n)\,a(n+1)}$, in which a term whose
denominator $a(n)\,a(n+1)$ is $0$ counts as $0$; when the family of terms is not summable, the sum
is $0$.

Source: derived here. -/
theorem erdosSeries_eq (a : ℕ → ℤ) :
    ErdosSeries a = ∑' n : ℕ, 1 / ((a n : ℝ) * (a (n + 1) : ℝ)) := by
  unfold ErdosSeries
  rfl

end MathlibExt.NumberTheory.ErdosProblem1051Wanted

end
