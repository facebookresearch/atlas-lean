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

/-
# Erdős Problem 1051
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import MathlibExt.NumberTheory.ErdosProblem1051Defs
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem1051Wanted

/-! Source record `FC-ErdosProblem1051`, ported from FormalConjectures
`ErdosProblems/1051.lean` (`def GrowthCondition`, `noncomputable def
ErdosSeries`, `theorem erdos_1051`, `rapid_growth`) and checked against
erdosproblems.com/1051, which reports (as of 28 November 2026) “This was solved in the affirmative
by Aletheia” (T. Feng et al., arXiv:2601.22401, unrefereed) and that this “was extended by Barreto,
Kang, Kim, Kovač, and Zhang”, who “essentially give a complete answer” (Bull. London Math. Soc. 58
(2026), e70457). The two conjoined claims are split into the targets `mainIrrationality` and
`rapidGrowthCase`. The rapid-growth case, `rapidGrowthCase_holds`, is proved in
`MathlibExt.NumberTheory.ErdosProblem1051RapidGrowth`. -/

/-- An integer sequence satisfies the growth condition if its normalized roots
are eventually bounded below by some real constant strictly greater than one.
This formulation also includes sequences whose normalized roots tend to
`+∞`, which a real-valued conditional `liminf` cannot represent. -/
def GrowthCondition (a : ℕ → ℤ) : Prop :=
  ∃ c : ℝ, 1 < c ∧
    ∀ᶠ n in Filter.atTop, c ≤ (a n : ℝ) ^ (1 / 2 ^ n : ℝ)

/-- The statement that rapidly growing integer sequences give irrational reciprocal-pair sums:
every strictly increasing integer sequence satisfying `GrowthCondition` has an irrational
`ErdosSeries`. -/
def mainIrrationality : Prop :=
  ∀ (a : ℕ → ℤ), StrictMono a → GrowthCondition a →
    Irrational (ErdosSeries a)

/--
**The main irrationality statement of Erdős Problem 1051, as a statement.** Erdős Problem 1051 asks
whether $\sum_{n=1}^{\infty}\frac{1}{a_na_{n+1}}$ is irrational for every sequence of integers
$1\leq a_1<a_2<\cdots$ with $\liminf a_n^{1/2^n}>1$. It is posed in Erdős Problems, Problem 1051
(erdosproblems.com/1051).

As of 7 December 2026, this Lean statement is not proved here. Erdős Problems, Problem 1051, reports
(as of 28 November 2026) “This was solved in the affirmative by Aletheia” (T. Feng et al.,
arXiv:2601.22401, unrefereed preprint) and that this “was extended by Barreto, Kang, Kim, Kovač, and
Zhang”, who “essentially give a complete answer”. K. Barreto, J. Kang, S.-H. Kim, V. Kovač and S.
Zhang, “Irrationality of rapidly converging series: a problem of Erdős and Graham”, Bull. London
Math. Soc. 58(8) (2026), e70457, write in their abstract (text of arXiv:2601.21442v3): “The original
problem was autonomously solved by the AI agent *Aletheia*, powered by Gemini Deep Think, while the
remaining material is largely a product of human-AI interactions.”

Source: K. Barreto, J. Kang, S.-H. Kim, V. Kovač, S. Zhang, Irrationality of rapidly converging
series: a problem of Erdős and Graham, arXiv:2601.21442 (2026), https://arxiv.org/abs/2601.21442,
published as Bull. London Math. Soc. 58 (2026), e70457, doi:10.1112/blms.70457; T. Feng et al.,
Semi-Autonomous Mathematics Discovery with Gemini: a case study on the Erdős problems,
arXiv:2601.22401 (2026), https://arxiv.org/abs/2601.22401; Erdős Problems #1051,
https://www.erdosproblems.com/1051.
-/
public theorem_wanted mainIrrationality_holds : mainIrrationality

end MathlibExt.NumberTheory.ErdosProblem1051Wanted
