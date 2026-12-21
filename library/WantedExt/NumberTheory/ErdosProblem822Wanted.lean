/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/822.lean` (google-deepmind/formal-conjectures, commit
62f56e8e4dab933a720f649721875c478b0ecf1c): the statement of `erdos_822`, as the definition of
`conjecture`.
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 822
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Totient
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Basic
public import MathlibExt.Data.Set.Density

@[expose] public section

open Filter
open scoped Topology

namespace MathlibExt.NumberTheory.ErdosProblem822Wanted

/-! Ported from FormalConjectures `ErdosProblems/822.lean` (see the adapted-portions header) and
checked against erdosproblems.com/822. `Set.partialDensity` and `Set.lowerDensity` are reused
from `MathlibExt.Data.Set.Density`. The upstream `answer(True)` is dropped. -/

/-- **Erdős Problem 822.** The statement that the set $\{n + \varphi(n) : n \in \mathbb{N}\}$,
where $\varphi$ is Euler's totient function, has positive lower density in $\mathbb{N}$. -/
def conjecture : Prop :=
  0 < (Set.range fun n => n + Nat.totient n).lowerDensity

/--
**Erdős Problem 822, as a statement to prove.**
The statement that the set $\{n + \varphi(n) : n \in \mathbb{N}\}$, where $\varphi$ is Euler's
totient function, has positive lower density in $\mathbb{N}$.

erdosproblems.com/822 states: "This is true, and was proved by Gabdullin, Iudelevich, and Luca
[GIL24]." The paper is M. R. Gabdullin, V. V. Iudelevich and F. Luca, Numbers of the form k + f(k),
J. Number Theory 262 (2024), 58–85.

As of 7 December 2026, `conjecture_holds` is proved in M. R. Gabdullin, V. V. Iudelevich and F.
Luca, Numbers of the form k + f(k), J. Number Theory 262 (2024), 58–85, Theorem 1.4 (lower bound;
read in arXiv:2306.16035v1); not proved here.

Source: T. F. Bloom, Erdős Problems, Problem #822, https://www.erdosproblems.com/822 (page last
edited 14 October 2025; status record: teorth/erdosproblems at commit
7d339eaf336c38d06859b3eb533efacc4b9e7cc3, data/problems.yaml, lines 15473–15477, informal status
"proved", last update 2025-10-14); M. R. Gabdullin, V. V. Iudelevich and F. Luca, Numbers of the
form k + f(k), J. Number Theory 262 (2024), 58–85, https://doi.org/10.1016/j.jnt.2024.03.010.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.ErdosProblem822Wanted
