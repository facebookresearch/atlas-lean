/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1096.lean` (google-deepmind/formal-conjectures, commit
62f56e8e4dab933a720f649721875c478b0ecf1c):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 1096
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

open Filter
open scoped Topology

namespace MathlibExt.NumberTheory.ErdosProblem1096Wanted

/-! Source record `FC-ErdosProblem1096`, ported from FormalConjectures
`ErdosProblems/1096.lean` (`theorem erdos_1096`) and checked against
erdosproblems.com/1096. The `answer(True)` wrapper is dropped. Status:
resolved true (Erdős–Komornik; formalized in Lean). -/

/-- Subset sums of `q ^ i` have vanishing gaps for `q` near one. -/
def conjecture : Prop :=
  ∃ ε > 0, ∀ q, 1 < q → q < 1 + ε →
    ∀ x : ℕ → ℝ, StrictMono x →
      Set.range x = { ∑ i ∈ S, q ^ i | S : Finset ℕ } →
      Tendsto (fun k => x (k + 1) - x k) atTop (𝓝 0)

/--
Resolved true: Erdos-Komornik proved x_{n+1}-x_n tends to 0 for every 1<q<sqrt(q_1), about
1.175. The Lean target, exists eps>0 such that for all q in (1,1+eps) every strictly increasing
enumeration x of the subset sums of q^i has gaps tending to 0, holds with eps about 0.175. The
enumeration x_1=0<x_2<... is the source's ordering. If no such x existed the Lean statement
would be vacuous, but it does exist. This records external mathematics; no external Lean proof
was replayed or imported by this migration. Source: Erdos Problems #1096,
https://www.erdosproblems.com/1096; formal-conjectures ErdosProblems/1096.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1096.lean.
Moved from `OpenConjectures/NumberTheory/ErdosProblem1096`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.ErdosProblem1096Wanted
