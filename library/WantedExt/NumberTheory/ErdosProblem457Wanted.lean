/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/457.lean` (google-deepmind/formal-conjectures, commit
62f56e8e4dab933a720f649721875c478b0ecf1c):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 457
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem457Wanted

/-! Source record `FC-ErdosProblem457`, ported from FormalConjectures
`ErdosProblems/457.lean` (`theorem erdos_457`) and checked against
erdosproblems.com/457. The upstream `answer(True)` is dropped; the port states
the existential directly. Status: claimed to hold (unrefereed); formalized in Lean. -/

/-- Small prime divisors of shifted blocks occur infinitely often. -/
def conjecture : Prop :=
  ∃ ε > (0 : ℝ),
    { (n : ℕ) | ∀ (p : ℕ), p ≤ (2 + ε) * Real.log n → p.Prime →
      p ∣ ∏ i ∈ Finset.Icc 1 ⌊Real.log n⌋₊, (n + i) }.Infinite

/--
Claimed to hold (unrefereed): Positive, with a sorry-free Lean proof of the identical statement. The Lean file
proves erdos_457 with eps=0.1, which is exactly the registered target, from thm_main: infinitely
many n where every prime p <= 2.1 log n divides the product over i in [1, floor(log n)] of
(n+i). The problem list records the affirmative construction (constant 3/log 4, about 2.16).
This records external mathematics; no external Lean proof was replayed or imported by this
migration. Source: Erdos Problems #457, https://www.erdosproblems.com/457; Woett/Lean-files
ErdosProblem457.lean at 64f0ff5a89f7e1deaff80f2af07d42e1649cd569,
https://github.com/Woett/Lean-files/blob/64f0ff5a89f7e1deaff80f2af07d42e1649cd569/ErdosProblem457.lean;
formal-conjectures ErdosProblems/457.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/457.lean.
Moved from `OpenConjectures/NumberTheory/ErdosProblem457`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.ErdosProblem457Wanted
