/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Oracle
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic

open Cslib.Crypto.Framework
open scoped ENNReal

namespace Cslib.Simon

/-- **Classical query lower bound for Simon's problem.** For all sufficiently large positive
`n`, let `X` be the `n`-bit strings, with addition given by bitwise XOR. A randomized algorithm
samples a deterministic adaptive query tree from a distribution `A` independent of the oracle
`f : X → X`. A query at `x` returns all of `f x` at unit cost.

Suppose that for every nonzero `s : X` and every `f` with `f x = f y` exactly when `y = x` or
`y = x + s`, the algorithm outputs `s` with probability at least `2/3`. Then every query budget
`q` covering all paths of every tree in the support of `A` is at least `c` times the square root
of `2^n`, for a positive constant `c` independent of `n` and `A`.

Source: [R. de Wolf, *Quantum Computing: Lecture Notes* (arXiv:1907.09415v6, §3.1 and
§3.3.2)][dewolf2026quantum]. Section 3.3.2 states the recovery bound before giving the argument
for a decision variant. -/
public theorem_wanted classical_query_lower_bound :
    ∃ c > (0 : ℝ), ∃ n₀ > (0 : ℕ), ∀ n ≥ n₀,
      let X := Fin n → ZMod 2
      ∀ A : PMF (OracleComp X X X),
        (∀ (s : X) (f : X → X), s ≠ 0 →
          (∀ x y, f x = f y ↔ y = x ∨ y = x + s) →
          (2 / 3 : ℝ≥0∞) ≤ A.map (OracleComp.run f) s) →
        ∀ q : ℕ, (∀ t ∈ A.support, FreeM.IsQueryBounded q t) →
          c * Real.sqrt ((2 : ℝ) ^ n) ≤ (q : ℝ)

end Cslib.Simon
