/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1214.lean` (google-deepmind/formal-conjectures, commit
afaca08d0e13246a8bf8768b116e12ed36763265):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 1214
-/
module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem1214Wanted

/-! Source record `FC-ErdosProblem1214`, ported from FormalConjectures
`ErdosProblems/1214.lean` (`theorem erdos_1214`) and checked against
erdosproblems.com/1214. The `answer(True)` wrapper is elaborated to the
direct claim. Status: resolved true (site: PROVED; Corrales-Rodrigáñez
and Schoof [CoSc97]). -/

/-- Equal prime-divisor sets of `x^n - 1` and `y^n - 1` force `x = y`. -/
def conjecture : Prop :=
  ∀ x y : ℕ, x ≥ 1 → y ≥ 1 →
    (∀ n : ℕ, n ≥ 1 → { p : ℕ | p.Prime ∧ p ∣ x ^ n - 1 } = { p : ℕ | p.Prime ∧ p ∣ y ^ n - 1 }) →
    x = y

/--
Resolved true: Peer-reviewed paper answers exactly this question. Lean edge cases check out: x =
1 makes every prime divide x^n - 1 = 0, which forces y = 1; for x, y >= 2 Theorem 1 both ways
gives x = y. Single target, holds. This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: C. Corrales-Rodrigáñez and R. Schoof, The
support problem and its elliptic analogue, J. Number Theory 64 (1997), 276-290,
https://blogs.mat.ucm.es/ccorrale/wp-content/uploads/sites/60/2021/05/support.pdf; Erdős
Problems #1214, https://www.erdosproblems.com/1214. Moved from
`OpenConjectures/NumberTheory/ErdosProblem1214`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.ErdosProblem1214Wanted
