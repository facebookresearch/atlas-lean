/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1048.lean` (google-deepmind/formal-conjectures, commit
1743add1b050bbae87257794a29f68ad2d7d6df8):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The monomial case of Erdős problem 1048
-/

@[expose] public section

open Polynomial

namespace MathlibExt.Analysis.ErdosProblem1048Wanted

/-- The sublevel set `{z : |f(z)| ≤ 1}` (cf. Erdos1043, inlined). -/
def levelSet (f : Polynomial ℂ) : Set ℂ :=
  {z : ℂ | ‖f.eval z‖ ≤ 1}

/-- **Sublevel component of 0 for zⁿ has diameter 2.**
The statement that, for every natural number $n \ge 1$, the connected component containing $0$ of
$\{ z \in \mathbb{C} : |z^n| \le 1 \}$ has diameter exactly $2$ (in $[0, \infty]$).

Source: Per Erdős Problems #1048 (erdosproblems.com/1048, https://www.erdosproblems.com/1048,
read 28 November 2026), Ch. Pommerenke [Po61] proved that, when all roots $z$ of a monic
polynomial $f$ satisfy $|z| \le r$ with $0 \le r \le 1/2$, the component of
$\{ z : |f(z)| \le 1 \}$ containing $0$ has diameter at least $2$, which $f(z) = z^n$ shows is
best possible. -/
def monomialDiameter : Prop :=
  ∀ (n : ℕ) (_hn : 1 ≤ n),
    Metric.ediam (connectedComponentIn (levelSet ((X : ℂ[X]) ^ n)) 0) = 2

/-- **Unit sublevel component of zⁿ at the origin has diameter 2.**
For every natural number $n \ge 1$, the connected component containing $0$ of
$\{ z \in \mathbb{C} : |z^n| \le 1 \}$ has diameter exactly $2$ (in $[0, \infty]$).

Source: Per Erdős Problems #1048 (erdosproblems.com/1048, https://www.erdosproblems.com/1048,
read 28 November 2026), Ch. Pommerenke [Po61] proved that, when all roots $z$ of a monic
polynomial $f$ satisfy $|z| \le r$ with $0 \le r \le 1/2$, the component of
$\{ z : |f(z)| \le 1 \}$ containing $0$ has diameter at least $2$, which $f(z) = z^n$ shows is
best possible. -/
public theorem monomialDiameter_holds : monomialDiameter := by
  intro n hn
  have hdisc : levelSet ((X : ℂ[X]) ^ n) = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp only [levelSet, Set.mem_ofPred_eq, eval_pow, eval_X, Complex.norm_pow,
      pow_le_one_iff_of_nonneg (norm_nonneg z) (Nat.ne_of_gt hn), mem_closedBall_zero_iff]
  rw [hdisc, Metric.isPreconnected_closedBall.connectedComponentIn
    (Metric.mem_closedBall_self zero_le_one)]
  apply (ENNReal.toReal_eq_toReal_iff' Metric.isBounded_closedBall.ediam_ne_top (by simp)).mp
  rw [← Metric.diam, Metric.diam_closedBall_eq _ zero_le_one, mul_one, ENNReal.toReal_ofNat]

end MathlibExt.Analysis.ErdosProblem1048Wanted
