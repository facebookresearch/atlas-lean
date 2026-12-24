/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1047.lean` (google-deepmind/formal-conjectures, commit
1743add1b050bbae87257794a29f68ad2d7d6df8):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Connected.Basic
public import MathlibExt.Analysis.NonconvexPolynomialSublevelComponent

@[expose] public section

open Polynomial Set Complex

namespace MathlibExt.Analysis.ErdosProblem1047Wanted

/-- The strict sublevel set `{ z: |f(z)| < c }` of a polynomial `f ∈ ℂ[x]`. -/
def strictSublevelSet (f : ℂ[X]) (c : ℝ) : Set ℂ := {z : ℂ | ‖f.eval z‖ < c}

/-- **Goodman's non-convex sublevel set.**
The statement that the strict sublevel set

$$\Big\{ z \in \mathbb{C} : \big|(z^2 + 1)(z - 2)^2\big| < \frac{5^{3/2}}{4} \Big\}$$

has exactly $3$ connected components, and at least one of them is not convex.

Source: Per Erdős Problems #1047 (erdosproblems.com/1047, https://www.erdosproblems.com/1047,
read 28 November 2026), A. W. Goodman [Go66] proved that one of the three components of
$\{ z : |(z^2 + 1)(z - 2)^2| < 5^{3/2}/4 \}$ is not convex. -/
def goodman : Prop :=
  (componentsIn (strictSublevelSet ((X ^ 2 + 1) * (X - C 2) ^ 2)
      ((5 : ℝ) ^ ((3 : ℝ) / 2) / 4))).ncard = 3 ∧
    ∃ t ∈ componentsIn (strictSublevelSet ((X ^ 2 + 1) * (X - C 2) ^ 2)
      ((5 : ℝ) ^ ((3 : ℝ) / 2) / 4)), ¬ Convex ℝ t

end MathlibExt.Analysis.ErdosProblem1047Wanted
