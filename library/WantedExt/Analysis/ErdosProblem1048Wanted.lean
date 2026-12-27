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

/-
# Erdős Problem 1048
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ErdosProblem1048
public import MathlibExt.Analysis.ErdosProblem1048.PositiveLeOne

@[expose] public section

open Filter Polynomial

namespace MathlibExt.Analysis.ErdosProblem1048Wanted

/-! Source record `FC-ErdosProblem1048`, ported from FormalConjectures
`ErdosProblems/1048.lean` (`theorem erdos_1048` and its six variants)
and checked against erdosproblems.com/1048. The refutation for the full range is proved in
`MathlibExt.Analysis.ErdosProblem1048.Refutation`. The positive result for the strict sublevel set is
proved in `MathlibExt.Analysis.ErdosProblem1048.PositiveLeOne`. The remaining three targets concern
closed sublevel sets. -/

/-- The statement that for `0 ≤ r ≤ 1 / 2`, every monic polynomial of positive degree whose roots
`z` all satisfy `‖z‖ ≤ r` has the component containing `0` of its closed unit sublevel set of
diameter at least `2`. -/
def positiveLeHalf : Prop :=
  ∀ (r : ℝ) (_hr₀ : 0 ≤ r) (_hr₁ : r ≤ 1 / 2) (f : ℂ[X])
    (_hmonic : f.Monic) (_hdeg : f.degree ≥ 1) (_hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r),
    2 ≤ Metric.ediam (connectedComponentIn (levelSet f) 0)

/-- The statement that for `1 / 2 < r ≤ (√5 - 1) / 2`, every monic polynomial of positive degree
whose roots `z` all satisfy `‖z‖ ≤ r` has the component containing `0` of its closed unit sublevel
set of diameter greater than `1 / r`. -/
def positiveMidLower : Prop :=
  ∀ (r : ℝ) (_hr₀ : 1 / 2 < r)
    (_hr₁ : r ≤ (Real.sqrt 5 - 1) / 2) (f : ℂ[X]) (_hmonic : f.Monic)
    (_hdeg : f.degree ≥ 1) (_hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r),
    ENNReal.ofReal (1 / r) < Metric.ediam (connectedComponentIn (levelSet f) 0)

/-- The statement that for `(√5 - 1) / 2 ≤ r ≤ 1`, every monic polynomial of positive degree whose
roots `z` all satisfy `‖z‖ ≤ r` has the component containing `0` of its closed unit sublevel set of
diameter greater than `2 - r ^ 2`. -/
def positiveMidUpper : Prop :=
  ∀ (r : ℝ) (_hr₀ : (Real.sqrt 5 - 1) / 2 ≤ r)
    (_hr₁ : r ≤ 1) (f : ℂ[X]) (_hmonic : f.Monic) (_hdeg : f.degree ≥ 1)
    (_hroots : ∀ z ∈ f.roots, ‖z‖ ≤ r),
    ENNReal.ofReal (2 - r ^ 2) < Metric.ediam (connectedComponentIn (levelSet f) 0)

/--
**The diameter-`2` bound for `0 ≤ r ≤ 1 / 2`.** This is the statement that for `0 ≤ r ≤ 1 / 2`,
every monic polynomial of positive degree whose roots `z` all satisfy `‖z‖ ≤ r` has the component
containing `0` of its closed unit sublevel set of diameter at least `2`. Source: Pommerenke [Po61],
per erdosproblems.com/1048, https://www.erdosproblems.com/1048. Moved from
`OpenConjectures/Analysis/ErdosProblem1048`.
-/
public theorem_wanted positiveLeHalf_holds : positiveLeHalf

/--
**The `1 / r` bound for `1 / 2 < r ≤ (√5 - 1) / 2`.** This is the statement that for
`1 / 2 < r ≤ (√5 - 1) / 2`, every monic polynomial of positive degree whose roots `z` all satisfy
`‖z‖ ≤ r` has the component containing `0` of its closed unit sublevel set of diameter greater than
`1 / r`. Source: Pommerenke [Po61], per erdosproblems.com/1048, https://www.erdosproblems.com/1048.
Moved from `OpenConjectures/Analysis/ErdosProblem1048`.
-/
public theorem_wanted positiveMidLower_holds : positiveMidLower

/--
**The `2 - r ^ 2` bound for `(√5 - 1) / 2 ≤ r ≤ 1`.** This is the statement that for
`(√5 - 1) / 2 ≤ r ≤ 1`, every monic polynomial of positive degree whose roots `z` all satisfy
`‖z‖ ≤ r` has the component containing `0` of its closed unit sublevel set of diameter greater than
`2 - r ^ 2`. Source: Pommerenke [Po61], per erdosproblems.com/1048,
https://www.erdosproblems.com/1048. Moved from `OpenConjectures/Analysis/ErdosProblem1048`.
-/
public theorem_wanted positiveMidUpper_holds : positiveMidUpper

end MathlibExt.Analysis.ErdosProblem1048Wanted
