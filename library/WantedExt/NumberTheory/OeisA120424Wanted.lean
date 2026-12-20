/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice covers integration and adaptation changes.
Upstream portions retain the notices and license terms above.
-/

module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Batteries.Util.ProofWanted

/-!
# OEIS A120424

Source: https://oeis.org/A120424
Attribution: Reed Kelly (2006); Tom Adamczewski, OEIS Open: How many conjectures can language
models turn into theorems?, arXiv:2608.11941 (2026), Appendix A, p. 13. The paper refutes
simultaneous truth of the two possibilities, not either individually.

-/

@[expose] public section
open scoped Topology
namespace MathlibExt.NumberTheory.OeisA120424Wanted
/-- Halve an even natural value, leaving an odd value unchanged. -/
def f (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else x
/-- Start with one and three; add the preceding values after halving each even value. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | n + 2 => f (a (n + 1)) + f (a n)
/-- If `a n → ∞` as `n → ∞`, then the proportion of even terms among `a 0, …, a (n - 1)` tends to
`1/2`. -/
def evenTermsHalfDensity : Prop :=
  Filter.Tendsto a Filter.atTop Filter.atTop →
  Filter.Tendsto (fun n : ℕ => ((Finset.filter (fun k => a k % 2 = 0)
    (Finset.range n)).card : ℝ) / (n : ℝ))
    Filter.atTop (nhds (1 / 2 : ℝ))

/-- If `a n → ∞` as `n → ∞`, then the proportion of even terms among `a 0, …, a (n - 1)` tends to
`1/2`.

Moved from `OpenConjectures/NumberTheory/OeisA120424`. -/
public theorem_wanted evenTermsHalfDensity_holds : evenTermsHalfDensity
/-- If `a n → ∞` as `n → ∞`, then `a (n + 1)` and `a n` differ by `1` for infinitely many `n`. -/
def unitDifferencesInfinite : Prop :=
  Filter.Tendsto a Filter.atTop Filter.atTop →
  Set.Infinite {n : ℕ | a (n + 1) = a n + 1 ∨ a n = a (n + 1) + 1}

/-- If `a n → ∞` as `n → ∞`, then `a (n + 1)` and `a n` differ by `1` for infinitely many `n`.

Moved from `OpenConjectures/NumberTheory/OeisA120424`. -/
public theorem_wanted unitDifferencesInfinite_holds : unitDifferencesInfinite
end MathlibExt.NumberTheory.OeisA120424Wanted
