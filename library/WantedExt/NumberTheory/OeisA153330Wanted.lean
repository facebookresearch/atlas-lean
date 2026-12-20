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
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import MathlibExt.NumberTheory.Collatz
public import Batteries.Util.ProofWanted

/-!
# OEIS A153330

Source: https://oeis.org/A153330
Attribution: Ya-Ping Lu (2024); sequence: Ian Kent (2008).

The signed difference is undefined if either Collatz orbit does not terminate.
The coefficient-representation and signed-ratio claims are withheld because their
source conventions require clarification.

For the majority claim, more than half means lower natural density
strictly greater than one half, following the upstream interpretation.
Undefined differences contribute no zero occurrence.

-/

@[expose] public section
open Filter
open scoped Topology
namespace MathlibExt.NumberTheory.OeisA153330Wanted
open Classical in
/-- For `n ≥ 1`, `a n = some (T (n + 1) - T n)` in `ℤ`, where `T n` is the total Collatz stopping
time `Nat.collatzStoppingTime n` (OEIS A006577); `a n = none` when `n = 0` or either stopping time
is undefined. -/
noncomputable def a (n : ℕ) : Option ℤ :=
  if n = 0 then none
  else
    match Nat.collatzStoppingTime (n + 1), Nat.collatzStoppingTime n with
    | some s2, some s1 => some ((s2 : ℤ) - (s1 : ℤ))
    | _, _ => none
/-- Positive indices with the given defined signed Collatz stopping-time difference. -/
def indices (v : ℤ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ a n = some v}
/-- Ya-Ping Lu's Conjecture 1 in OEIS A153330 (May 04 2024), "More than half of the terms are 0",
read as lower density: liminf_{N → ∞} #{1 ≤ i ≤ N : a i = some 0} / N > 1/2. -/
def zerosMajority : Prop :=
  1 / 2 < Filter.atTop.liminf (fun n : ℕ ↦
    (((Finset.Icc 1 n).filter (fun i ↦ a i = some 0)).card : ℝ) / (n : ℝ))

/-- Ya-Ping Lu's Conjecture 1 in OEIS A153330 (May 04 2024), "More than half of the terms are 0",
read as lower density: liminf_{N → ∞} #{1 ≤ i ≤ N : a i = some 0} / N > 1/2.

Moved from `OpenConjectures/NumberTheory/OeisA153330`. -/
public theorem_wanted zerosMajority_holds : zerosMajority
/-- Among indices `n ≥ 1`, `a n = some 1` exactly for `n = 1`, `a n = some 6` exactly for `n = 2`,
`a n = some 16` exactly for `n = 8`, and `a n = some 3` exactly for `n ∈ {4, 5}`: Ya-Ping Lu's
Conjecture 2 in OEIS A153330 (May 04 2024). -/
def exceptionalOccurrences : Prop :=
  indices 1 = {1} ∧
  indices 6 = {2} ∧
  indices 16 = {8} ∧
  indices 3 = {4, 5}

/-- Among indices `n ≥ 1`, `a n = some 1` exactly for `n = 1`, `a n = some 6` exactly for `n = 2`,
`a n = some 16` exactly for `n = 8`, and `a n = some 3` exactly for `n ∈ {4, 5}`: Ya-Ping Lu's
Conjecture 2 in OEIS A153330 (May 04 2024).

Moved from `OpenConjectures/NumberTheory/OeisA153330`. -/
public theorem_wanted exceptionalOccurrences_holds : exceptionalOccurrences

end MathlibExt.NumberTheory.OeisA153330Wanted
