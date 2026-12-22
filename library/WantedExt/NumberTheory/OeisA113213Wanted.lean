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
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Batteries.Util.ProofWanted

/-!
# OEIS A113213

Source: https://oeis.org/A113213
Attribution: Thomas Ordowski (2015); sequence: Zak Seidov.

Thomas Ordowski conjectured that a(n) = O(n³) (OEIS A113213, comment of 20 April 2015). The
sequence's definition presumes that some m makes 2^n − m and 2^n + m both prime; as `a n` is 0 when
none does, the target also requires such an m for every large enough n.

-/

@[expose] public section
namespace MathlibExt.NumberTheory.OeisA113213Wanted
/-- The least m ≤ 2^n such that 2^n − m and 2^n + m are both prime (OEIS A113213's a(n)), or 0 when
there is none; no m > 2^n qualifies, since 2^n − m is then 0. -/
def a (n : ℕ) : ℕ :=
  let s := (List.range (2 ^ n + 1)).filter (fun m => (2 ^ n - m).Prime ∧ (2 ^ n + m).Prime)
  s.headD 0
/-- Ordowski's conjecture (OEIS A113213, 2015): for every large enough n some m makes 2^n − m and
2^n + m both prime, and the least such m, a(n), is O(n³). -/
def cubicPrimeGapBound : Prop :=
  (Filter.Eventually (fun n : ℕ => ∃ m, (2 ^ n - m).Prime ∧ (2 ^ n + m).Prime)
    Filter.atTop) ∧
    (Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (n ^ 3 : ℝ)))

/-- Ordowski's conjecture (OEIS A113213, 2015): for every large enough n some m makes 2^n − m and
2^n + m both prime, and the least such m, a(n), is O(n³).

Moved from `OpenConjectures/NumberTheory/OeisA113213`. -/
public theorem_wanted cubicPrimeGapBound_holds : cubicPrimeGapBound
end MathlibExt.NumberTheory.OeisA113213Wanted
