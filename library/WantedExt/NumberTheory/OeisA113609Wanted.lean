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
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Prime.Defs
public import Batteries.Util.ProofWanted

/-!
# OEIS A113609

Source: https://oeis.org/A113609
Attribution: Reinhard Zumkeller (2006).

-/

@[expose] public section
namespace MathlibExt.NumberTheory.OeisA113609Wanted
/-- The source convention includes one as well as standard positive prime powers. -/
def IsPrimePowerOrOne (n : ℕ) : Prop := n = 1 ∨ IsPrimePow n
instance instDecidableIsPrimePowerOrOne (n : ℕ) : Decidable (IsPrimePowerOrOne n) := by
  simp only [IsPrimePowerOrOne]
  exact instDecidableOr

/-- Zumkeller's conjecture (OEIS A113609), in the form "there are more (but not < 10^6)": some q ≥
10^6 has q and q + 2 both prime powers and neither of them prime. -/
def furtherCompositePrimePowerPair : Prop :=
  ∃ q ≥ 1000000,
    IsPrimePowerOrOne q ∧ IsPrimePowerOrOne (q + 2) ∧
    ¬ q.Prime ∧ ¬ (q + 2).Prime

/-- Zumkeller's conjecture (OEIS A113609), in the form "there are more (but not < 10^6)": some q ≥
10^6 has q and q + 2 both prime powers and neither of them prime.

Moved from `OpenConjectures/NumberTheory/OeisA113609`. -/
public theorem_wanted furtherCompositePrimePowerPair_holds : furtherCompositePrimePowerPair
end MathlibExt.NumberTheory.OeisA113609Wanted
