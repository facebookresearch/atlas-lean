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
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.AlmostPrime
public import Batteries.Util.ProofWanted

/-!
# OEIS A114137

Source: https://oeis.org/A114137
Attribution: Jonathan Vos Post (2006).

-/

@[expose] public section
namespace MathlibExt.NumberTheory.OeisA114137Wanted
/-- The least odd semiprime greater than 2^n, minus 2^n (OEIS A114137's a(n)); a semiprime p q may
have p = q. -/
noncomputable def a (n : ℕ) : ℕ :=
  let m := 2 ^ n
  let s : Set ℕ := { s | s > m ∧ s.IsSemiprime ∧ Odd s }
  sInf s - m
/-- The affirmative answer to the question of OEIS A114137 "does 1 occur infinitely often?": a n = 1
for infinitely many n, that is, 2^n + 1 is an odd semiprime for infinitely many n. -/
def unitGapsInfinite : Prop :=
  Set.Infinite {n : ℕ | a n = 1}

/-- The affirmative answer to the question of OEIS A114137 "does 1 occur infinitely often?": a n = 1
for infinitely many n, that is, 2^n + 1 is an odd semiprime for infinitely many n.

Moved from `OpenConjectures/NumberTheory/OeisA114137`. -/
public theorem_wanted unitGapsInfinite_holds : unitGapsInfinite
end MathlibExt.NumberTheory.OeisA114137Wanted
