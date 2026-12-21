/-
Copyright 2025 The Formal Conjectures Authors.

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

/- The Meta notice covers integration changes; the original notice covers upstream code. -/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Prime.Nth
public import Batteries.Util.ProofWanted

/-!
# Andrica’s prime-gap conjecture

For consecutive primes, the difference of their real square roots is strictly less than one.
`Nat.nth Nat.Prime` is zero based: index zero is 2. Thus all source indices n ≥ 1
are represented, with explicit natural-to-real casts. The retrieved encyclopedic
references present the statement as a conjecture; no complete literature clearance is claimed.

References and upstream attribution:

* problem_source: Dorin Andrica, Note on a conjecture in prime number theory, Studia
  Universitatis Babeș–Bolyai Mathematica 31 (1986), no. 4, 44–48
* problem_source: Andrica's conjecture, Wikipedia
  https://en.wikipedia.org/wiki/Andrica%27s_conjecture
* https://github.com/google-deepmind/formal-conjectures/blob/8323e878b83fcd7f4a448256069352a265460d75/FormalConjectures/Wikipedia/Andrica.lean
-/

@[expose] public section

namespace MathlibExt.NumberTheory.AndricaPrimeGapConjectureWanted

/-- Every consecutive pair of primes satisfies Andrica’s strict square-root bound. -/
def conjecture : Prop :=
  ∀ k : ℕ,
    Real.sqrt (((k + 1).nth Nat.Prime : ℕ) : ℝ) -
      Real.sqrt ((k.nth Nat.Prime : ℕ) : ℝ) < 1

/-- Every consecutive pair of primes satisfies Andrica’s strict square-root bound.

Moved from `OpenConjectures/NumberTheory/AndricaPrimeGapConjecture`. -/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.AndricaPrimeGapConjectureWanted
