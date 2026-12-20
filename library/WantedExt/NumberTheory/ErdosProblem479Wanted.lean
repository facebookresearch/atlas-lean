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

/-
Meta's notice applies only to the integration and adaptation changes: closed
proposition targets, source-supported domain repairs, names, imports and tests.
The original notices and license terms above retain their original scope.
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Finite.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Self-modulus exponential congruences

Graham's conjecture: https://www.erdosproblems.com/479; [ErGr80, p.96].
For every integer k≠1, are there infinitely many n with 2^n≡k (mod n)?
The proposition denotes this affirmative case without supplying an answer.
Negative k are included. The totalized modulus-zero case is equality and
adds at most one element, so it does not affect infinitude.
All original source bibliography and credits: SOURCE-CONTEXT.md.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15471):

* https://github.com/google-deepmind/formal-conjectures/blob/9e64bb9b3c01b6ac835a2a7042167ab72c4af11e/FormalConjectures/ErdosProblems/479.lean
-/

namespace MathlibExt.NumberTheory.ErdosProblem479Wanted

/-- For every integer `k ≠ 1`, there are infinitely many natural numbers `n` with
`2 ^ n ≡ k (mod n)`: the affirmative answer to Graham's question. -/
def infinitely_many_self_modulus_power_residues : Prop :=
  ∀ k : ℤ, k ≠ 1 → Set.Infinite {n : ℕ | Int.ModEq (n : ℤ) ((2 : ℤ) ^ n) k}

/-- For every integer `k ≠ 1`, there are infinitely many natural numbers `n` with
`2 ^ n ≡ k (mod n)`: the affirmative answer to Graham's question.

Moved from `OpenConjectures/NumberTheory/ErdosProblem479`. -/
public theorem_wanted infinitely_many_self_modulus_power_residues_holds : infinitely_many_self_modulus_power_residues

end MathlibExt.NumberTheory.ErdosProblem479Wanted
