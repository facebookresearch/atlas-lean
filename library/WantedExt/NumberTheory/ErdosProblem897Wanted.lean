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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.LiminfLimsup
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Restricted additive arithmetic functions

Sources: https://www.erdosproblems.com/897 and the cited Erdős–Wirsing problem
[Er72, p. 85]. E. Wirsing, A characterization of log n as an additive arithmetic
function, Symposia Math. (1970), 45–57; Additive and completely additive functions
with restricted growth, Recent progress in analytic number theory, Vol. 2
(Durham, 1979), 231–280 (1981). Full original bibliography, URLs and credits are
retained in SOURCE-CONTEXT.md.

Erdős suggested both alternative prime-power laws as simplifications.
Terence Tao's forum post 2444, dated 26 December 2025,
https://www.erdosproblems.com/forum/discuss/897#post-2444,
distinguishes the known counterexample from these restricted models. This
comment is not a complete survey of later work and does not establish
present-day openness. The cited evidence includes no resolution of the
restricted variants. This proposition denotes the affirmative case and
supplies no answer. It covers functions satisfying either law, so a
counterexample under either law would refute the target. Equivalently, the
target requires the result separately under each law: a conjunction of two
universal cases, with no simultaneous-law requirement on one function.

Prime-power exponents are positive. Including exponent 0 in the first law
would force f(p) = f(1) = 0 and contradict unboundedness. The ratio is cofinally
unbounded in the magnitude of the prime powers. Its log denominator is positive.
The signed successive difference is normalized by log n; exceptional n = 0, 1
are outside the eventual domain. The quotient companion is held separately
because its inherited extra nonvanishing hypothesis lacks mathematical-source support.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15487):

* https://archivara.org/paper/df04f023-6ef0-4c52-bd12-18cdaa8f0741
* https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/897.lean
* https://github.com/plby/lean-proofs/blob/main/src/v4.24.0/ErdosProblems/Erdos897.lean
-/

namespace MathlibExt.NumberTheory.ErdosProblem897Wanted

/-- Additivity on positive coprime natural arguments. -/
def AdditiveOnPositiveCoprime (f : ℕ → ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a * b) = f a + f b

/-- Cofinal unboundedness of the ratio to log over genuine positive-exponent prime powers. -/
def PrimePowerLogRatioUnbounded (f : ℕ → ℝ) : Prop :=
  ∀ (B : ℝ) (N : ℕ), ∃ p k : ℕ,
    p.Prime ∧ 0 < k ∧ N ≤ p ^ k ∧ B ≤ f (p ^ k) / Real.log (p ^ k : ℕ)

/-- Every `f : ℕ → ℝ` that is additive on positive coprime arguments, whose ratio
`f (p ^ k) / log (p ^ k)` is unbounded above on prime powers `p ^ k` (with `p` prime and `k ≥ 1`),
and which satisfies `f (p ^ k) = f p` for all primes `p` and `k ≥ 1`, or `f (p ^ k) = k * f p` for
all primes `p` and `k ≥ 1`, has `limsup_{n → ∞} (f (n + 1) - f n) / log n = +∞`. This is the
affirmative answer to the restricted question; either law alone suffices for the conclusion. -/
def restricted_additive_difference_limsup : Prop :=
  ∀ f : ℕ → ℝ, AdditiveOnPositiveCoprime f → PrimePowerLogRatioUnbounded f →
    ((∀ k p : ℕ, 0 < k → p.Prime → f (p ^ k) = f p) ∨
      (∀ k p : ℕ, 0 < k → p.Prime → f (p ^ k) = (k : ℝ) * f p)) →
    Filter.atTop.limsup (fun n : ℕ =>
      (((f (n + 1) - f n) / Real.log n : ℝ) : EReal)) = ⊤

/-- Every `f : ℕ → ℝ` that is additive on positive coprime arguments, whose ratio
`f (p ^ k) / log (p ^ k)` is unbounded above on prime powers `p ^ k` (with `p` prime and `k ≥ 1`),
and which satisfies `f (p ^ k) = f p` for all primes `p` and `k ≥ 1`, or `f (p ^ k) = k * f p` for
all primes `p` and `k ≥ 1`, has `limsup_{n → ∞} (f (n + 1) - f n) / log n = +∞`. This is the
affirmative answer to the restricted question; either law alone suffices for the conclusion.

Moved from `OpenConjectures/NumberTheory/ErdosProblem897`. -/
public theorem_wanted restricted_additive_difference_limsup_holds : restricted_additive_difference_limsup

end MathlibExt.NumberTheory.ErdosProblem897Wanted
