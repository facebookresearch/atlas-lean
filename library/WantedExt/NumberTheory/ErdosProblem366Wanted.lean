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

public import MathlibExt.NumberTheory.KFull
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Consecutive full numbers

Source: https://www.erdosproblems.com/366 (archived page edited 16 July 2026).
[Er76d, p.31], [ErGr80, p.68]; original source bibliography and credits are
retained in SOURCE-CONTEXT.md. Each proposition denotes the affirmative case
of a yes/no question and supplies no answer or affirmative conjectural belief.

The main question asks for 2-full n followed by 3-full n+1. The source calls
the existence of consecutive 3-full numbers the weaker question. The historical
uniqueness claim about the reversed 3-full/2-full pair (8,9) is refuted by
(12167,12168), already known to Golomb [Go70], and is excluded as an open target.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15468):

* https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/366.lean
-/

namespace MathlibExt.NumberTheory.ErdosProblem366Wanted

/-- Affirmative case of the question whether a positive 2-full number has a 3-full successor. -/
def two_full_successor_three_full_exists : Prop :=
  ∃ n : ℕ, 0 < n ∧ Nat.IsKFull 2 n ∧ Nat.IsKFull 3 (n + 1)

/-- Affirmative case of the question whether a positive 2-full number has a 3-full successor.

Moved from `OpenConjectures/NumberTheory/ErdosProblem366`. -/
public theorem_wanted two_full_successor_three_full_exists_holds : two_full_successor_three_full_exists

/-- Affirmative case of the question whether two consecutive positive numbers are 3-full. -/
def consecutive_three_full_numbers_exist : Prop :=
  ∃ n : ℕ, 0 < n ∧ Nat.IsKFull 3 n ∧ Nat.IsKFull 3 (n + 1)

/-- Affirmative case of the question whether two consecutive positive numbers are 3-full.

Moved from `OpenConjectures/NumberTheory/ErdosProblem366`. -/
public theorem_wanted consecutive_three_full_numbers_exist_holds : consecutive_three_full_numbers_exist

end MathlibExt.NumberTheory.ErdosProblem366Wanted
