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
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Integer sums of three cubes

Source: https://en.wikipedia.org/wiki/Sums_of_three_cubes, archived revision
https://en.wikipedia.org/w/index.php?oldid=1386184396.
The necessary residue obstruction is elementary; sufficiency is the open
content of the stated equivalence. Integer cubes may be positive, zero or
negative. No proof of the equivalence is supplied here.
All original bibliography, mathematical URLs and credits: SOURCE-CONTEXT.md.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15480):

* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/fc100open/Isolated/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/fc100open/Sources/Wikipedia/SumOfThreeCubes.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/Wikipedia/SumOfThreeCubes.lean
* https://math.stackexchange.com/q/4480969
* https://mathoverflow.net/a/100324
* https://mathoverflow.net/users/10909/david-feldman
-/

namespace MathlibExt.NumberTheory.SumOfThreeCubesIffWanted

/-- An integer represented as a sum of three integer cubes, allowing zeros and negative values. -/
def IsSumOfThreeCubes (n : ℤ) : Prop :=
  ∃ x y z : ℤ, n = x ^ 3 + y ^ 3 + z ^ 3

/-- An integer is a sum of three integer cubes if and only if it is not congruent to 4 or 5
modulo 9. -/
def three_integer_cubes_iff_allowed_residue : Prop :=
  ∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬ (Int.ModEq 9 n 4 ∨ Int.ModEq 9 n 5)

/-- An integer is a sum of three integer cubes if and only if it is not congruent to 4 or 5
modulo 9.

Moved from `OpenConjectures/NumberTheory/SumOfThreeCubesIff`. -/
public theorem_wanted three_integer_cubes_iff_allowed_residue_holds : three_integer_cubes_iff_allowed_residue

end MathlibExt.NumberTheory.SumOfThreeCubesIffWanted
