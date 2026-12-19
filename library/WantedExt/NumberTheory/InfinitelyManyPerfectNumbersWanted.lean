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

public import Mathlib.NumberTheory.Divisors
public import Batteries.Util.ProofWanted

/-!
# Infinitely many perfect numbers

A perfect number is positive and equals the sum of its proper positive divisors.
The statement concerns all perfect numbers. The Euclid–Euler correspondence
concerns even perfect numbers and supplies no equivalence here with the infinitude
of Mersenne primes. The retrieved encyclopedic references describe the infinitude
question as open.

References and upstream attribution:

* problem_source: Tyler Ross, A Perfect Number Generalization and Some Euclid-Euler Type
  Results, Journal of Integer Sequences 27 (2024), Article 24.7.5
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Ross/ross3.pdf
* problem_source: Wikipedia, Perfect number
  https://en.wikipedia.org/w/index.php?title=Perfect_number&oldid=1373568535
* https://github.com/google-deepmind/formal-conjectures/blob/0a8b856c01b3911c52174ea4d0944097bd398bf7/FormalConjectures/Wikipedia/PerfectNumbers.lean
-/

@[expose] public section

namespace MathlibExt.NumberTheory.InfinitelyManyPerfectNumbersWanted

/-- The set of natural perfect numbers is infinite. -/
def conjecture : Prop :=
  Set.Infinite {n : ℕ | n.Perfect}

/-- The set of natural perfect numbers is infinite.

Moved from `OpenConjectures/NumberTheory/InfinitelyManyPerfectNumbers`. -/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.InfinitelyManyPerfectNumbersWanted
