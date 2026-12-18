/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.AdaptiveGroupSplitting
import all MathlibExt.Combinatorics.Coding.AdaptiveGroupSplitting

/-!
# Adaptive group splitting on a padded population

Five candidates in two blocks leave three unused positions at the end. The trace checks
that a positive answer opens only its own subtree and that padding cannot create a marked item.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace AdaptiveGroupSplittingTest

open MathlibExt.Combinatorics.Coding.AdaptiveGroupSplitting

/-- **Realized trace at the padded boundary.**
For five individuals, two initial blocks and hidden set $\{4\}$, the first test is negative.
All further queries lie in the second block. In particular the two empty pools are negative,
and the returned set contains only individual $4$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.7, Exercise 22.1, p. 429 (specific diagnostic chosen here). -/
theorem padded_trace : recover 2 (poolTest ({4} : Finset (Fin 5))) =
    ({4}, [{0, 1, 2, 3}, {4}, {4}, {4}, ∅, ∅]) := by decide +kernel

-- A negative root has no descendant queries.
example : recover 2 (poolTest (∅ : Finset (Fin 5))) =
    (∅, [{0, 1, 2, 3}, {4}]) := by decide +kernel

-- Every root is already a singleton when the budget equals the population.
example : recover 3 (poolTest (Finset.univ : Finset (Fin 3))) =
    (Finset.univ, [{0}, {1}, {2}]) := by decide +kernel

-- For N = d = 0, no oracle call is needed.
example : recover 0 (poolTest (∅ : Finset (Fin 0))) = (∅, []) := by decide +kernel

-- With the same number of marked items, a shared prefix changes the number of actual queries.
example : (recover 3 (poolTest ({0, 1} : Finset (Fin 9)))).2.length = 7 ∧
    (recover 3 (poolTest ({1, 2} : Finset (Fin 9)))).2.length = 9 := by decide +kernel

end AdaptiveGroupSplittingTest
