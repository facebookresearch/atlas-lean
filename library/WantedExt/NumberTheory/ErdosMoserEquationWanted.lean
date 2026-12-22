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

/- The Meta notice covers integration changes; the original notice covers upstream code. -/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Batteries.Util.ProofWanted

/-!
# The Erdős–Moser equation

The Erdős–Moser conjecture states that the sum 1^k + ··· + (m−1)^k equals m^k only at (k,m) = (1,3),
for positive integers k and m. Both positivity guards are part of the statement. The retrieved
references describe this as a conjecture, rather than a proved uniqueness result.

References and upstream attribution:

* problem_source: Leo Moser, On the Diophantine equation 1^n + 2^n + 3^n + ... + (m−1)^n = m^n,
  Scripta Mathematica 19 (1953), 84–88
* problem_source: Bernd C. Kellner, On stronger conjectures that imply the Erdős–Moser
  conjecture, Journal of Number Theory 131(6) (2011), 1054–1061, DOI 10.1016/j.jnt.2011.01.004,
  arXiv:1003.1646
  https://doi.org/10.1016/j.jnt.2011.01.004
* https://github.com/google-deepmind/formal-conjectures/blob/2c817e975be7a95478b72a8429155ca568e1a3de/FormalConjectures/Wikipedia/ErdosMoser.lean
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.NumberTheory.ErdosMoserEquationWanted

/-- The sum of k-th powers of the positive integers strictly below m. -/
def powerSum (k m : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico 1 m, i ^ k

/-- The Erdős–Moser conjecture: the only solution of 1^k + ··· + (m−1)^k = m^k in positive integers
k, m is (k, m) = (1, 3). -/
def conjecture : Prop :=
  ∀ k m : ℕ, 0 < k → 0 < m → powerSum k m = m ^ k → k = 1 ∧ m = 3

/-- The Erdős–Moser conjecture: the only solution of 1^k + ··· + (m−1)^k = m^k in positive integers
k, m is (k, m) = (1, 3).

Moved from `OpenConjectures/NumberTheory/ErdosMoserEquation`. -/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.ErdosMoserEquationWanted
