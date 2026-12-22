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

public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Arithmetic parity sums associated with the classical theta function

Bruce C. Berndt, Raghavendra N. Bhat, Jeffrey L. Meyer, Likun Xie,
Alexandru Zaharescu, https://arxiv.org/abs/2501.03234v1, equations1.1/1.2
and Conjecture4.1. This version states the odd-prime cutoff k>5 explicitly.
The arithmetic sums use floor of the nonnegative rational hj/k and have
integer signs. Empty intervals at k=0 or1 give zero outside the target domain.
The defining formulas govern the sum; inaccurate numerical entries in the
archived table are not substituted for those formulas.
All original mathematical URLs, bibliography and credits: SOURCE-CONTEXT.md.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15471):

* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/fc100open/Isolated/Arxiv.%C2%AB2501.03234%C2%BB.conjecture_4_1.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/fc100open/Sources/Arxiv/2501.03234/ArithmeticSumS.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean
-/

namespace MathlibExt.NumberTheory.ThetaFunctionSumLowerBoundWanted

/-- `S(h, k) = ∑_{j = 1}^{k - 1} (-1) ^ (j + 1 + ⌊h j / k⌋)` in `ℤ`, equation (1.1) of the source;
it is `0` when `k ≤ 1`. -/
def arithmeticParitySum (h k : ℕ) : ℤ :=
  ∑ j ∈ Finset.Ico 1 k, (-1 : ℤ) ^ (j + 1 + ⌊(h * j : ℚ) / k⌋₊)

/-- S(k), the sum of S(h,k) for the range `1 ≤ h < k`, from equation1.2. -/
def totalArithmeticParitySum (k : ℕ) : ℤ :=
  ∑ h ∈ Finset.Ico 1 k, arithmeticParitySum h k

/-- Conjecture4.1 of the cited version: S(k)>k for every odd prime k>5. -/
def prime_arithmetic_parity_sum_exceeds_modulus : Prop :=
  ∀ k : ℕ, k.Prime → Odd k → 5 < k → (k : ℤ) < totalArithmeticParitySum k

/-- Conjecture4.1 of the cited version: S(k)>k for every odd prime k>5.

Moved from `OpenConjectures/NumberTheory/ThetaFunctionSumLowerBound`. -/
public theorem_wanted prime_arithmetic_parity_sum_exceeds_modulus_holds : prime_arithmetic_parity_sum_exceeds_modulus

end MathlibExt.NumberTheory.ThetaFunctionSumLowerBoundWanted
