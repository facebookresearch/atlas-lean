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
The Meta notice covers only adaptation and integration changes.
Original upstream code retains its original notice and license above.
-/

module

/-
# Binomial sums and supercongruences

Reference-guided adaptation of the upstream Formal Conjectures statements.
Mathematical source: https://oeis.org/A179524. Targets below are propositions, with no proofs claimed.

Original mathematical references and credits:
- [A179524](https://oeis.org/A179524)
- Z.-W. Sun, "Open Conjectures on Congruences", arXiv preprint
  [arXiv:0911.5665](https://arxiv.org/abs/0911.5665) [math.NT], 2009-2011.

Upstream mathematical credits:
- _Zhi-Wei Sun_, Jul 01 2010

OEIS entry credits: _Zhi-Wei Sun_, Jul 17 2010
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA179524Wanted

/-- a(n) = ∑_{k=0}^{n} (−4)^k C(n,k)² C(n−k,k)², the sequence OEIS A179524. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2

/-- Zhi-Wei Sun, July 1, 2010. Source clause 1: for every prime p ≡ 1 or 9 (mod 20) and all integers
x, y with p = x² + 5y², ∑_{k<p} a(k) ≡ 4x² − 2p (mod p²). -/
def splitResidueCongruence : Prop :=
  ∀ (p : ℕ) (_hp : p.Prime)
    (_h_mod : (p : ℤ) ≡ 1 [ZMOD 20] ∨ (p : ℤ) ≡ 9 [ZMOD 20])
    (x y : ℤ) (_h_sq : (p : ℤ) = x ^ 2 + 5 * y ^ 2),
    ∑ k ∈ Finset.range p, a k ≡ 4 * x ^ 2 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2]

/-- Zhi-Wei Sun, July 1, 2010. Source clause 1: for every prime p ≡ 1 or 9 (mod 20) and all integers
x, y with p = x² + 5y², ∑_{k<p} a(k) ≡ 4x² − 2p (mod p²).

Moved from `OpenConjectures/NumberTheory/OeisA179524`. -/
public theorem_wanted splitResidueCongruence_holds : splitResidueCongruence

/-- Zhi-Wei Sun, July 1, 2010. Source clause 2: for every prime p ≡ 3 or 7 (mod 20) and all integers
x, y with 2p = x² + 5y², ∑_{k<p} a(k) ≡ 2x² − 2p (mod p²). -/
def doubledPrimeCongruence : Prop :=
  ∀ (p : ℕ) (_hp : p.Prime)
    (_h_mod : (p : ℤ) ≡ 3 [ZMOD 20] ∨ (p : ℤ) ≡ 7 [ZMOD 20])
    (x y : ℤ) (_h_sq : 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2),
    ∑ k ∈ Finset.range p, a k ≡ 2 * x ^ 2 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2]

/-- Zhi-Wei Sun, July 1, 2010. Source clause 2: for every prime p ≡ 3 or 7 (mod 20) and all integers
x, y with 2p = x² + 5y², ∑_{k<p} a(k) ≡ 2x² − 2p (mod p²).

Moved from `OpenConjectures/NumberTheory/OeisA179524`. -/
public theorem_wanted doubledPrimeCongruence_holds : doubledPrimeCongruence

/-- Zhi-Wei Sun, July 1, 2010. Source clause 3: for every prime p ≡ 11, 13, 17 or 19 (mod 20),
∑_{k<p} a(k) ≡ 0 (mod p²). -/
def inertResidueCongruence : Prop :=
  ∀ (p : ℕ) (_hp : p.Prime)
    (_h_mod : (p : ℤ) ≡ 11 [ZMOD 20] ∨ (p : ℤ) ≡ 13 [ZMOD 20] ∨
      (p : ℤ) ≡ 17 [ZMOD 20] ∨ (p : ℤ) ≡ 19 [ZMOD 20]),
    ∑ k ∈ Finset.range p, a k ≡ 0 [ZMOD (p : ℤ) ^ 2]

/-- Zhi-Wei Sun, July 1, 2010. Source clause 3: for every prime p ≡ 11, 13, 17 or 19 (mod 20),
∑_{k<p} a(k) ≡ 0 (mod p²).

Moved from `OpenConjectures/NumberTheory/OeisA179524`. -/
public theorem_wanted inertResidueCongruence_holds : inertResidueCongruence

/-- Zhi-Wei Sun, July 1, 2010. Source clause 4: for every n ≥ 1, n divides ∑_{k<n} (20k + 17)
a(k). -/
def weightedSumDivisibility : Prop :=
  ∀ (n : ℕ) (_hn : 1 ≤ n),
    (n : ℤ) ∣ ∑ k ∈ Finset.range n, ((20 * (k : ℤ) + 17) * a k)

/-- Zhi-Wei Sun, July 1, 2010. Source clause 4: for every n ≥ 1, n divides ∑_{k<n} (20k + 17)
a(k).

Moved from `OpenConjectures/NumberTheory/OeisA179524`. -/
public theorem_wanted weightedSumDivisibility_holds : weightedSumDivisibility

/-- Zhi-Wei Sun, July 1, 2010. Source clause 5: for every odd prime p, ∑_{k<p} (20k + 17) a(k) ≡
p(10(−1/p) + 7) (mod p²), with (−1/p) the Legendre symbol. -/
def weightedPrimeCongruence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_hp2 : p ≠ 2),
    (∑ k ∈ Finset.range p, ((20 * (k : ℤ) + 17) * a k)) ≡
      (p : ℤ) * (10 * legendreSym p (-1) + 7) [ZMOD (p : ℤ) ^ 2]

/-- Zhi-Wei Sun, July 1, 2010. Source clause 5: for every odd prime p, ∑_{k<p} (20k + 17) a(k) ≡
p(10(−1/p) + 7) (mod p²), with (−1/p) the Legendre symbol.

Moved from `OpenConjectures/NumberTheory/OeisA179524`. -/
public theorem_wanted weightedPrimeCongruence_holds : weightedPrimeCongruence

end MathlibExt.NumberTheory.OeisA179524Wanted
