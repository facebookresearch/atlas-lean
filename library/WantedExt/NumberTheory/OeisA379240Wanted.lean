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
The Meta notice covers integration/adaptation changes and freshly written documentation.
Original software notices retain their own scope; no software license is assigned to
website or paper prose. Exact source excerpts are kept in private review evidence.
-/

module

public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Defs
public import Mathlib.Data.Sum.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Primorial defects and restricted growth labels

The archived OEIS conjecture compares two first-occurrence label sequences.
The primorial logarithm and exponential use the mathematical definitions in
A376418, revision 29; they are not fitted to its finite examples. The inherited
count of divisors k^k is a different function and is replaced. The source also
reports that a published disproof used that misinterpretation; this record
makes no claim to verify that disproof or establish present-day openness.

Duplicate removal keeps first appearances, as required by lexicographic
minimality. All claimed indices are positive. The zero conventions are explicit
extensions. Credits, bibliography and literal source URLs: `SOURCE-CONTEXT.md`.

Statement sources, from the module's former `PROVIDER-SOURCES.md`, `SOURCE-CONTEXT.md` (kept in pull request #15687):

* https://oeis.org/A003415
* http://doi.baspress.com/pdf-journal/Comptes%20Rendus_4_2013/4_2013_4.pdf
* http://gdz.sub.uni-goettingen.de/dms/resolveppn/?PPN=GDZPPN002113260
* http://www.math.unm.edu/~buium
* http://www.mathos.unios.hr/mc/index.php/mc/article/view/3206
* http://zbmath.org/?q=an:42.0209.02
* https://arxiv.org/abs/2201.12453
* https://cs.uwaterloo.ca/journals/JIS/VOL15/Kovic/kovic4.html
* https://cs.uwaterloo.ca/journals/JIS/VOL15/Oller/oller5.html
* https://cs.uwaterloo.ca/journals/JIS/VOL16/Tossavainen/tossavainen4.html
* https://cs.uwaterloo.ca/journals/JIS/VOL19/Tossavainen/tossa6.html
* https://cs.uwaterloo.ca/journals/JIS/VOL6/Ufnarovski/ufnarovski.html
* https://doi.org/10.1006/jabr.1997.7177
* https://doi.org/10.1080/07468342.2023.2268494
* https://doi.org/10.1215/S0012-7094-96-08216-2
* https://doi.org/10.1515/crll.2000.024
* https://doi.org/10.4153/CMB-1961-013-0
* https://en.wikipedia.org/wiki/Arithmetic_derivative
* https://web.archive.org/web/20050426071741/http://web.mit.edu/lwest/www/intmain.pdf
* https://www.sciencenews.org/article/deriving-structure-numbers
* https://www.youtube.com/watch?v=lh1qbp7LpFU
* https://oeis.org/A085731
* https://oeis.org/A359550
* https://oeis.org/A376418
* https://oeis.org/A379240
* https://arxiv.org/abs/2608.11941
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/A379240_conjecture_equality.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/379240_e28e9bff.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/379240_e28e9bff.lean
-/

namespace MathlibExt.NumberTheory.OeisA379240Wanted

/-- Natural arithmetic derivative from the prime factorization formula. -/
def arithmeticDerivative (n : ℕ) : ℕ :=
  n.factorization.support.sum fun p => (n / p) * n.factorization p

/-- Positive integers whose prime multiplicities are smaller than the corresponding primes. -/
def HasSubprimeFactorExponents (n : ℕ) : Prop :=
  0 < n ∧ ∀ p ∈ n.factorization.support, n.factorization p < p

instance : DecidablePred HasSubprimeFactorExponents := fun n =>
  inferInstanceAs (Decidable (0 < n ∧
    ∀ p ∈ n.factorization.support, n.factorization p < p))

/-- Fully additive primorial logarithm on positive inputs; zero is extended to zero. -/
def primorialBaseLog (n : ℕ) : ℕ :=
  n.factorization.support.sum fun p => n.factorization p * primorial (p - 1)

/-- The least prime at or above the supplied threshold. -/
def leastPrimeAtLeast (n : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes n)

theorem leastPrimeAtLeast_ge (n : ℕ) : n ≤ leastPrimeAtLeast n :=
  (Nat.find_spec (Nat.exists_infinite_primes n)).1

theorem leastPrimeAtLeast_prime (n : ℕ) : (leastPrimeAtLeast n).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes n)).2

/-- Mixed-radix exponential from a prime base, with quotient as the decreasing measure. -/
def primorialBaseExpFrom (n p : ℕ) (_hp : p.Prime) : ℕ :=
  if _hn : n = 0 then 1 else
    p ^ (n % p) * primorialBaseExpFrom (n / p) (leastPrimeAtLeast (p + 1))
      (leastPrimeAtLeast_prime (p + 1))
termination_by n
decreasing_by
  apply Nat.div_lt_self (Nat.pos_of_ne_zero _hn)
  have hbase : 2 ≤ p := _hp.two_le
  omega

/-- Primorial exponential, with first radix equal to two and zero mapped to one. -/
def primorialBaseExp (n : ℕ) : ℕ := primorialBaseExpFrom n 2 Nat.prime_two

/-- Exact integer primorial defect on positive inputs; zero has its chosen zero extension. -/
def primorialDefect (n : ℕ) : ℤ :=
  if n = 0 then 0 else (n : ℤ) - (primorialBaseExp (primorialBaseLog n) : ℤ)

/-- One-based restricted growth labels assigned at the first appearance of each feature. -/
def firstOccurrenceRestrictedGrowth {α : Type} [DecidableEq α] (f : ℕ → α) (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    (((List.range n).map fun i => f (i + 1)).eraseDups.idxOf (f n)) + 1

/-- Disjoint individual and derivative/gcd features from the source sequence. -/
def isolatedOrDerivativeFeature (n : ℕ) : ℕ ⊕ (ℕ × ℕ) :=
  if HasSubprimeFactorExponents n then
    Sum.inr (arithmeticDerivative n, Nat.gcd (arithmeticDerivative n) n)
  else Sum.inl n

/-- Triple feature with the source-corrected primorial defect. -/
def derivativeGcdDefectFeature (n : ℕ) : ℕ × ℕ × ℤ :=
  (arithmeticDerivative n, Nat.gcd (arithmeticDerivative n) n, primorialDefect n)

/-- Karttunen's conjecture (OEIS A379240, 2024): for every n ≥ 1, the first-occurrence label of n
for isolatedOrDerivativeFeature equals its label for the triple (n′, gcd(n′, n), A376418(n)) of
derivativeGcdDefectFeature. -/
def primorial_defect_restricted_growth_equality : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    firstOccurrenceRestrictedGrowth isolatedOrDerivativeFeature n =
      firstOccurrenceRestrictedGrowth derivativeGcdDefectFeature n

/-- Karttunen's conjecture (OEIS A379240, 2024): for every n ≥ 1, the first-occurrence label of n
for isolatedOrDerivativeFeature equals its label for the triple (n′, gcd(n′, n), A376418(n)) of
derivativeGcdDefectFeature.

Moved from `OpenConjectures/NumberTheory/OeisA379240`. -/
public theorem_wanted primorial_defect_restricted_growth_equality_holds : primorial_defect_restricted_growth_equality

end MathlibExt.NumberTheory.OeisA379240Wanted
