/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Log

/-!
# Information-theoretic space bound and redundancy of a dictionary

A dictionary storing a subset $S \subseteq U$ with $|S| = n$ of a finite universe $U$ is measured
against the information-theoretic space bound
$\mathcal{B}(U, n) = \lceil \log_2 \binom{|U|}{n} \rceil$. A structure using
$\mathcal{B}(U, n) + r$ bits has redundancy $r$, and structures indexed by the number $n$ of
stored keys are succinct when $r = o(\mathcal{B}(U, n))$ as $n \to \infty$.

## Main definitions

* `infoBound U n`: the least $k \in \mathbb{N}$ with $\binom{|U|}{n} \le 2^k$, which is
  $\lceil \log_2 \binom{|U|}{n} \rceil$ for $n \le |U|$ and $0$ for $n > |U|$.
* `redundancy U n s`: the integer $s - \mathcal{B}(U, n)$.
* `IsSuccinct U s`: $s_n - \mathcal{B}(U_n, n) = o(\mathcal{B}(U_n, n))$ as $n \to \infty$.

## References

* Michael A. Bender, Alex Conway, Martín Farach-Colton, William Kuszmaul, Guido Tagliavini,
  *Iceberg Hashing: Optimizing Many Hash-Table Criteria at Once*, Journal of the ACM 70(6)
  (2023), arXiv:2109.04548v3 (the version read): §1.2, item on Section 7 (p. 5), and §7,
  opening paragraph (p. 30).
* Erik D. Demaine, Friedhelm Meyer auf der Heide, Rasmus Pagh, Mihai Pătraşcu,
  *De Dictionariis Dynamicis Pauco Spatio Utentibus*, LATIN (2006), arXiv:cs/0512081v1 (the
  version read): §1 (p. 2).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.DictionarySpace

open Filter

/-- **Information-theoretic space bound of a dictionary.** For a finite universe $U$ and
$n \in \mathbb{N}$, $\mathcal{B}(U, n)$ is the least $k \in \mathbb{N}$ with
$\binom{|U|}{n} \le 2^k$, where $\binom{|U|}{n}$ is the number of subsets $S \subseteq U$ with
$|S| = n$. For $n \le |U|$ this is $\mathcal{B}(U, n) = \lceil \log_2 \binom{|U|}{n} \rceil$; for
$n > |U|$ there is no such subset, $\binom{|U|}{n} = 0$ and $\mathcal{B}(U, n) = 0$. The sources
give the bound as $\log_2 \binom{|U|}{n}$ bits, without rounding up.

Sources:
- Michael A. Bender, Alex Conway, Martín Farach-Colton, William Kuszmaul, Guido Tagliavini,
  *Iceberg Hashing: Optimizing Many Hash-Table Criteria at Once*, Journal of the ACM 70(6)
  (2023), arXiv:2109.04548v3 (the version read), §7, opening paragraph (p. 30).
- Erik D. Demaine, Friedhelm Meyer auf der Heide, Rasmus Pagh, Mihai Pătraşcu,
  *De Dictionariis Dynamicis Pauco Spatio Utentibus*, LATIN (2006), arXiv:cs/0512081v1 (the
  version read), §1 (p. 2). -/
def infoBound (U : Type*) [Fintype U] (n : ℕ) : ℕ :=
  Nat.clog 2 ((Fintype.card U).choose n)

/-- **Redundancy of a dictionary.** For a finite universe $U$ and $n, s \in \mathbb{N}$, a
structure that stores subsets $S \subseteq U$ with $|S| = n$ in $s$ bits has redundancy
$r = s - \mathcal{B}(U, n) \in \mathbb{Z}$, so that it uses $\mathcal{B}(U, n) + r$ bits; $r$ is
negative when $s < \mathcal{B}(U, n)$. Here $\mathcal{B}(U, n)$ is the information-theoretic
space bound: the least $k \in \mathbb{N}$ with $\binom{|U|}{n} \le 2^k$, which is
$\lceil \log_2 \binom{|U|}{n} \rceil$ for $n \le |U|$ and $0$ for $n > |U|$.

Source: Michael A. Bender, Alex Conway, Martín Farach-Colton, William Kuszmaul, Guido Tagliavini,
*Iceberg Hashing: Optimizing Many Hash-Table Criteria at Once*, Journal of the ACM 70(6) (2023),
arXiv:2109.04548v3 (the version read): §1.2, item on Section 7 (p. 5), for counting the bits
used beyond the information-theoretic optimum, and §7, opening paragraph (p. 30), for the bound. -/
def redundancy (U : Type*) [Fintype U] (n s : ℕ) : ℤ :=
  s - infoBound U n

/-- **Succinct dictionaries.** For each $n \in \mathbb{N}$, let $U_n$ be a finite universe and
$s_n \in \mathbb{N}$ the number of bits that a structure uses to store subsets $S \subseteq U_n$
with $|S| = n$. The structures are succinct when their redundancy
$r_n = s_n - \mathcal{B}(U_n, n)$ is $o(\mathcal{B}(U_n, n))$ as $n \to \infty$: for every
$\varepsilon > 0$, $|r_n| \le \varepsilon \, \mathcal{B}(U_n, n)$ for all large enough $n$.
Here $\mathcal{B}(U_n, n)$ is the information-theoretic space bound: the least $k \in \mathbb{N}$
with $\binom{|U_n|}{n} \le 2^k$, which is $\lceil \log_2 \binom{|U_n|}{n} \rceil$ for
$n \le |U_n|$ and $0$ for $n > |U_n|$. The source's form of the condition is a space of
$(1 + o(1))$ times the information-theoretic optimum.

Source: Michael A. Bender, Alex Conway, Martín Farach-Colton, William Kuszmaul, Guido Tagliavini,
*Iceberg Hashing: Optimizing Many Hash-Table Criteria at Once*, Journal of the ACM 70(6) (2023),
arXiv:2109.04548v3 (the version read), §1.2, item on Section 7 (p. 5). -/
def IsSuccinct (U : ℕ → Type*) [∀ n, Fintype (U n)] (s : ℕ → ℕ) : Prop :=
  (fun n ↦ (redundancy (U n) n (s n) : ℝ)) =o[atTop] fun n ↦ (infoBound (U n) n : ℝ)

end Cslib.Algorithms.Lean.DictionarySpace
