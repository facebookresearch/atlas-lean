/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.DictionarySpace
public import CSLibExt.ComputerScience.DictionarySpaceIsBigOInfoBoundSubOfCardEqRpow
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Information-theoretic space bound of a dictionary: wanted results

Results on the information-theoretic space bound
$\mathcal{B}(U, n) = \lceil \log_2 \binom{|U|}{n} \rceil$ of
`CSLibExt.Algorithms.Lean.DataStructures.DictionarySpace`:

* `infoBound_le`: a dictionary that stores each subset $S \subseteq U$ with $|S| = n$ in a memory
  of $s$ bits and answers membership queries from that memory has $\mathcal{B}(U, n) \le s$.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.DictionarySpace

open Filter

/-- **Information-theoretic lower bound for dictionaries.** Let $U$ be a finite universe and
$n, s \in \mathbb{N}$. Consider a dictionary with a memory of $s$ bits: it stores each subset
$S \subseteq U$ with $|S| = n$ as the memory content $\mathrm{store}(S) \in \{0, 1\}^s$ and
answers membership queries from the memory alone, $\mathrm{query}(\mathrm{store}(S), x)$ being
true exactly when $x \in S$, for every such $S$ and every $x \in U$. Then it uses at least
$\mathcal{B}(U, n)$ bits: $\mathcal{B}(U, n) \le s$, where
$\mathcal{B}(U, n) = \lceil \log_2 \binom{|U|}{n} \rceil$ for $n \le |U|$ and
$\mathcal{B}(U, n) = 0$ for $n > |U|$. The memory has $s$ bits whichever set is stored, so $s$ is
also the dictionary's space in the worst case. The sources state the bound as at least
$\log_2 \binom{|U|}{n}$ bits, without rounding up.

Sources:
- Erik D. Demaine, Friedhelm Meyer auf der Heide, Rasmus Pagh, Mihai Pătraşcu,
  *De Dictionariis Dynamicis Pauco Spatio Utentibus*, LATIN (2006), arXiv:cs/0512081v1 (the
  version read), §1 (p. 2), for every dictionary that answers membership queries.
- Michael A. Bender, Alex Conway, Martín Farach-Colton, William Kuszmaul, Guido Tagliavini,
  *Iceberg Hashing: Optimizing Many Hash-Table Criteria at Once*, Journal of the ACM 70(6)
  (2023), arXiv:2109.04548v3 (the version read), §7, opening paragraph (p. 30), for every
  encoding of the stored set. -/
public theorem_wanted infoBound_le {U : Type*} [Fintype U] {n s : ℕ}
    (store : Finset U → Fin s → Bool) (query : (Fin s → Bool) → U → Bool)
    (hquery : ∀ S : Finset U, S.card = n → ∀ x : U, query (store S) x = true ↔ x ∈ S) :
    infoBound U n ≤ s

end Cslib.Algorithms.Lean.DictionarySpace
