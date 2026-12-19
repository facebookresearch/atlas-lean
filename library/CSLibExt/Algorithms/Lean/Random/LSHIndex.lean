/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Random.ApproximateNearNeighbor
public import CSLibExt.Algorithms.Lean.Random.LocalitySensitiveHashing.Banding
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The locality-sensitive hashing index

An index over a finite point set $P$ built from $L$ hash tables, where table $j$ groups the
points of $P$ by the value of a hash $g_j$. A query $q$ walks through the points that share their
hash with $q$ in the first table, then in the second, and so on, looks at no more than the first
$T$ of them, and answers with the first one within distance $cr$ of $q$, or with nothing. When
$g_j$ concatenates $k$ hashes drawn from a locality-sensitive family and $k$, $L$ and $T = 3L$
take their standard values, this is the index of Indyk and Motwani for approximate near-neighbour
search.

## Main definitions

* `Cslib.Algorithms.Lean.LocalitySensitiveHashing.lshQuery`: the answer of the index with $L$
  tables and the cutoff $T$.
* `Cslib.Algorithms.Lean.LocalitySensitiveHashing.lshRho`,
  `Cslib.Algorithms.Lean.LocalitySensitiveHashing.lshK`,
  `Cslib.Algorithms.Lean.LocalitySensitiveHashing.lshL`: the standard parameters.
* `Cslib.Algorithms.Lean.LocalitySensitiveHashing.lshIndexQuery`: the index with concatenated
  hashes and the standard parameters.

## References

* [S. Har-Peled, P. Indyk and R. Motwani, *Approximate nearest neighbor: towards removing the
  curse of dimensionality* (§3.2, p. 337, and the proof of Theorem 3.4,
  p. 338)][harpeled2012approximate]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.LocalitySensitiveHashing

variable {Ω X Y : Type*}

/-- **Locality-sensitive hashing index with L tables and a stopping rule.** Let $P$ be a finite
set of points in a metric space, $r$ a radius and $c$ an approximation factor, let $g$ be a family
of hash functions on the space indexed by seeds, whose hash values can be compared for equality,
and fix seeds $\omega_1, \dots, \omega_L$, one for each of $L$ tables, so that table $j$ groups
the points of $P$ by their hash $g_{\omega_j}$. For a query $q$, the candidates are the
points $p \in P$ with $g_{\omega_j}(p) = g_{\omega_j}(q)$, listed table by table for
$j = 1, \dots, L$ and within each table in one fixed order of $P$, a point appearing once for
each table in which it collides with $q$. The query looks at no more than the first $T$
candidates and answers with the first of them within distance $cr$ of $q$, or with nothing if
there is none.

Source: [S. Har-Peled, P. Indyk and R. Motwani, *Approximate nearest neighbor: towards removing
the curse of dimensionality* (§3.2, p. 337)][harpeled2012approximate], with the cutoff $T$ kept
as a parameter; the source stops after $T = 3L$ points and returns any examined point within
distance $cr$. -/
noncomputable def lshQuery [MetricSpace X] [DecidableEq Y] (g : Ω → X → Y) {L : ℕ} (T : ℕ)
    (r c : ℝ) (P : Finset X) (ω : Fin L → Ω) (q : X) : Option ↥P :=
  (((List.finRange L).flatMap fun j =>
      P.attach.toList.filter fun p : ↥P => g (ω j) (p : X) = g (ω j) q).take T).find?
    fun p : ↥P => dist q (p : X) ≤ c * r

/-- **Exponent of a locality-sensitive family.** For collision probabilities $p_1$ on near pairs
and $p_2$ on far pairs, $\rho = \ln(1/p_1) / \ln(1/p_2)$. The formula is meant for
$0 < p_1 \le 1$ and $0 < p_2 < 1$; elsewhere the conventions $1/0 = 0$, $\ln 0 = 0$ and
$x/0 = 0$ apply, so $\rho = 0$ when $p_1 = 0$, $p_2 = 0$ or $p_2 = 1$.

Source: [S. Har-Peled, P. Indyk and R. Motwani, *Approximate nearest neighbor: towards removing
the curse of dimensionality* (Theorem 3.4, p. 338)][harpeled2012approximate]. -/
noncomputable def lshRho (p₁ p₂ : ℝ) : ℝ :=
  Real.log (1 / p₁) / Real.log (1 / p₂)

/-- **Standard number of concatenated hashes.** For $n$ points and the collision probability
$p_2$ on far pairs, $k = \lceil \log_{1/p_2} n \rceil$, read as $0$ when the logarithm is
negative. The formula is meant for $0 < p_2 < 1$; with the conventions $1/0 = 0$, $\ln 0 = 0$ and
$x/0 = 0$, $k = 0$ when $p_2 = 0$ or $p_2 = 1$.

Source: [S. Har-Peled, P. Indyk and R. Motwani, *Approximate nearest neighbor: towards removing
the curse of dimensionality* (proof of Theorem 3.4, p. 338)][harpeled2012approximate]. -/
noncomputable def lshK (n : ℕ) (p₂ : ℝ) : ℕ :=
  ⌈Real.logb (1 / p₂) n⌉₊

/-- **Standard number of tables.** For $n$ points and collision probabilities $p_1$ on near
pairs and $p_2$ on far pairs, $L = \lceil n^\rho / p_1 \rceil$ with
$\rho = \ln(1/p_1) / \ln(1/p_2)$, read as $0$ when $n^\rho / p_1$ is negative. With the
convention $x/0 = 0$, $L = 0$ when $p_1 = 0$, so the index has no tables.

Source: [S. Har-Peled, P. Indyk and R. Motwani, *Approximate nearest neighbor: towards removing
the curse of dimensionality* (proof of Theorem 3.4, p. 338)][harpeled2012approximate], which
takes $L = n^\rho / p_1$; the ceiling makes it a number of tables. -/
noncomputable def lshL (n : ℕ) (p₁ p₂ : ℝ) : ℕ :=
  ⌈(n : ℝ) ^ lshRho p₁ p₂ / p₁⌉₊

/-- **LSH index with the standard parameters.** Let $P$ be a finite set of $n$ points in a
metric space, possibly empty, $r$ a radius and $c$ an approximation factor, $h$ a family of hash
functions indexed by seeds, whose hash values can be compared for equality, and $p_1$, $p_2$
tuning parameters, the four parameters being any real numbers. Take
$k = \lceil \log_{1/p_2} n \rceil$ and $L = \lceil n^\rho / p_1 \rceil$ with
$\rho = \ln(1/p_1) / \ln(1/p_2)$, each ceiling read as $0$ when its argument is negative, under
the conventions $\ln x = \ln |x|$, $1/0 = 0$, $x/0 = 0$, $0^0 = 1$ and $0^\rho = 0$ for
$\rho \ne 0$. The query takes these parameters and a fixed matrix of seeds as inputs, $k$ seeds
for each of the $L$ tables. Table $j$ hashes a point to the tuple of its $k$ hashes under the
seeds of table $j$. A query $q$ lists the points of $P$ that share this tuple with $q$, table by
table and within each table in one fixed order of $P$, looks at no more than the first $T = 3L$
of them, and answers with the first one within distance $cr$ of $q$, or with nothing. When $P$ is
empty, $k = 0$, $L = \lceil 1/p_1 \rceil$ if $\rho = 0$ and $L = 0$ otherwise, and the answer is
nothing; when $p_1 = 0$ there are no tables, so the answer is nothing; when $k = 0$, every point
of $P$ is a candidate in every table.

Source: [S. Har-Peled, P. Indyk and R. Motwani, *Approximate nearest neighbor: towards removing
the curse of dimensionality* (§3.2, p. 337, and the proof of Theorem 3.4,
p. 338)][harpeled2012approximate], an article based on P. Indyk and R. Motwani, *Approximate
Nearest Neighbors: Towards Removing the Curse of Dimensionality*, Proceedings of the 30th Annual
ACM Symposium on Theory of Computing, 1998 (not read; unverified). -/
noncomputable def lshIndexQuery [MetricSpace X] [DecidableEq Y] (h : Ω → X → Y)
    (p₁ p₂ r c : ℝ) (P : Finset X)
    (ω : Fin (lshL P.card p₁ p₂) → Fin (lshK P.card p₂) → Ω) (q : X) : Option ↥P :=
  lshQuery (andHash h (lshK P.card p₂)) (3 * lshL P.card p₁ p₂) r c P ω q

end Cslib.Algorithms.Lean.LocalitySensitiveHashing
