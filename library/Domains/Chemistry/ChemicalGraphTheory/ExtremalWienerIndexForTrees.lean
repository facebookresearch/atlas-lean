/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumWienerConnectorDefs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.Combinatorics.SimpleGraph.ExtremalWienerIndex

/-!
# Entringer–Jackson–Snyder extremal Wiener index theorem for trees

Chemistry wrappers delegating the generic extremal Wiener index theorems in
`MathlibExt.Combinatorics.SimpleGraph.ExtremalWienerIndex` to
`MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector.wienerIndex`:

* `wienerIndex_starGraph` delegates to `SimpleGraph.wienerIndex_starGraph`.
* `wienerIndex_pathGraph` delegates to `SimpleGraph.wienerIndex_pathGraph`.
* `extremal_wienerIndex_of_isTree` delegates to `SimpleGraph.extremal_wienerIndex_of_isTree`.
-/

@[expose] public section

namespace WantedExt.Chemistry.ChemicalGraphTheory

open MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector (wienerIndex)

/-- **Wiener index of the star.** For every vertex $r$ of the vertex set $\{0, \dots, n - 1\}$,
so that $n \ge 1$, the star $K_{1,n-1}$ with centre $r$, in which $r$ is adjacent to every other
vertex and there are no other edges, has Wiener index
$W(K_{1,n-1}) = \sum_{\{u, v\}} d(u, v) = (n - 1)^2$, the sum running over unordered pairs of
distinct vertices.

Source: R. C. Entringer, D. E. Jackson and D. A. Snyder, *Distance in graphs*, Czechoslovak
Mathematical Journal 26(2) (1976) 283–296, https://doi.org/10.21136/cmj.1976.101401 (p. 285,
the value $mn + m(m - 1) + n(n - 1)$ for $K_{m,n}$, here with $m = 1$). -/
public theorem wienerIndex_starGraph (n : ℕ) (r : Fin n) :
    wienerIndex (SimpleGraph.starGraph r) Finset.univ = (n - 1) ^ 2 :=
  SimpleGraph.wienerIndex_starGraph n r

/-- **Wiener index of the path.** The path $P_n$ on the vertices $0, \dots, n - 1$, in which
$i$ is adjacent to $i + 1$, has Wiener index $W(P_n) = \binom{n + 1}{3}$, and
$6 \binom{n + 1}{3} = (n - 1)\, n\, (n + 1)$, where $n - 1$ is truncated subtraction (both sides
are $0$ for $n = 0$).

Source: R. C. Entringer, D. E. Jackson and D. A. Snyder, *Distance in graphs*, Czechoslovak
Mathematical Journal 26(2) (1976) 283–296, https://doi.org/10.21136/cmj.1976.101401 (p. 284,
the value $(n^3 - n)/6$). -/
public theorem wienerIndex_pathGraph (n : ℕ) :
    wienerIndex (SimpleGraph.pathGraph n) Finset.univ = (n + 1).choose 3 ∧
      6 * (n + 1).choose 3 = (n - 1) * n * (n + 1) :=
  SimpleGraph.wienerIndex_pathGraph n

/-- **Entringer–Jackson–Snyder extremal Wiener index theorem for trees.** Let $T$ be a tree on
the vertex set $\{0, \dots, n - 1\}$, so that $n \ge 1$, with Wiener index
$W(T) = \sum_{\{u, v\}} d(u, v)$, the sum over unordered pairs of distinct vertices of their
path distance in $T$. Then

$$(n - 1)^2 \le W(T) \le \binom{n + 1}{3}.$$

For $n \ge 4$, equality on the left holds if and only if $T$ is isomorphic to a star
$K_{1,n-1}$, and equality on the right if and only if $T$ is isomorphic to the path $P_n$ on
$0, \dots, n - 1$. For $n \le 3$, $T$ is isomorphic both to a star $K_{1,n-1}$ and to $P_n$, and
both bounds are equalities.

Source: R. C. Entringer, D. E. Jackson and D. A. Snyder, *Distance in graphs*, Czechoslovak
Mathematical Journal 26(2) (1976) 283–296, https://doi.org/10.21136/cmj.1976.101401 (Theorem
2.3, p. 285, with $n - 1$ edges), for the two bounds; M. Knor, R. Škrekovski and A. Tepeh,
*Mathematical aspects of Wiener index*, Ars Mathematica Contemporanea 11 (2016) 327–352,
https://doi.org/10.26493/1855-3974.795.ebf (Section 2, p. 330), which states that among trees on
$n$ vertices the star minimizes and the path maximizes the Wiener index. The sources cited here
do not state the characterization of equality for $n \ge 4$. The sources do not state the case
$n \le 3$. -/
public theorem extremal_wienerIndex_of_isTree (n : ℕ) (T : SimpleGraph (Fin n))
    (hT : T.IsTree) :
    (n - 1) ^ 2 ≤ wienerIndex T Finset.univ ∧
      wienerIndex T Finset.univ ≤ (n + 1).choose 3 ∧
      (4 ≤ n → (wienerIndex T Finset.univ = (n - 1) ^ 2 ↔
        ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))) ∧
      (4 ≤ n → (wienerIndex T Finset.univ = (n + 1).choose 3 ↔
        Nonempty (T ≃g SimpleGraph.pathGraph n))) ∧
      (n ≤ 3 → (∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c)) ∧
        Nonempty (T ≃g SimpleGraph.pathGraph n) ∧
        wienerIndex T Finset.univ = (n - 1) ^ 2 ∧
        wienerIndex T Finset.univ = (n + 1).choose 3) :=
  SimpleGraph.extremal_wienerIndex_of_isTree n T hT

end WantedExt.Chemistry.ChemicalGraphTheory
