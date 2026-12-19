/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.ChemicalGraphTheory.GraphInvariants
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Deng's extremal Estrada index theorem for trees

Among trees with $n$ vertices, the Estrada index $\sum_i e^{\lambda_i}$ of the adjacency
spectrum is minimized by the path and maximized by the star, and for $n \ge 4$ only by them.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

/-- **Estrada index of the path.** The path $P_n$ on the vertices $0, \dots, n - 1$, in which
$i$ is adjacent to $i + 1$, has

$$EE(P_n) = \sum_{j=1}^{n} \exp\left(2 \cos \frac{\pi j}{n + 1}\right);$$

for $n = 0$ both sides are $0$.

Source: H. Deng, *A proof of a conjecture on the Estrada index*, MATCH Communications in
Mathematical and in Computer Chemistry 62 (2009) 599–606 (p. 599), for the definition of $EE$;
A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012; read in the authors'
version of 1 February 2011 (Section 1.4.4, p. 9), for the adjacency eigenvalues
$2 \cos(\pi j/(n + 1))$, $j = 1, \dots, n$, of $P_n$. The formula is the definition evaluated at
these eigenvalues. -/
public theorem_wanted estradaSpectralIndex_pathGraph (n : ℕ) :
    estradaSpectralIndex (SimpleGraph.pathGraph n) =
      ∑ j ∈ Finset.range n, Real.exp (2 * Real.cos (Real.pi * ((j : ℝ) + 1) / ((n : ℝ) + 1)))

/-- **Estrada index of the star.** For $n \ge 2$ and every vertex $r$ of the vertex set
$\{0, \dots, n - 1\}$, the star $K_{1,n-1}$ with centre $r$ has

$$EE(K_{1,n-1}) = n - 2 + 2 \cosh \sqrt{n - 1}.$$

Source: H. Deng, *A proof of a conjecture on the Estrada index*, MATCH Communications in
Mathematical and in Computer Chemistry 62 (2009) 599–606 (p. 599), for the definition of $EE$;
A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012; read in the authors'
version of 1 February 2011 (Section 1.4.2, p. 8), for the adjacency eigenvalues
$\pm\sqrt{mn}$ and $0$, with multiplicity $m + n - 2$, of $K_{m,n}$. The formula is the
definition evaluated at these eigenvalues with $m = 1$. -/
public theorem_wanted estradaSpectralIndex_starGraph (n : ℕ) (r : Fin n) (hn : 2 ≤ n) :
    estradaSpectralIndex (SimpleGraph.starGraph r) =
      (n : ℝ) - 2 + 2 * Real.cosh (Real.sqrt ((n : ℝ) - 1))

/-- **Deng's extremal Estrada index theorem for trees.** For every tree $T$ on the vertex set
$\{0, \dots, n - 1\}$, so that $n \ge 1$, and every vertex $r$,

$$EE(P_n) \le EE(T) \le EE(K_{1,n-1}),$$

where $EE$ is the Estrada index, $P_n$ is the path on $0, \dots, n - 1$ and $K_{1,n-1}$ is the
star with centre $r$. For $n \ge 4$, equality on the left holds if and only if $T$ is isomorphic
to $P_n$, and equality on the right if and only if $T$ is isomorphic to a star $K_{1,n-1}$. For
$n \le 3$, $T$ is isomorphic both to $P_n$ and to a star $K_{1,n-1}$.

Source: H. Deng, *A proof of a conjecture on the Estrada index*, MATCH Communications in
Mathematical and in Computer Chemistry 62 (2009) 599–606 (Theorem 5, p. 604), which states
$EE(P_n) < EE(T) < EE(S_n)$ for every tree $T$ on $n$ vertices other than the path and the star
$S_n$; its proof on pp. 604–605 applies to $T = P_n$ when $n \ge 4$. The source does not state
the case $n \le 3$. -/
public theorem_wanted extremal_estradaSpectralIndex_of_isTree (n : ℕ) (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (r : Fin n) (hT : T.IsTree) :
    estradaSpectralIndex (SimpleGraph.pathGraph n) ≤ estradaSpectralIndex T ∧
      estradaSpectralIndex T ≤ estradaSpectralIndex (SimpleGraph.starGraph r) ∧
      (4 ≤ n → (estradaSpectralIndex T = estradaSpectralIndex (SimpleGraph.pathGraph n) ↔
        Nonempty (T ≃g SimpleGraph.pathGraph n))) ∧
      (4 ≤ n → (estradaSpectralIndex T = estradaSpectralIndex (SimpleGraph.starGraph r) ↔
        ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))) ∧
      (n ≤ 3 → Nonempty (T ≃g SimpleGraph.pathGraph n) ∧
        ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))

end WantedExt.Chemistry.ChemicalGraphTheory
