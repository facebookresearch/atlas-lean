/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.ChemicalGraphTheory.SpectralRadiusAndKirchhoffIndex
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star

import MathlibExt.Combinatorics.SimpleGraph.LovaszPelikanSpectralRadius

/-!
# Lovász–Pelikán spectral radius extremal theorem for trees

Every tree on $n$ vertices has largest adjacency eigenvalue between $2 \cos(\pi/(n + 1))$,
attained by the path, and $\sqrt{n - 1}$, attained by the star; for $n \ge 4$ only these trees
attain the bounds.

## Main results

* `WantedExt.Chemistry.ChemicalGraphTheory.largestAdjacencyEigenvalue_pathGraph`:
  $\lambda_1(P_n) = 2 \cos(\pi/(n + 1))$ for $n \ge 1$.
* `WantedExt.Chemistry.ChemicalGraphTheory.largestAdjacencyEigenvalue_starGraph`:
  $\lambda_1(K_{1,n-1}) = \sqrt{n - 1}$ for $n \ge 1$.
* `WantedExt.Chemistry.ChemicalGraphTheory.lovasz_pelikan_largestAdjacencyEigenvalue_of_isTree`:
  $2 \cos(\pi/(n + 1)) \le \lambda_1(T) \le \sqrt{n - 1}$ for every $n$-vertex tree $T$, with
  equality for $n \ge 4$ iff $T \cong P_n$ (left) or $T \cong K_{1,n-1}$ (right), and equality on
  both sides for $n \le 3$.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

/-- **Largest eigenvalue of the path.** For $n \ge 1$, the path $P_n$ on the vertices
$0, \dots, n - 1$, in which $i$ is adjacent to $i + 1$, has largest adjacency eigenvalue
$\lambda_1(P_n) = 2 \cos(\pi/(n + 1))$.

Source: A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012; read in the
authors' version of 1 February 2011 (Section 1.4.4, p. 9), which gives the adjacency
eigenvalues $2 \cos(\pi j/(n + 1))$, $j = 1, \dots, n$, of $P_n$; the largest is the one with
$j = 1$. -/
public theorem largestAdjacencyEigenvalue_pathGraph (n : ℕ) (hn : 1 ≤ n) :
    largestAdjacencyEigenvalue (SimpleGraph.pathGraph n) =
      2 * Real.cos (Real.pi / ((n : ℝ) + 1)) :=
  SimpleGraph.largestAdjacencyEigenvalue_pathGraph n hn

/-- **Largest eigenvalue of the star.** For every vertex $r$ of the vertex set
$\{0, \dots, n - 1\}$, so that $n \ge 1$, the star $K_{1,n-1}$ with centre $r$ has largest
adjacency eigenvalue $\lambda_1(K_{1,n-1}) = \sqrt{n - 1}$.

Source: A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012; read in the
authors' version of 1 February 2011 (Section 1.4.2, p. 8), which gives the adjacency
eigenvalues $\pm\sqrt{mn}$ and $0$ of $K_{m,n}$, here with $m = 1$. The source does not treat
$n = 1$, where both sides are $0$. -/
public theorem largestAdjacencyEigenvalue_starGraph (n : ℕ) (r : Fin n) :
    largestAdjacencyEigenvalue (SimpleGraph.starGraph r) = Real.sqrt ((n : ℝ) - 1) :=
  (SimpleGraph.largestAdjacencyEigenvalue_starGraph r).trans (by simp)

/-- **Lovász–Pelikán spectral radius extremal theorem for trees.** Let $T$ be a tree on the
vertex set $\{0, \dots, n - 1\}$, so that $n \ge 1$, and $\lambda_1(T)$ the largest eigenvalue
of its adjacency matrix. Then

$$2 \cos\frac{\pi}{n + 1} \le \lambda_1(T) \le \sqrt{n - 1}.$$

For $n \ge 4$, equality on the left holds if and only if $T$ is isomorphic to the path $P_n$ on
$0, \dots, n - 1$, and equality on the right if and only if $T$ is isomorphic to a star
$K_{1,n-1}$. For $n \le 3$, $T$ is isomorphic both to $P_n$ and to a star $K_{1,n-1}$, and both
bounds are equalities.

Source: S. K. Simić and D. V. Tošić, *The index of trees with specified maximum degree*, MATCH
Communications in Mathematical and in Computer Chemistry 54 (2005) 351–362 (Section 1, p. 352),
which states that among the trees of a fixed order those with the largest and the smallest
largest adjacency eigenvalue are the stars and the paths, crediting L. Lovász and J. Pelikán
(1973); A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012; read in the
authors' version of 1 February 2011 (Section 1.4.4, p. 9, and Section 1.4.2, p. 8), for the
values $2 \cos(\pi/(n + 1))$ at the path and $\sqrt{n - 1}$ at the star. The sources do not
state the case $n \le 3$. -/
public theorem lovasz_pelikan_largestAdjacencyEigenvalue_of_isTree (n : ℕ)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) :
    2 * Real.cos (Real.pi / ((n : ℝ) + 1)) ≤ largestAdjacencyEigenvalue T ∧
      largestAdjacencyEigenvalue T ≤ Real.sqrt ((n : ℝ) - 1) ∧
      (4 ≤ n → (largestAdjacencyEigenvalue T = 2 * Real.cos (Real.pi / ((n : ℝ) + 1)) ↔
        Nonempty (T ≃g SimpleGraph.pathGraph n))) ∧
      (4 ≤ n → (largestAdjacencyEigenvalue T = Real.sqrt ((n : ℝ) - 1) ↔
        ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))) ∧
      (n ≤ 3 → Nonempty (T ≃g SimpleGraph.pathGraph n) ∧
        (∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c)) ∧
        largestAdjacencyEigenvalue T = 2 * Real.cos (Real.pi / ((n : ℝ) + 1)) ∧
        largestAdjacencyEigenvalue T = Real.sqrt ((n : ℝ) - 1)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    SimpleGraph.lovasz_pelikan_largestAdjacencyEigenvalue_of_isTree T hT
  simp only [Fintype.card_fin] at h1 h2 h3 h4 h5
  let eP : SimpleGraph.pathGraph (Fintype.card (Fin n)) ≃g SimpleGraph.pathGraph n :=
    { toEquiv := finCongr (Fintype.card_fin n)
      map_rel_iff' := fun {a b} => by simp [SimpleGraph.pathGraph_adj] }
  have hpIff : Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card (Fin n))) ↔
      Nonempty (T ≃g SimpleGraph.pathGraph n) :=
    ⟨fun ⟨e⟩ => ⟨e.trans eP⟩, fun ⟨e⟩ => ⟨e.trans eP.symm⟩⟩
  refine ⟨h1, h2, ?_, h4, ?_⟩
  · intro hn4
    rw [← hpIff]
    exact h3 hn4
  · intro hn3
    obtain ⟨hp, hs, hl, hr⟩ := h5 hn3
    exact ⟨hpIff.mp hp, hs, hl, hr⟩

end WantedExt.Chemistry.ChemicalGraphTheory
