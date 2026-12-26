/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import MathlibExt.Combinatorics.SimpleGraph.MatchingNullity
public import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants

/-!
# Longuet–Higgins nonbonding-orbital bound and the nullity of forests

Chemistry wrappers delegating the generic finite simple graph bounds in
`MathlibExt.Combinatorics.SimpleGraph.MatchingNullity` to the Hückel-model invariants
`nullity` and `matchingNumber`:

* `longuetHiggins_nullity_ge` delegates to `SimpleGraph.bipartite_adjNullity_ge`.
* `forest_nullity_eq` delegates to `SimpleGraph.acyclic_adjNullity_eq`.
* `nullity_hypotheses_needed` delegates to `SimpleGraph.adjNullity_hypotheses_needed`.
-/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

/-- **Longuet-Higgins nonbonding-orbital bound.** Let $G$ be a finite simple graph with $n$
vertices that is bipartite with parts $S$ and its complement (either part may be empty), with
nullity $\eta(G)$ (the multiplicity of the adjacency eigenvalue $0$) and matching number
$\nu(G)$. Then $\eta(G) \ge n - 2\nu(G) \ge \big| |S| - |V \setminus S| \big|$. The graph with no
vertices is included.

Source: [I. Gutman and B. Borovićanin, *Nullity of graphs: an updated survey*, in *Selected Topics on Applications of Graph Spectra*, Zb. Rad. (Beogr.) 14(22), Mathematical Institute SANU, Belgrade, 2011, 137–154 (§3, Theorem 3 and Corollary 5, p. 143)](https://turing.mi.sanu.ac.rs/projects/ZbR14-22.pdf#page=143),
crediting H. C. Longuet-Higgins (J. Chem. Phys. 18, 1950) and D. M. Cvetković and I. Gutman
(Mat. Vesnik 9, 1972), where a bipartite graph with parts $X$ and $Y$ and biadjacency matrix
$B$ has $\eta = n - 2 \operatorname{rank} B \ge \big| |X| - |Y| \big|$; the cited source does
not prove the matching-number bound in this form. -/
public theorem longuetHiggins_nullity_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.IsBipartiteWith (S : Set V) (S : Set V)ᶜ →
      (Fintype.card V : ℤ) - 2 * (matchingNumber G : ℤ) ≤ (nullity G : ℤ) ∧
      |(S.card : ℤ) - (Sᶜ.card : ℤ)| ≤ (Fintype.card V : ℤ) - 2 * (matchingNumber G : ℤ)
  := by
  intro hS
  exact SimpleGraph.bipartite_adjNullity_ge G S hS

/-- **Nullity of forests.** If $G$ is a finite forest with $n$ vertices, nullity $\eta(G)$ and
matching number $\nu(G)$, then $\eta(G) = n - 2\nu(G)$. If $G$ is a tree with adjacency matrix
$A$, then $\det A \ne 0$ if and only if $G$ has a perfect matching (a Kekulé structure), and
$\det A \ne 0$ implies that $n$ is even.

Sources: H. Sachs, [*Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem charakteristischen Polynom*, Publ. Math. Debrecen 11 (1964) 119–134 (§II.4, p. 124)](https://publi.math.unideb.hu/paper/2926/download/10_5486_PMD_1964_11_1-4_15.pdf#page=6):
for a tree, the number of matchings with $q$ edges is $(-1)^q a_{2q}$, where $a_k$ is the
coefficient of $x^{n-k}$ in its characteristic polynomial, and the tree has a perfect matching
exactly when $a_n \ne 0$, which forces $n$ to be even; and
[I. Gutman and B. Borovićanin, *Nullity of graphs: an updated survey*, in *Selected Topics on Applications of Graph Spectra*, Zb. Rad. (Beogr.) 14(22), Mathematical Institute SANU, Belgrade, 2011, 137–154 (§2, Lemma 3(ii), p. 140; §3, Theorem 1, p. 142)](https://turing.mi.sanu.ac.rs/projects/ZbR14-22.pdf#page=140),
crediting D. M. Cvetković and I. Gutman (Mat. Vesnik 9, 1972), for $\eta(T) = n - 2\nu(T)$
on trees and the additivity of the nullity over components, which give the formula for forests. -/
public theorem forest_nullity_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.IsAcyclic →
      (nullity G : ℤ) = (Fintype.card V : ℤ) - 2 * (matchingNumber G : ℤ)) ∧
    (G.IsTree →
      ((G.adjMatrix ℝ).det ≠ 0 ↔ ∃ M : G.Subgraph, M.IsPerfectMatching) ∧
      ((G.adjMatrix ℝ).det ≠ 0 → Even (Fintype.card V))) := by
  exact SimpleGraph.acyclic_adjNullity_eq G

/-- **The hypotheses of the nullity theorems are needed.** The cycle $C_4$ on four vertices is
bipartite and not a forest, with matching number $2$ and nullity $2$, so the forest formula
$\eta = n - 2\nu$ fails for it. The triangle $K_3$ has matching number $1$ and nullity $0$, so the
bound $\eta \ge n - 2\nu$ fails without bipartiteness.

Source: no cited source states these examples. -/
public theorem nullity_hypotheses_needed :
    (∃ S : Set (Fin 4), (SimpleGraph.cycleGraph 4).IsBipartiteWith S Sᶜ) ∧
      ¬ (SimpleGraph.cycleGraph 4).IsAcyclic ∧
      matchingNumber (SimpleGraph.cycleGraph 4) = 2 ∧ nullity (SimpleGraph.cycleGraph 4) = 2 ∧
      matchingNumber (⊤ : SimpleGraph (Fin 3)) = 1 ∧ nullity (⊤ : SimpleGraph (Fin 3)) = 0
  := by
  exact SimpleGraph.adjNullity_hypotheses_needed

end WantedExt.Chemistry.SpectralMolecularGraphTheory
