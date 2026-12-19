/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.MinimumWienerConnectorDefs
public import Domains.Chemistry.ChemicalGraphTheory.GraphInvariants

/-!
# Cut method for Wiener and Szeged indices of partial cubes and benzenoids

In a partial cube, an isometric subgraph of a hypercube, the Wiener index is the sum, over the
Djoković–Winkler classes of edges, of the product of the orders of the two sides of the cut,
and the Szeged index is the same sum weighted by the class sizes. Benzenoid graphs are partial
cubes whose Djoković–Winkler classes are their elementary cuts.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

open MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector (wienerIndex)

/-- **Partial cube.** A simple graph $G$ is a partial cube if, for some $k$, there is a map
$\iota$ from its vertices to $\{0, 1\}^k$ such that the path distance $d_G(x, y)$ equals the
Hamming distance $|\{i : \iota(x)_i \ne \iota(y)_i\}|$ for all vertices $x$ and $y$; that is,
$G$ is an isometric subgraph of the hypercube $Q_k$. The distance between two vertices in
different connected components is taken to be $0$.

Source: S. Klavžar, *A bird's eye view of the cut method and a survey of its applications in
chemical graph theory*, MATCH Communications in Mathematical and in Computer Chemistry 60 (2008)
255–274 (Section 2, p. 258). -/
def IsPartialCubeGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (ι : V → Fin k → Bool), ∀ x y : V,
    G.dist x y = (Finset.univ.filter fun i : Fin k ↦ ι x i ≠ ι y i).card

/-- **Cut method for partial cubes.** Let $G$ be a finite connected simple graph on $n$
vertices that is a partial cube, with edge set $E$, path distance $d$ and Djoković–Winkler
relation $\Theta$. Then $\Theta$ is an equivalence relation on $E$, and there are numbers
$n_1(F)$, one for each $\Theta$-class $F$, such that:

* for every class $F$, the graph $G - F$, obtained by deleting the edges of $F$ and keeping
  every vertex, has exactly two connected components, of orders $n_1(F)$ and
  $n_2(F) = n - n_1(F)$;
* the Wiener index $W(G) = \sum_{\{x, y\}} d(x, y)$, the sum over unordered pairs of distinct
  vertices, satisfies

    $$W(G) = \sum_{F} n_1(F)\, n_2(F);$$

* the Szeged index satisfies

    $$\operatorname{Sz}(G) = \sum_{F} |F|\, n_1(F)\, n_2(F),$$

the sums running over the $\Theta$-classes.

Source: S. Klavžar, *A bird's eye view of the cut method and a survey of its applications in
chemical graph theory*, MATCH Communications in Mathematical and in Computer Chemistry 60 (2008)
255–274 (p. 258, for $\Theta$ being an equivalence relation on partial cubes; Theorem 3.1,
p. 259, for the two components and the Wiener index, crediting S. Klavžar, I. Gutman and
B. Mohar (1995); Theorem 4.1, p. 261, for the Szeged index). -/
public theorem_wanted wienerIndex_szegedIndexOfGraph_eq_sum_djokovicWinklerClasses (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected)
    (hcube : IsPartialCubeGraph G) :
    Equivalence (fun e f : G.edgeSet ↦ djokovicWinklerRelated G e.1 f.1) ∧
      ∃ n₁ : Finset (Sym2 (Fin n)) → ℕ,
        (∀ F ∈ djokovicWinklerClasses G,
          ∃ C₁ C₂ : (G.deleteEdges (F : Set (Sym2 (Fin n)))).ConnectedComponent,
            C₁ ≠ C₂ ∧ (∀ C, C = C₁ ∨ C = C₂) ∧
              Nat.card C₁.supp = n₁ F ∧ Nat.card C₂.supp = n - n₁ F) ∧
        wienerIndex G Finset.univ =
          ∑ F ∈ djokovicWinklerClasses G, n₁ F * (n - n₁ F) ∧
        szegedIndexOfGraph G =
          ∑ F ∈ djokovicWinklerClasses G, F.card * n₁ F * (n - n₁ F)

/-- **Benzenoid system.** A finite set $H$ of hexagons of the regular hexagonal tiling, given by
their centres, is a benzenoid system if the union of its hexagons has a connected and simply
connected interior. In the tiling, two hexagons with a common point share an edge, and this is
encoded combinatorially: the hexagons of $H$ are connected under the relation of sharing an
edge, which in particular makes $H$ nonempty, and the hexagons not in $H$ are connected under
the same relation, so that the union has no holes.

Source: N. Tratnik, *The Wiener polarity index of benzenoid systems and nanotubes*, Croatica Chemica
Acta 91(3) (2018) 309–315, https://doi.org/10.5562/cca3291 (p. 310), which defines a benzenoid
system as the part of the hexagonal lattice, vertices and edges, on and inside a cycle $Z$ of the
lattice, with the hexagons inside $Z$ as its hexagons. The combinatorial encoding is derived here.
-/
def IsBenzenoidSystem (H : Finset (ℤ × ℤ)) : Prop :=
  (hexagonCenterGraph.induce (H : Set (ℤ × ℤ))).Connected ∧
    (hexagonCenterGraph.induce (H : Set (ℤ × ℤ))ᶜ).Connected

/-- **Benzenoid graphs are partial cubes whose $\Theta$-classes are the elementary cuts.** For
every benzenoid system $H$, the benzenoid graph of $H$ has finitely many vertices, is
connected, is a partial cube, and for every edge $e$ its Djoković–Winkler class
$\{f \in E : e \mathbin{\Theta} f\}$ is the elementary cut of $e$.

Source: N. Tratnik, *The Wiener polarity index of benzenoid systems and nanotubes*, Croatica Chemica
Acta 91(3) (2018) 309–315, https://doi.org/10.5562/cca3291 (p. 310), which states that benzenoid
systems are partial cubes, each elementary cut being one of their $\Theta$-classes; S. Klavžar, *A
bird's eye view of the cut method and a survey of its applications in chemical graph theory*, MATCH
Communications in Mathematical and in Computer Chemistry 60 (2008) 255–274 (p. 258, for benzenoid
graphs being partial cubes; p. 259, for their $\Theta$-classes being their orthogonal cuts, stated
with equation (1), which it credits to S. Klavžar, I. Gutman and B. Mohar (1995) and to I. Gutman
and S. Klavžar (1996)). -/
public theorem_wanted isPartialCubeGraph_benzenoidGraph (H : Finset (ℤ × ℤ))
    (hH : IsBenzenoidSystem H) :
    Finite (BenzenoidVertex H) ∧ (benzenoidGraph H).Connected ∧
      IsPartialCubeGraph (benzenoidGraph H) ∧
      ∀ e ∈ (benzenoidGraph H).edgeSet,
        {f | f ∈ (benzenoidGraph H).edgeSet ∧ djokovicWinklerRelated (benzenoidGraph H) e f} =
          benzenoidElementaryCut H e

end WantedExt.Chemistry.ChemicalGraphTheory
