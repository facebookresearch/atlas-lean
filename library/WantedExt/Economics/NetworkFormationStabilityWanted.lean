/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Network formation: pairwise stability versus efficiency

This module fixes the Jackson–Wolinsky network formation model on finitely many players, with
networks as simple graphs, and states the Jackson–Wolinsky incompatibility theorem together with
the characterization of efficient networks in the connections model.
-/

set_option autoImplicit false

namespace WantedExt.Economics.NetworkFormationStabilityWanted

-- The subnetwork of g formed by the links of g between players of the component C.
private def componentNet {n : ℕ} (g : SimpleGraph (Fin n)) (C : g.ConnectedComponent) :
    SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a b => g.Adj a b ∧ g.connectedComponentMk a = C

-- Component additive value function: v(empty) = 0 and v(g) is the sum of v over the
-- component subnetworks of g.
private def IsComponentAdditive {n : ℕ} (v : SimpleGraph (Fin n) → ℝ) : Prop :=
  v ⊥ = 0 ∧ ∀ g : SimpleGraph (Fin n), v g = ∑ᶠ C : g.ConnectedComponent, v (componentNet g C)

-- Strongly efficient network: v(g) ≥ v(g') for every network g'.
private def IsEfficient {n : ℕ} (v : SimpleGraph (Fin n) → ℝ) (g : SimpleGraph (Fin n)) : Prop :=
  ∀ g' : SimpleGraph (Fin n), v g' ≤ v g

-- Allocation rule: payoffs sum to v(g) whenever v(empty) = 0.
private def IsAllocationRule {n : ℕ}
    (Y : SimpleGraph (Fin n) → (SimpleGraph (Fin n) → ℝ) → Fin n → ℝ) : Prop :=
  ∀ (g : SimpleGraph (Fin n)) (v : SimpleGraph (Fin n) → ℝ), v ⊥ = 0 → ∑ i, Y g v i = v g

-- Component balanced: for component additive v, the payoffs of the players of each component
-- with at least one link sum to the value of that component's subnetwork.
private def IsComponentBalanced {n : ℕ}
    (Y : SimpleGraph (Fin n) → (SimpleGraph (Fin n) → ℝ) → Fin n → ℝ) : Prop :=
  ∀ v : SimpleGraph (Fin n) → ℝ, IsComponentAdditive v →
    ∀ (g : SimpleGraph (Fin n)) (C : g.ConnectedComponent), componentNet g C ≠ ⊥ →
      ∑ᶠ i ∈ {i : Fin n | g.connectedComponentMk i = C}, Y g v i = v (componentNet g C)

-- Anonymous: relabeling players by a permutation relabels payoffs accordingly.
private def IsAnonymous {n : ℕ}
    (Y : SimpleGraph (Fin n) → (SimpleGraph (Fin n) → ℝ) → Fin n → ℝ) : Prop :=
  ∀ (φ : Equiv.Perm (Fin n)) (g : SimpleGraph (Fin n)) (v : SimpleGraph (Fin n) → ℝ)
    (i : Fin n),
    Y (g.map φ.toEmbedding) (fun g' => v (g'.map φ.symm.toEmbedding)) (φ i) = Y g v i

-- g plus the link ij.
private def addLink {n : ℕ} (g : SimpleGraph (Fin n)) (i j : Fin n) : SimpleGraph (Fin n) :=
  g ⊔ SimpleGraph.fromEdgeSet {s(i, j)}

-- g minus the link ij.
private def removeLink {n : ℕ} (g : SimpleGraph (Fin n)) (i j : Fin n) : SimpleGraph (Fin n) :=
  g \ SimpleGraph.fromEdgeSet {s(i, j)}

-- Pairwise stability of g for v and Y.
private def IsPairwiseStable {n : ℕ}
    (Y : SimpleGraph (Fin n) → (SimpleGraph (Fin n) → ℝ) → Fin n → ℝ)
    (v : SimpleGraph (Fin n) → ℝ) (g : SimpleGraph (Fin n)) : Prop :=
  (∀ i j : Fin n, g.Adj i j →
    Y (removeLink g i j) v i ≤ Y g v i ∧ Y (removeLink g i j) v j ≤ Y g v j) ∧
    ∀ i j : Fin n, i ≠ j → ¬ g.Adj i j → Y g v i < Y (addLink g i j) v i →
      Y (addLink g i j) v j < Y g v j

-- Connections-model payoff of player i.
private noncomputable def connectionsPayoff {n : ℕ} (δ c : ℝ) (g : SimpleGraph (Fin n))
    (i : Fin n) : ℝ :=
  open Classical in
  (∑ j ∈ Finset.univ.erase i, if g.Reachable i j then δ ^ g.dist i j else 0) -
    c * (Finset.univ.filter fun j => g.Adj i j).card

-- Connections-model value: the sum of the players' payoffs.
private noncomputable def connectionsValue {n : ℕ} (δ c : ℝ) (g : SimpleGraph (Fin n)) : ℝ :=
  ∑ i, connectionsPayoff δ c g i

-- The star with center k: the links kj for j ≠ k.
private def star {n : ℕ} (k : Fin n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a b => a = k ∨ b = k

/-- **Jackson–Wolinsky theorem: pairwise stability versus efficiency.**

Matthew O. Jackson and Asher Wolinsky, *A Strategic Model of Social and Economic Networks*, Journal
of Economic Theory 71(1), 1996, https://doi.org/10.1006/jeth.1996.0108 (Section 4, Theorem 1, for
item 1, and Section 3.1, Proposition 1, for item 2; not read; unverified) states that no anonymous,
component balanced allocation rule makes some efficient network pairwise stable for every component
additive value function, and characterizes the efficient networks of the connections model.
The statement to prove here:

The players form the finite set $N = \{1, \dots, n\}$. A network $g$ is a simple graph on $N$,
whose edges are called links; $\varnothing$ is the network with no links, $g + ij$ is $g$ with
the link $ij$ added and $g - ij$ is $g$ with the link $ij$ removed. For a connected component
$C$ of $g$, the component subnetwork $g|_C$ consists of the links of $g$ between players of
$C$. A value function assigns a real number $v(g)$ to every network. It is component additive
when $v(\varnothing) = 0$ and $v(g) = \sum_C v(g|_C)$ for every network $g$, the sum running
over the connected components $C$ of $g$. A network $g$ is efficient for $v$ when
$v(g') \le v(g)$ for every network $g'$. A map $Y$ assigning a payoff $Y_i(g, v)$ to each
player $i$, network $g$ and value function $v$ is an allocation rule when
$\sum_{i \in N} Y_i(g, v) = v(g)$ whenever $v(\varnothing) = 0$. It is component balanced when,
for every component additive $v$, every network $g$ and every connected component $C$ of $g$
with $g|_C \ne \varnothing$, the payoffs $Y_i(g, v)$ of the players $i \in C$ sum to $v(g|_C)$.
It is anonymous when, for every permutation $\varphi$ of $N$, writing $g^\varphi$ for $g$ with
every player $i$ relabeled $\varphi(i)$ and $v^\varphi$ for the value function
$v^\varphi(h) = v(h^{\varphi^{-1}})$, one has $Y_{\varphi(i)}(g^\varphi, v^\varphi) = Y_i(g, v)$
for every $g$, $v$ and $i$. A network $g$ is pairwise stable for $v$ and $Y$ when, for every
link $ij$ of $g$, $Y_i(g - ij, v) \le Y_i(g, v)$ and $Y_j(g - ij, v) \le Y_j(g, v)$, and for
all players $i \ne j$ not linked in $g$, $Y_i(g + ij, v) > Y_i(g, v)$ implies
$Y_j(g + ij, v) < Y_j(g, v)$.

In the connections model with parameters $\delta$ and $c$, player $i$'s payoff in $g$ is
$u_i(g) = \sum_{j \ne i} \delta^{t(ij)} - c \cdot |\{ j : ij \in g \}|$, where $t(ij)$ is the
length of a shortest path from $i$ to $j$ in $g$ and the term is $0$ when no path exists, and
the value is $v(g) = \sum_{i \in N} u_i(g)$. The star with center $k$ is the network whose
links are $kj$ for all $j \ne k$.

Let $n \ge 3$. Then:

1. there is no allocation rule $Y$ that is anonymous and component balanced and such that for
   every component additive value function $v$ some network efficient for $v$ is pairwise
   stable for $v$ and $Y$;
2. for all $\delta, c$ with $0 < \delta < 1$ and $c > 0$, in the connections model: if
   $c < \delta - \delta^2$, a network is efficient if and only if it is the complete network;
   if $\delta - \delta^2 < c < \delta + \frac{(n - 2) \delta^2}{2}$, a network is efficient if
   and only if it is a star with some center; and if $c > \delta + \frac{(n - 2)\delta^2}{2}$,
   a network is efficient if and only if it is the empty network.

Sources: Matthew O. Jackson and Asher Wolinsky, *A Strategic Model of Social and Economic
Networks*, Journal of Economic Theory 71(1), 1996, https://doi.org/10.1006/jeth.1996.0108, Section
4, Theorem 1 (item 1) (not read; unverified), and Section 3.1, Proposition 1 (item 2) (not read;
unverified). -/
public theorem_wanted jacksonWolinsky (n : ℕ) (hn : 3 ≤ n) :
    (¬ ∃ Y : SimpleGraph (Fin n) → (SimpleGraph (Fin n) → ℝ) → Fin n → ℝ,
        IsAllocationRule Y ∧ IsAnonymous Y ∧ IsComponentBalanced Y ∧
          ∀ v : SimpleGraph (Fin n) → ℝ, IsComponentAdditive v →
            ∃ g : SimpleGraph (Fin n), IsEfficient v g ∧ IsPairwiseStable Y v g) ∧
      ∀ δ c : ℝ, 0 < δ → δ < 1 → 0 < c →
        (c < δ - δ ^ 2 →
          ∀ g : SimpleGraph (Fin n), IsEfficient (connectionsValue δ c) g ↔ g = ⊤) ∧
        (δ - δ ^ 2 < c → c < δ + ((n : ℝ) - 2) * δ ^ 2 / 2 →
          ∀ g : SimpleGraph (Fin n), IsEfficient (connectionsValue δ c) g ↔ ∃ k, g = star k) ∧
        (δ + ((n : ℝ) - 2) * δ ^ 2 / 2 < c →
          ∀ g : SimpleGraph (Fin n), IsEfficient (connectionsValue δ c) g ↔ g = ⊥)

end WantedExt.Economics.NetworkFormationStabilityWanted
