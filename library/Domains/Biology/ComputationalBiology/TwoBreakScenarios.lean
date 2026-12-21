/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# 2-break scenarios on Eulerian 2-edge-coloured multigraphs

This is the model of Simonaitis, Chateau and Swenson for rearrangement scenarios with costs. A
graph (`TwoColouredGraph`) is a finite multigraph on a vertex type `V` whose edges are black or
gray; an edge is an unordered pair of vertices, a loop when the two are equal, and parallel edges
are repeated elements of the multisets of black and gray edges. It is Eulerian
(`TwoColouredGraph.IsEulerian`) when every vertex meets as many black as gray edge ends, and
`TwoColouredGraph.numEdges` is its number `e(G)` of black edges. Breakpoint graphs of two genomes,
also of genomes with unequal gene content, are such graphs. Two genomes on the same extremities
given as involutions without fixed points, as in
`Domains.Biology.ComputationalBiology.IntermediateGenomes`, give a circle
(`TwoColouredGraph.IsCircle`), in which every vertex meets one black and one gray edge: the
adjacencies of the first genome are its black edges and those of the second its gray edges.

A 2-break (`twoBreak`, `IsTwoBreak`) replaces two black edges `{x₁, x₂}` and `{x₃, x₄}` by
`{x₁, x₃}` and `{x₂, x₄}`; it is recorded as the exchange of the multiset of edges it removes
for the multiset of edges it adds (`Exchange`). A scenario (`IsScenario`) is a list of 2-breaks
after which the black and the gray edges agree as multisets, and it is parsimonious
(`IsParsimonious`) when no scenario is shorter. A decomposition (`IsCycleDecomposition`) shares
the edges out among nonempty Eulerian parts, `maxCycles` is the largest number `c(G)` of parts,
and a scenario splits along a decomposition (`SplitsAlong`) when each of its 2-breaks can be
given to one part so that the 2-breaks of every part form a scenario for it. A cost function on
exchanges gives the cost of a scenario (`cost`) and the least cost `MCPS_φ(G)` of a parsimonious
scenario (`mcpsCost`). An alternating closed walk through every edge of a graph
(`IsAlternatingEulerCircuit`) unfolds it into the circle `circle` on the positions of the walk.

## References

* [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
  rearrangement under Double Cut and Join* (Sections 1, 1.1, 2.1, 2.2, 3 and
  3.1)][simonaitis2018framework]
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.TwoBreakScenarios

/-! ### Graphs -/

/-- **2-edge-coloured multigraph.** A pair $G = (E^b, E^g)$ of finite multisets of edges on a
vertex type $V$: the black edges $E^b$ and the gray edges $E^g$. An edge is an unordered pair
$\{u, v\}$ of vertices, a loop when $u = v$, and parallel edges are repeated elements of the
multiset.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Section 2.1)][simonaitis2018framework]. -/
structure TwoColouredGraph (V : Type*) where
  /-- The black edges. -/
  black : Multiset (Sym2 V)
  /-- The gray edges. -/
  gray : Multiset (Sym2 V)

namespace TwoColouredGraph

variable {V : Type*}

/-- **Number of black edges.** For a 2-edge-coloured multigraph $G = (E^b, E^g)$, the number
$e(G) = |E^b|$ of its black edges, counted with multiplicity.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Section 2.1)][simonaitis2018framework]. -/
def numEdges (G : TwoColouredGraph V) : ℕ := Multiset.card G.black

variable [DecidableEq V]

/-- **Black degree of a vertex.** For a 2-edge-coloured multigraph $G$ and a vertex $v$, the
number $d_b(G, v)$ of ends of black edges at $v$: a black edge $\{u, w\}$ with $u \ne w$ counts
once when $v$ is $u$ or $w$, a black loop at $v$ counts twice, and parallel edges count
separately.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Definition 1)][simonaitis2018framework]. -/
def blackDegree (G : TwoColouredGraph V) (v : V) : ℕ := (G.black.bind Sym2.toMultiset).count v

/-- **Gray degree of a vertex.** For a 2-edge-coloured multigraph $G$ and a vertex $v$, the
number $d_g(G, v)$ of ends of gray edges at $v$: a gray edge $\{u, w\}$ with $u \ne w$ counts
once when $v$ is $u$ or $w$, a gray loop at $v$ counts twice, and parallel edges count separately.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Definition 1)][simonaitis2018framework]. -/
def grayDegree (G : TwoColouredGraph V) (v : V) : ℕ := (G.gray.bind Sym2.toMultiset).count v

/-- **Eulerian 2-edge-coloured multigraph.** A 2-edge-coloured multigraph $G$ is Eulerian when
$d_b(G, v) = d_g(G, v)$ for every vertex $v$: each vertex meets as many ends of black edges as of
gray edges.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Definition 1)][simonaitis2018framework]. -/
def IsEulerian (G : TwoColouredGraph V) : Prop := ∀ v, G.blackDegree v = G.grayDegree v

/-- **Circle.** A 2-edge-coloured multigraph $G$ is a circle when every vertex meets exactly one
end of a black edge and one end of a gray edge: $d_b(G, v) = d_g(G, v) = 1$ for every vertex $v$.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Section 1)][simonaitis2018framework]. -/
def IsCircle (G : TwoColouredGraph V) : Prop := ∀ v, G.blackDegree v = 1 ∧ G.grayDegree v = 1

end TwoColouredGraph

open TwoColouredGraph

/-! ### 2-breaks and scenarios -/

/-- **Exchange of edges.** A pair $(R, A)$ of finite multisets of edges on a vertex type $V$:
the edges $R$ that a step of a scenario removes from the black edges and the edges $A$ that it
adds to them.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Definition 2)][simonaitis2018framework]. -/
abbrev Exchange (V : Type*) := Multiset (Sym2 V) × Multiset (Sym2 V)

/-- **The 2-break on four vertices.** For vertices $x_1, x_2, x_3, x_4$, the exchange that
removes the edges $\{x_1, x_2\}$ and $\{x_3, x_4\}$ and adds the edges $\{x_1, x_3\}$ and
$\{x_2, x_4\}$. Swapping $x_3$ and $x_4$ gives the other way of rejoining the four ends, by
$\{x_1, x_4\}$ and $\{x_2, x_3\}$.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Definition 2)][simonaitis2018framework]. -/
def twoBreak {V : Type*} (x₁ x₂ x₃ x₄ : V) : Exchange V :=
  ({s(x₁, x₂), s(x₃, x₄)}, {s(x₁, x₃), s(x₂, x₄)})

/-- **2-break.** An exchange $(R, A)$ of edges on $V$ is a 2-break when it removes two edges
$\{x_1, x_2\}$ and $\{x_3, x_4\}$ and adds $\{x_1, x_3\}$ and $\{x_2, x_4\}$ for some vertices
$x_1, x_2, x_3, x_4$ of $V$.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Definition 2 and Section 3)][simonaitis2018framework];
its Definition 2, for two edges, also counts rejoining the four ends as they were. -/
def IsTwoBreak {V : Type*} (m : Exchange V) : Prop := ∃ x₁ x₂ x₃ x₄ : V, m = twoBreak x₁ x₂ x₃ x₄

variable {V : Type*}

/-- **Cost of a scenario.** For a cost function $\varphi$ on exchanges of edges on $V$, the cost
of a list $\rho$ of exchanges is the sum of the costs $\varphi(m)$ of its entries $m$, with
repetition.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Section 3)][simonaitis2018framework]. -/
def cost (φ : Exchange V → ℝ) (ρ : List (Exchange V)) : ℝ := (ρ.map φ).sum

section Scenarios

variable [DecidableEq V]

/-- **2-break scenario from a multiset of black edges.** For finite multisets $B$ and $E^g$ of
edges, a list $\rho = (m_1, \dots, m_k)$ of exchanges is a scenario from $B$ to $E^g$ when every
$m_i = (R_i, A_i)$ is a 2-break whose removed edges $R_i$ are among the black edges reached
before it, the black edges after $m_i$ being those before with the edges of $R_i$ taken out and
those of $A_i$ put in, with multiplicity, starting from $B$; and the black edges reached after
$m_k$ (after no step at all when $k = 0$, so $B$ itself) equal $E^g$ as a multiset.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Definition 2 and Section 2.1)][simonaitis2018framework].
-/
def IsScenarioFrom (gray : Multiset (Sym2 V)) : Multiset (Sym2 V) → List (Exchange V) → Prop
  | black, [] => black = gray
  | black, m :: ρ => IsTwoBreak m ∧ m.1 ≤ black ∧ IsScenarioFrom gray (black - m.1 + m.2) ρ

/-- **2-break scenario.** A list $\rho$ of 2-breaks is a scenario for a 2-edge-coloured multigraph
$G = (E^b, E^g)$ when, applied in order to the black edges, starting from $E^b$ and leaving the
gray edges as they are, each 2-break removes two black edges present at that point, and at the
end the graph is terminal: its multisets of black and gray edges are equal, so that every black
edge is matched by a gray edge with the same ends, with multiplicity. The length of $\rho$ is its
number of 2-breaks.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Section 2.1)][simonaitis2018framework]. -/
def IsScenario (G : TwoColouredGraph V) (ρ : List (Exchange V)) : Prop :=
  IsScenarioFrom G.gray G.black ρ

/-- **Parsimonious scenario.** A 2-break scenario $\rho$ for a 2-edge-coloured multigraph $G$ is
parsimonious when it has the least length: no scenario for $G$ is shorter.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Sections 2.2 and 3)][simonaitis2018framework]. -/
def IsParsimonious (G : TwoColouredGraph V) (ρ : List (Exchange V)) : Prop :=
  IsScenario G ρ ∧ ∀ ρ', IsScenario G ρ' → ρ.length ≤ ρ'.length

/-! ### Cycle decompositions -/

/-- **Alternating cycle decomposition.** A list $D = (H_1, \dots, H_k)$ of 2-edge-coloured
multigraphs is a decomposition of $G$ when the black edges of the parts $H_i$ add up to the black
edges of $G$ and their gray edges to the gray edges of $G$, as multisets, so that each edge of
$G$, counted with multiplicity, lies in exactly one part; and every part is Eulerian and has a
black edge. The parts need not be connected; a part with several edge-disjoint Eulerian pieces
is counted once.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Definition 1 and Sections 2.1 and
2.2)][simonaitis2018framework], where the parts are called alternating cycles, a cycle being
alternating when it is Eulerian. -/
def IsCycleDecomposition (G : TwoColouredGraph V) (D : List (TwoColouredGraph V)) : Prop :=
  (D.map (·.black)).sum = G.black ∧ (D.map (·.gray)).sum = G.gray ∧
    ∀ H ∈ D, H.black ≠ 0 ∧ H.IsEulerian

/-- **Number of cycles of a maximum alternating cycle decomposition.** For a 2-edge-coloured
multigraph $G$, the largest number $c(G)$ of parts of a decomposition of $G$ into nonempty
Eulerian parts (`IsCycleDecomposition`), taken as a supremum in $\mathbb{N}$; it is $0$ when $G$
has no decomposition.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Section 2.1)][simonaitis2018framework]. -/
noncomputable def maxCycles (G : TwoColouredGraph V) : ℕ :=
  sSup {k | ∃ D, IsCycleDecomposition G D ∧ D.length = k}

/-- **Maximum alternating cycle decomposition.** A decomposition $D$ of a 2-edge-coloured
multigraph $G$ into nonempty Eulerian parts (`IsCycleDecomposition`) with the largest number of
parts: no decomposition of $G$ has more parts than $D$.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Section 2.1)][simonaitis2018framework]. -/
def IsMaxCycleDecomposition (G : TwoColouredGraph V) (D : List (TwoColouredGraph V)) : Prop :=
  IsCycleDecomposition G D ∧ ∀ D', IsCycleDecomposition G D' → D'.length ≤ D.length

/-- **Simple cycle.** A 2-edge-coloured multigraph $G$ is a simple cycle when it is Eulerian and
$c(G) = 1$, where $c(G)$ is the largest number of parts of a decomposition of $G$ into nonempty
Eulerian parts (`maxCycles`): $G$ has a black edge and does not split into two or more
edge-disjoint nonempty Eulerian parts.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Section 2.1)][simonaitis2018framework]. -/
def IsSimpleCycle (G : TwoColouredGraph V) : Prop := G.IsEulerian ∧ maxCycles G = 1

/-- **Scenario split along a decomposition.** A list $\rho$ of 2-breaks splits along a list
$D = (H_0, \dots, H_{k-1})$ of 2-edge-coloured multigraphs when each 2-break of $\rho$ can be
assigned a part so that, for every part $H_p$, the 2-breaks assigned to it, in their order in
$\rho$, form a scenario for $H_p$.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Section 2.2 and the proof of
Theorem 2)][simonaitis2018framework]. -/
def SplitsAlong (ρ : List (Exchange V)) (D : List (TwoColouredGraph V)) : Prop :=
  ∃ a : List ℕ, a.length = ρ.length ∧ (∀ p ∈ a, p < D.length) ∧
    ∀ (p : ℕ) (hp : p < D.length),
      IsScenario D[p] (((ρ.zip a).filter fun x => x.2 == p).map Prod.fst)

/-! ### Least costs -/

/-- **Minimum cost of a parsimonious scenario.** For a cost function $\varphi$ on exchanges and a
2-edge-coloured multigraph $G$, the number $\mathrm{MCPS}_\varphi(G)$, the infimum in
$\mathbb{R}$ of the costs (`cost`) of the parsimonious scenarios for $G$; it is $0$ when $G$ has
no scenario.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Section 3)][simonaitis2018framework]. -/
noncomputable def mcpsCost (φ : Exchange V → ℝ) (G : TwoColouredGraph V) : ℝ :=
  sInf (cost φ '' {ρ | IsParsimonious G ρ})

end Scenarios

/-- **Image of an exchange.** For a map $f : W \to V$ and an exchange $(R, A)$ of edges on $W$,
the exchange of edges on $V$ whose removed and added edges are the images $\{f(u), f(w)\}$ of the
edges $\{u, w\}$ of $R$ and of $A$, with multiplicity.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Section 3.1)][simonaitis2018framework]. -/
def mapExchange {W : Type*} (f : W → V) (m : Exchange W) : Exchange V :=
  (m.1.map (Sym2.map f), m.2.map (Sym2.map f))

/-! ### Eulerian circles -/

/-- **Black steps of a closed walk.** For $n$ and vertices $w_0, \dots, w_{2n-1}$ (a map
`Fin (2 * n) → V`), the multiset of the $n$ edges $\{w_{2k}, w_{2k+1}\}$ for $k < n$.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Section 3.1)][simonaitis2018framework]. -/
def walkBlack {n : ℕ} (w : Fin (2 * n) → V) : Multiset (Sym2 V) :=
  (Finset.univ : Finset (Fin n)).val.map fun k : Fin n =>
    s(w ⟨2 * k, by have := k.isLt; omega⟩, w ⟨2 * k + 1, by have := k.isLt; omega⟩)

/-- **Gray steps of a closed walk.** For $n$ and vertices $w_0, \dots, w_{2n-1}$ (a map
`Fin (2 * n) → V`), the multiset of the $n$ edges $\{w_{2k+1}, w_{2k+2}\}$ for $k < n$, the
indices taken modulo $2n$, so that the last one is $\{w_{2n-1}, w_0\}$.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Section 3.1)][simonaitis2018framework]. -/
def walkGray {n : ℕ} (w : Fin (2 * n) → V) : Multiset (Sym2 V) :=
  (Finset.univ : Finset (Fin n)).val.map fun k : Fin n =>
    s(w ⟨2 * k + 1, by have := k.isLt; omega⟩,
      w ⟨(2 * k + 2) % (2 * n), Nat.mod_lt _ (by have := k.isLt; omega)⟩)

/-- **Alternating Eulerian circuit.** For a 2-edge-coloured multigraph $G$ with $e = e(G)$ black
edges, a sequence $w_0, \dots, w_{2e-1}$ of vertices such that the closed walk
$w_0 w_1 \cdots w_{2e-1} w_0$ alternates black and gray edges, starting with a black one, and
passes through every edge of $G$ exactly once: its black steps $\{w_{2k}, w_{2k+1}\}$ are the
black edges of $G$ and its gray steps $\{w_{2k+1}, w_{2k+2}\}$, indices modulo $2e$, are the gray
edges of $G$, as multisets.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Section 3.1)][simonaitis2018framework]. -/
def IsAlternatingEulerCircuit (G : TwoColouredGraph V) (w : Fin (2 * G.numEdges) → V) : Prop :=
  walkBlack w = G.black ∧ walkGray w = G.gray

/-- **Circle of a closed alternating walk.** For $n$, the 2-edge-coloured multigraph on the
positions $u_0, \dots, u_{2n-1}$ (the elements of `Fin (2 * n)`) with the black edges
$\{u_{2k}, u_{2k+1}\}$ and the gray edges $\{u_{2k+1}, u_{2k+2}\}$ for $k < n$, indices modulo
$2n$: the closed walk $u_0 u_1 \cdots u_{2n-1} u_0$ with alternating colours.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Section 3.1)][simonaitis2018framework]. -/
def circle (n : ℕ) : TwoColouredGraph (Fin (2 * n)) := ⟨walkBlack id, walkGray id⟩

private theorem count_toMultiset_mk [DecidableEq V] (a b v : V) :
    (s(a, b)).toMultiset.count v = (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  change Multiset.count v (a ::ₘ {b}) = _
  rw [Multiset.count_cons, Multiset.count_singleton, Nat.add_comm]

private theorem count_bind_walk [DecidableEq V] {n : ℕ} (f : Fin n → Sym2 V) (v : V) :
    (((Finset.univ : Finset (Fin n)).val.map f).bind Sym2.toMultiset).count v =
      ∑ k, (f k).toMultiset.count v := by
  rw [Multiset.bind_map, Multiset.count_bind, Finset.sum_eq_multiset_sum]

private theorem mod_two_mul {n k : ℕ} (hk : k < n) :
    (2 * k + 2) % (2 * n) = if k + 1 = n then 0 else 2 * k + 2 := by
  split_ifs with h
  · rw [show 2 * k + 2 = 2 * n by omega, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

-- Every position of `circle n` meets exactly one black and one gray edge.
private theorem isCircle_circle (n : ℕ) : (circle n).IsCircle := by
  intro v
  obtain ⟨v, hv⟩ := v
  have hn : 0 < n := by omega
  constructor
  · change (((Finset.univ : Finset (Fin n)).val.map _).bind Sym2.toMultiset).count _ = 1
    rw [count_bind_walk]
    simp only [count_toMultiset_mk, id, Fin.ext_iff]
    rw [Finset.sum_eq_single ⟨v / 2, by omega⟩]
    · dsimp only
      split_ifs <;> omega
    · intro k _ hk
      have : k.1 ≠ v / 2 := fun h => hk (Fin.ext h)
      split_ifs <;> omega
    · simp
  · change (((Finset.univ : Finset (Fin n)).val.map _).bind Sym2.toMultiset).count _ = 1
    rw [count_bind_walk]
    simp only [count_toMultiset_mk, id, Fin.ext_iff]
    by_cases hodd : v % 2 = 1
    · rw [Finset.sum_eq_single ⟨v / 2, by omega⟩]
      · have := mod_two_mul (n := n) (k := v / 2) (by omega)
        dsimp only
        simp only [this]
        split_ifs <;> omega
      · intro k _ hk
        have : k.1 ≠ v / 2 := fun h => hk (Fin.ext h)
        have := mod_two_mul k.isLt
        simp only [this]
        split_ifs <;> omega
      · simp
    · obtain ⟨K, hK, hKv⟩ : ∃ K, K < n ∧ (if K + 1 = n then 0 else 2 * K + 2) = v := by
        rcases Nat.eq_zero_or_pos v with h0 | h0
        · exact ⟨n - 1, by omega, by split_ifs <;> omega⟩
        · exact ⟨v / 2 - 1, by omega, by split_ifs <;> omega⟩
      rw [Finset.sum_eq_single ⟨K, hK⟩]
      · have hm := mod_two_mul (n := n) (k := K) hK
        dsimp only
        simp only [hm]
        split_ifs at hKv ⊢ <;> omega
      · intro k _ hk
        have hk' : k.1 ≠ K := fun h => hk (Fin.ext h)
        have hm := mod_two_mul k.isLt
        simp only [hm]
        have := k.isLt
        split_ifs at hKv ⊢ <;> omega
      · simp

end Domains.Biology.ComputationalBiology.TwoBreakScenarios
