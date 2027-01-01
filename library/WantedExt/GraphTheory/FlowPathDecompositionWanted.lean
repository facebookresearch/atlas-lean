/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.List.Defs
public import MathlibExt.Combinatorics.Graph.MaxFlowMinCut

/-!
# Path decomposition of integral flows

A feasible integral `s`-`t` flow of value `k` is carried by `k` simple `s`-`t` paths: each arc
lies on at most as many of the paths as the flow it carries, and what remains after removing one
unit of flow along each path is conserved at every vertex.

Flows are those of `MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted`: functions on ordered
pairs of vertices of a finite type, with value the net outflow from the source. A path is the list
of its vertices, and its arcs are the pairs of consecutive vertices.

Sources:
- L. R. Ford Jr. and D. R. Fulkerson, *Flows in Networks*, Princeton University Press, 1962
  (not read; unverified).
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003
  (not read; unverified).
- J. Erickson, *Algorithms*, 1st edition, 2019, Chapter 10, Section 10.5 (Combining and
  Decomposing Flows), Flow Decomposition Theorem and its proof,
  <https://jeffe.cs.illinois.edu/teaching/algorithms/>
- D. P. Williamson, *Network Flow Algorithms*, Cambridge University Press, 2019, Section 2.5,
  Lemma 2.20, p. 41, <https://www.networkflowalgs.com/>
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.GraphTheory.FlowPathDecompositionWanted

open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted

/-- **Arcs of a vertex sequence.** For a list $p = [v_0, \dots, v_\ell]$ of vertices, its arcs are
the ordered pairs $(v_i, v_{i+1})$ of consecutive vertices, for $0 \le i < \ell$. -/
abbrev arcs {V : Type*} (p : List V) := p.consecutivePairs

/-- **Simple path between two vertices.** A list $p$ of vertices is a simple $s$-$t$ path if it
starts at $s$, ends at $t$ and visits no vertex twice. Its arcs are its pairs of consecutive
vertices. -/
def IsSimplePath {V : Type*} (s t : V) (p : List V) : Prop :=
  p.head? = some s ∧ p.getLast? = some t ∧ p.Nodup

/-- **Path load of an arc.** For a family $P_1, \dots, P_k$ of vertex lists and an ordered pair
$(u, v)$, the number of indices $i$ such that $(u, v)$ is an arc of $P_i$. -/
def pathLoad {V : Type*} [DecidableEq V] {k : ℕ} (P : Fin k → List V) (u v : V) : ℕ :=
  (Finset.univ.filter fun i => (u, v) ∈ arcs (P i)).card

/-- **Path decomposition of integral flows.** Let $V$ be a finite set, $c : V \times V \to
\mathbb{R}$ a capacity function, $s \ne t$ vertices and $f$ a feasible $s$-$t$ flow for $c$
whose values $f(u, v)$ are all integers, with value $k \in \mathbb{N}$. Then there are $k$ simple
$s$-$t$ paths $P_1, \dots, P_k$, each using only arcs with positive flow, such that every arc
$(u, v)$ lies on at most $f(u, v)$ of them. Moreover the remainder $f - \sum_i \chi_{P_i}$, where
$\chi_{P_i}$ is $1$ on the arcs of $P_i$ and $0$ elsewhere, is conserved at every vertex.

Source: L. R. Ford Jr. and D. R. Fulkerson, *Flows in Networks*, 1962 (not read; unverified), and
A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, 2003 (not read; unverified).
J. Erickson, *Algorithms*, 2019, Section 10.5, Flow Decomposition Theorem: every nonnegative
flow of nonnegative net value is a positive combination of directed $s$-$t$ paths and directed
cycles.
D. P. Williamson, *Network Flow Algorithms*, 2019, Lemma 2.20 (p. 41), states the decomposition
into flows on simple $s$-$t$ paths and cycles. These two sources do not prove the integral form or
the conservation of the remainder. -/
theorem_wanted exists_simplePaths_of_integral_flow {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) {s t : V} (hst : s ≠ t) {f : V → V → ℝ}
    (hf : IsFeasibleFlow cap s t f) (hint : ∀ u v, ∃ n : ℤ, f u v = n) {k : ℕ}
    (hk : flowValue s f = k) :
    ∃ P : Fin k → List V,
      (∀ i, IsSimplePath s t (P i)) ∧
      (∀ i, ∀ e ∈ arcs (P i), 0 < f e.1 e.2) ∧
      (∀ u v, (pathLoad P u v : ℝ) ≤ f u v) ∧
      ∀ v, ∑ u : V, (f u v - pathLoad P u v) = ∑ w : V, (f v w - pathLoad P v w)

end MathlibExt.GraphTheory.FlowPathDecompositionWanted
