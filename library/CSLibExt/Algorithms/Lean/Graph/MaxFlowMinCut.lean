/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.EdmondsKarp
public import MathlibExt.Combinatorics.EndpointMapMultigraph
public import Mathlib.Data.Finset.Max
public import MathlibExt.Combinatorics.Graph.MaxFlowMinCut
import MathlibExt.Combinatorics.Graph.ArcNetwork
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edmonds-Karp computes a maximum flow and a minimum cut

The algorithmic side of the max-flow min-cut theorem. MathlibExt's
`MathlibExt/Combinatorics/Graph/MaxFlowMinCut.lean` proves the theorem for real capacity matrices
by compactness (`max_flow_min_cut`: a maximum flow exists and equals a minimum cut capacity), and
`MathlibExt/Combinatorics/Graph/IntegralFlow.lean` proves integrality the same way. This module
connects the executable Edmonds-Karp algorithm (`Graph/EdmondsKarp.lean`, integral capacities on
`Fin n`, skew-symmetric integer flows) to MathlibExt's definitions `IsFeasibleFlow`, `flowValue`,
`IsSTCut` and `cutCapacity`, so the maximum flow, the minimum cut and the integral optimum are
computed rather than shown to exist.

Main results:

* `realCap`, `arcFlow`, `realFlow`: capacities and flows in MathlibExt's real, nonnegative arc
  representation (a skew flow's positive part, `flow_eq_arcFlow_sub`);
  `isFeasibleFlow_realFlow`, `flowValue_realFlow`, `cutCapacity_realCap`: feasibility, flow
  value and cut capacity agree across the representations.
* `edmondsKarp_max_flow_min_cut`: **`edmondsKarp` computes a maximum flow**, in the shape of
  MathlibExt's `max_flow_min_cut`: feasible, at least every feasible real flow, at most every
  cut, and equal to the capacity of its certificate cut `residualCut` (`isSTCut_residualCut`);
  `cutCapacity_residualCut_le`: that cut is a minimum cut.
* `exists_nat_max_flow`: **integral capacities have an integral maximum flow**, natural-valued
  on every arc, given by `edmondsKarp`.

Related: the Bertsimas-Tsitsiklis blueprint (`FormalizedTextbooks/BertsimasLinearOptimization`,
chapter 7, maximum flow) plans Ford-Fulkerson termination and Theorem 7.10 with no Lean yet.

## Cost model

The terminal-cut section bounds the sum of assumed oracle charges, not elapsed time.
`Graph/EdmondsKarp.lean` documents the implementation-level cost of the reference algorithm.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Graph.MaxFlowMinCut

open Cslib.Algorithms.Lean.EdmondsKarp
open DirectedAdjacency BreadthFirstSearch
open scoped BigOperators

local notation "MFC.IsFeasibleFlow" =>
  MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.IsFeasibleFlow
local notation "MFC.flowValue" =>
  MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.flowValue
local notation "MFC.IsSTCut" =>
  MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.IsSTCut
local notation "MFC.cutCapacity" =>
  MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity

variable {n : ℕ}

/-- **Real capacities.** For a capacity function $c$ on the vertices $0, \dots, n-1$ with
natural-number values, the real capacities are the same values viewed as real numbers,
$(u, v) \mapsto c(u, v) \in \mathbb{R}$. -/
def realCap (capacity : Fin n → Fin n → ℕ) : Fin n → Fin n → ℝ := fun u v => (capacity u v : ℝ)

/-- **Arc flow of an integer flow.** For an integer flow matrix $f$ on the vertices
$0, \dots, n-1$, its arc flow is the natural-number matrix whose entry at $(u, v)$ is the positive
part $\max(f(u, v), 0)$ of $f(u, v)$. -/
def arcFlow (flow : Flow n) : Fin n → Fin n → ℕ := fun u v => (flow u v).toNat

/-- **Real arc flow.** For an integer flow matrix $f$ on the vertices $0, \dots, n-1$, its real
arc flow is the function $(u, v) \mapsto \max(f(u, v), 0)$, the arc flow of $f$, viewed as real
numbers. -/
def realFlow (flow : Flow n) : Fin n → Fin n → ℝ := fun u v => (arcFlow flow u v : ℝ)

/-- **A skew flow is the difference of its arc flows.** Let $f$ be an integer flow matrix on the
vertices $0, \dots, n-1$ that is skew-symmetric, $f(u, v) = -f(v, u)$ for all $u, v$, and let
$a(u, v) = \max(f(u, v), 0)$ be its arc flow. Then $f(u, v) = a(u, v) - a(v, u)$ for all
vertices $u$ and $v$. -/
theorem flow_eq_arcFlow_sub {flow : Flow n} (skew : ∀ u v, flow u v = -flow v u) (u v : Fin n) :
    flow u v = (arcFlow flow u v : ℤ) - (arcFlow flow v u : ℤ) := by
  simp only [arcFlow, skew v u]
  omega

theorem realFlow_sub {flow : Flow n} (skew : ∀ u v, flow u v = -flow v u) (u v : Fin n) :
    realFlow flow u v - realFlow flow v u = (flow u v : ℝ) := by
  rw [flow_eq_arcFlow_sub skew u v]
  simp only [realFlow, Int.cast_sub, Int.cast_natCast]

/-- **Net outflow in the arc representation.** Let $f$ be a skew-symmetric integer flow matrix on
the vertices $0, \dots, n-1$, so $f(u, v) = -f(v, u)$ for all $u, v$, and let
$a(u, v) = \max(f(u, v), 0)$ be its arc flow, viewed as real numbers. Then for every vertex $v$,
$\sum_w a(v, w) - \sum_u a(u, v) = \sum_w f(v, w)$, the net flow leaving $v$. -/
theorem sum_realFlow_sub {flow : Flow n} (skew : ∀ u v, flow u v = -flow v u) (v : Fin n) :
    (∑ w, realFlow flow v w) - ∑ u, realFlow flow u v = (EdmondsKarp.flowValue v flow : ℝ) := by
  rw [← Finset.sum_sub_distrib, EdmondsKarp.flowValue, Int.cast_sum]
  exact Finset.sum_congr rfl fun w _ => realFlow_sub skew v w

/-- **A feasible skew flow gives a feasible flow.** Let $c$ be a capacity function on the vertices
$0, \dots, n-1$ with natural-number values and let $s, t$ be vertices. If an integer flow matrix
$f$ is a feasible skew-symmetric $s$-$t$ flow for $c$, then its arc flow
$(u, v) \mapsto \max(f(u, v), 0)$, viewed as a real function, is a feasible $s$-$t$ flow for $c$
viewed as real capacities. -/
theorem isFeasibleFlow_realFlow {capacity : Fin n → Fin n → ℕ} {source sink : Fin n}
    {flow : Flow n} (h : IsFeasible capacity source sink flow) :
    MFC.IsFeasibleFlow (realCap capacity) source sink (realFlow flow) := by
  obtain ⟨skew, cap, cons⟩ := h
  refine ⟨fun u v => by simp [realFlow], fun u v => ?_, fun v hs ht => ?_⟩
  · have := cap u v
    simp only [realFlow, realCap, arcFlow]
    exact_mod_cast (by omega : (flow u v).toNat ≤ capacity u v)
  · have := sum_realFlow_sub skew v
    rw [cons v hs ht] at this
    push_cast at this
    linarith

theorem flowValue_realFlow {flow : Flow n} (skew : ∀ u v, flow u v = -flow v u) (s : Fin n) :
    MFC.flowValue s (realFlow flow) = (EdmondsKarp.flowValue s flow : ℝ) :=
  sum_realFlow_sub skew s

theorem cutCapacity_realCap (capacity : Fin n → Fin n → ℕ) (S : Finset (Fin n)) :
    MFC.cutCapacity (realCap capacity) S = (EdmondsKarp.cutCapacity capacity S : ℝ) := by
  simp only [MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity,
    EdmondsKarp.cutCapacity, realCap, Int.cast_sum, Int.cast_natCast]

/-- **The Edmonds-Karp residual cut separates source and sink.** Let $c$ be a capacity function
on the vertices $0, \dots, n-1$ with natural-number values and let $s \ne t$ be vertices. The set
of vertices reachable from $s$ in the residual graph of the flow computed by the Edmonds-Karp
algorithm on $c$, $s$, $t$ is an $s$-$t$ cut: it contains $s$ and not $t$. -/
theorem isSTCut_residualCut (capacity : Fin n → Fin n → ℕ) {source sink : Fin n}
    (hst : source ≠ sink) :
    MFC.IsSTCut source sink (residualCut capacity (edmondsKarp capacity source sink) source) := by
  refine ⟨?_, ?_⟩
  · simp only [residualCut, List.mem_toFinset]
    rw [order_mem_iff_reachable]
    exact Relation.ReflTransGen.refl
  · simp only [residualCut, List.mem_toFinset]
    rw [order_mem_iff_reachable]
    exact edmondsKarp_no_augmenting_path capacity hst

/-- **Edmonds-Karp computes a maximum flow and a minimum cut.** Let $c$ be a capacity function on
the vertices $0, \dots, n-1$ with natural-number values, viewed as real capacities, and let
$s \ne t$ be vertices. Let $f$ be the real arc flow of the flow computed by the Edmonds-Karp
algorithm on $c$, $s$, $t$ (its positive part, viewed as real numbers), and let $S_0$ be the set
of vertices reachable from $s$ in the residual graph of that flow. Then $f$ is a feasible $s$-$t$
flow for $c$; every feasible real-valued $s$-$t$ flow for $c$ has value at most the value of $f$;
the value of $f$ is at most the capacity of every $s$-$t$ cut; $S_0$ is an $s$-$t$ cut; and the
value of $f$ equals the capacity of $S_0$. -/
theorem edmondsKarp_max_flow_min_cut (capacity : Fin n → Fin n → ℕ) {source sink : Fin n}
    (hst : source ≠ sink) :
    MFC.IsFeasibleFlow (realCap capacity) source sink
        (realFlow (edmondsKarp capacity source sink)) ∧
      (∀ f : Fin n → Fin n → ℝ, MFC.IsFeasibleFlow (realCap capacity) source sink f →
        MFC.flowValue source f ≤
          MFC.flowValue source (realFlow (edmondsKarp capacity source sink))) ∧
      (∀ S : Finset (Fin n), MFC.IsSTCut source sink S →
        MFC.flowValue source (realFlow (edmondsKarp capacity source sink)) ≤
          MFC.cutCapacity (realCap capacity) S) ∧
      MFC.IsSTCut source sink (residualCut capacity (edmondsKarp capacity source sink) source) ∧
      MFC.flowValue source (realFlow (edmondsKarp capacity source sink)) =
        MFC.cutCapacity (realCap capacity)
          (residualCut capacity (edmondsKarp capacity source sink) source) := by
  have hfeas := edmondsKarp_feasible capacity source sink
  have hF := isFeasibleFlow_realFlow hfeas
  have hcut := isSTCut_residualCut capacity hst
  have heq : MFC.flowValue source (realFlow (edmondsKarp capacity source sink)) =
      MFC.cutCapacity (realCap capacity)
        (residualCut capacity (edmondsKarp capacity source sink) source) := by
    rw [flowValue_realFlow hfeas.1, cutCapacity_realCap, edmondsKarp_minCut capacity hst]
  refine ⟨hF, fun f hf => ?_, fun S hS => ?_, hcut, heq⟩
  · rw [heq]
    exact MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.flowValue_le_cutCapacity _ _ _ f hf
      _ hcut
  · exact MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.flowValue_le_cutCapacity _ _ _ _ hF
      S hS

/-- **No $s$-$t$ cut is smaller than the Edmonds–Karp residual cut.** Let $c$ be a capacity
function on the vertices $0, \dots, n-1$ with natural-number values, viewed as real capacities,
and let $s \ne t$ be vertices. Let $S_0$ be the set of vertices reachable from $s$ in the residual
graph of the flow computed by the Edmonds–Karp algorithm on $c$, $s$, $t$. Then for every $s$-$t$
cut $S$, the capacity of $S_0$ is at most the capacity of $S$. -/
theorem cutCapacity_residualCut_le (capacity : Fin n → Fin n → ℕ) {source sink : Fin n}
    (hst : source ≠ sink) {S : Finset (Fin n)} (hS : MFC.IsSTCut source sink S) :
    MFC.cutCapacity (realCap capacity)
        (residualCut capacity (edmondsKarp capacity source sink) source) ≤
      MFC.cutCapacity (realCap capacity) S := by
  obtain ⟨-, -, hle, -, heq⟩ := edmondsKarp_max_flow_min_cut capacity hst
  rw [← heq]
  exact hle S hS

/-- **Integral flow theorem.** Let $c$ be a capacity function on the vertices $0, \dots, n-1$
with natural-number values, viewed as real capacities, and let $s \ne t$ be vertices. Then there
is a natural-number valued function $f$ on pairs of vertices which, viewed as a real function, is
a feasible $s$-$t$ flow for $c$ whose value is at least the value of every feasible real-valued
$s$-$t$ flow for $c$.

The proof takes $f$ to be the arc flow of the flow computed by the Edmonds-Karp algorithm. -/
theorem exists_nat_max_flow (capacity : Fin n → Fin n → ℕ) {source sink : Fin n}
    (hst : source ≠ sink) :
    ∃ f : Fin n → Fin n → ℕ,
      MFC.IsFeasibleFlow (realCap capacity) source sink (fun u v => (f u v : ℝ)) ∧
      ∀ g : Fin n → Fin n → ℝ, MFC.IsFeasibleFlow (realCap capacity) source sink g →
        MFC.flowValue source g ≤ MFC.flowValue source (fun u v => (f u v : ℝ)) := by
  obtain ⟨hF, hmax, -⟩ := edmondsKarp_max_flow_min_cut capacity hst
  exact ⟨arcFlow (edmondsKarp capacity source sink), hF, hmax⟩

/-! ### A set-terminal oracle and its batched cost model -/

namespace TerminalCut

variable {E : Type*} [Fintype E]

/-- **Pair capacities of a weighted undirected multigraph.**
Sum the weights of the labelled edges from $u$ to $v$ in both orientations. A loop contributes
twice on the diagonal, which has no effect on cut capacities.

Source: [Li and Panigrahi, *Deterministic Minimum Cut in Poly-logarithmic Maximum Flows*
(§2, p. 7)][li2021deterministicmincutv2],
for weighted undirected cut boundaries. The symmetric matrix convention is used here. -/
def capacity (a b : E → Fin n) (w : E → ℕ) (u v : Fin n) : ℕ :=
  (∑ e, if a e = u ∧ b e = v then w e else 0) +
    ∑ e, if b e = u ∧ a e = v then w e else 0

private theorem capacity_cut (a b : E → Fin n) (w : E → ℕ) (S : Finset (Fin n)) :
    MFC.cutCapacity (realCap (capacity a b w)) S =
      ↑(∑ e ∈ EndpointMapMultigraph.cut a b S, w e) := by
  classical
  let W (e : E) : ℝ := w e
  let agg (a b : E → Fin n) := MathlibExt.Combinatorics.Graph.ArcNetwork.aggregate a b W
  have coe : realCap (capacity a b w) = fun u v ↦ agg a b u v + agg b a u v := by
    funext u v
    simp [realCap, capacity, agg, W, MathlibExt.Combinatorics.Graph.ArcNetwork.aggregate,
      Finset.sum_filter, Nat.cast_ite]
  have split : MFC.cutCapacity (fun u v ↦ agg a b u v + agg b a u v) S =
      MFC.cutCapacity (agg a b) S + MFC.cutCapacity (agg b a) S := by
    simp [MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity, Finset.sum_add_distrib]
  rw [coe, split, MathlibExt.Combinatorics.Graph.ArcNetwork.cutCapacity_aggregate_eq_sum_leaving,
    MathlibExt.Combinatorics.Graph.ArcNetwork.cutCapacity_aggregate_eq_sum_leaving]
  simp only [EndpointMapMultigraph.cut, Finset.sum_filter, Nat.cast_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e _
  by_cases ha : a e ∈ S <;> by_cases hb : b e ∈ S <;> simp [ha, hb, W]

/-- **Contracting two terminal sets onto representatives.**
Map vertices of $A$ to $s$, vertices of $B$ outside $A$ to $t$, and fix all others. When
$A,B$ are disjoint and $s\in A$, $t\in B$, this contracts each set onto its representative
without renumbering the vertices.

Source: [Li and Panigrahi, *Deterministic Minimum Cut in Poly-logarithmic Maximum Flows*
(proof of Theorem 2.2, pp. 7–9)][li2021deterministicmincutv2],
for terminal-group queries and contraction; the representative map is an implementation choice. -/
def collapse (A B : Finset (Fin n)) (s t v : Fin n) : Fin n :=
  if v ∈ A then s else if v ∈ B then t else v

/-- **A set-terminal query from one source–sink cut query.**
Collapse each nonempty terminal set onto one of its vertices, ask for a source–sink cut on
the resulting undirected network, and pull the returned side back to the original graph.
The vertex labels stay in place: unused labels in a contracted set become isolated.
Parallel edges add and loops cannot cross a cut. Correctness requires disjoint terminals.

Source: [Li and Panigrahi, *Deterministic Minimum Cut in Poly-logarithmic Maximum Flows*
(Theorem 2.2 and proof, pp. 7–9)][li2021deterministicmincutv2],
use maximum flow to cut between terminal groups. This executable realization is supplied here. -/
def oracleWith (solve : (Fin n → Fin n → ℕ) → Fin n → Fin n → Finset (Fin n))
    (a b : E → Fin n) (w : E → ℕ) (A B : Finset (Fin n))
    (hA : A.Nonempty) (hB : B.Nonempty) : Finset (Fin n) :=
  let s := A.min' hA
  let t := B.min' hB
  let q := collapse A B s t
  let c := capacity (q ∘ a) (q ∘ b) w
  let R := solve c s t
  Finset.univ.filter (fun v ↦ q v ∈ R)

/-- **Edmonds–Karp as a set-terminal maximum-flow oracle.**
Use the residual source side of one Edmonds–Karp run on the contracted capacity matrix to
answer a minimum-cut query between two nonempty disjoint sets of vertices.

Source: [Li and Panigrahi, *Deterministic Minimum Cut in Poly-logarithmic Maximum Flows*
(proof of Theorem 2.2, pp. 7–9)][li2021deterministicmincutv2],
for the set-terminal queries. This deterministic backend is an implementation choice. -/
def oracle (a b : E → Fin n) (w : E → ℕ) (A B : Finset (Fin n))
    (hA : A.Nonempty) (hB : B.Nonempty) : Finset (Fin n) :=
  oracleWith (fun c s t ↦ residualCut c (edmondsKarp c s t) s) a b w A B hA hB

/-- **A correct two-vertex cut oracle separates terminal sets optimally.**
Let $A$ and $B$ be disjoint, nonempty terminal sets of vertices in a finite undirected
multigraph with natural edge weights. Contract $A$ and $B$ onto their least vertices $s$ and
$t$. If the single contracted query returns a minimum source–sink cut, its pullback contains $A$,
avoids $B$, and minimizes the total weight of the labelled boundary. Correctness on unrelated
queries is unnecessary: in particular a randomized backend's success on this input suffices.
Weights may be zero and need not satisfy a size bound for correctness.

Source: [Li and Panigrahi, *Deterministic Minimum Cut in Poly-logarithmic Maximum Flows*
(proof of Theorem 2.2, pp. 7–9)][li2021deterministicmincutv2],
for set-terminal minimum-cut queries. The labelled-edge implementation and its treatment of
loops and zero weights are verified here. -/
theorem oracleWith_spec (solve : (Fin n → Fin n → ℕ) → Fin n → Fin n → Finset (Fin n))
    (a b : E → Fin n) (w : E → ℕ) (A B : Finset (Fin n))
    (hA : A.Nonempty) (hB : B.Nonempty) (hdis : Disjoint A B) :
    let s := A.min' hA
    let t := B.min' hB
    let q := collapse A B s t
    let c := capacity (q ∘ a) (q ∘ b) w
    let R := solve c s t
    MFC.IsSTCut s t R →
      (∀ Y, MFC.IsSTCut s t Y → MFC.cutCapacity (realCap c) R ≤ MFC.cutCapacity (realCap c) Y) →
    let X := oracleWith solve a b w A B hA hB
    A ⊆ X ∧ Disjoint X B ∧ ∀ Y : Finset (Fin n), A ⊆ Y → Disjoint Y B →
      ∑ e ∈ EndpointMapMultigraph.cut a b X, w e ≤ ∑ e ∈ EndpointMapMultigraph.cut a b Y, w e := by
  classical
  intro s t q c R hr least
  have hs : s ∈ A := A.min'_mem hA
  have ht : t ∈ B := B.min'_mem hB
  have pull (v : Fin n) : v ∈ oracleWith solve a b w A B hA hB ↔ q v ∈ R := by
    simp [oracleWith, q, s, t, R, c]
  refine ⟨fun v hv ↦ (pull v).2 (by simpa [q, collapse, hv] using hr.1), ?_, ?_⟩
  · apply Finset.disjoint_right.mpr
    intro v hv hx
    have h := (pull v).1 hx
    exact hr.2 (by simpa [q, collapse, hv, Finset.disjoint_right.mp hdis hv] using h)
  · intro Y hAY hYB
    have fixed (v : Fin n) : q v ∈ Y ↔ v ∈ Y := by
      by_cases ha : v ∈ A
      · simp [q, collapse, ha, hAY hs, hAY ha]
      · by_cases hb : v ∈ B <;> simp_all [q, collapse, Finset.disjoint_right.mp hYB]
    have cuts (Z X : Finset (Fin n)) (hz : ∀ v, q v ∈ Z ↔ v ∈ X) :
        EndpointMapMultigraph.cut (q ∘ a) (q ∘ b) Z = EndpointMapMultigraph.cut a b X := by
      ext e; simp only [EndpointMapMultigraph.mem_cut, Function.comp_apply, hz]
    have h := least Y ⟨hAY hs, Finset.disjoint_right.mp hYB ht⟩
    change MFC.cutCapacity (realCap c) R ≤ MFC.cutCapacity (realCap c) Y at h
    dsimp only [c] at h
    rw [capacity_cut, capacity_cut, cuts R _ (fun v ↦ (pull v).symm),
      cuts Y _ fixed] at h
    exact_mod_cast h

/-- **Edmonds–Karp minimizes the original terminal-separating boundary weight.**
For disjoint nonempty terminal sets the concrete oracle returns a separating side no heavier
than any competing separating side, counting all original labelled edges.

Source: [Li and Panigrahi, *Deterministic Minimum Cut in Poly-logarithmic Maximum Flows*
(proof of Theorem 2.2, pp. 7–9)][li2021deterministicmincutv2],
for minimum cuts between terminal groups; this implementation uses the Edmonds–Karp theorem. -/
theorem oracle_spec (a b : E → Fin n) (w : E → ℕ) (A B : Finset (Fin n))
    (hA : A.Nonempty) (hB : B.Nonempty) (hdis : Disjoint A B) :
    let X := oracle a b w A B hA hB
    A ⊆ X ∧ Disjoint X B ∧ ∀ Y : Finset (Fin n), A ⊆ Y → Disjoint Y B →
      ∑ e ∈ EndpointMapMultigraph.cut a b X, w e ≤ ∑ e ∈ EndpointMapMultigraph.cut a b Y, w e := by
  have ne : A.min' hA ≠ B.min' hB := fun eq ↦
    Finset.disjoint_left.mp hdis (A.min'_mem hA) (eq ▸ B.min'_mem hB)
  exact oracleWith_spec _ a b w A B hA hB hdis (isSTCut_residualCut _ ne)
    (fun _ hY ↦ cutCapacity_residualCut_le _ ne hY)

/-- **Cost model for batches of maximum-flow calls.**
The oracle time $F(n,m)$ dominates the number of edges, is superadditive jointly in vertices
and edges, and grows by a bounded factor under each fixed positive integral dilation. Thus
constant factors in the total size of a batch need not be one. These are cost hypotheses on
a chosen backend, not running-time claims for the reference Edmonds–Karp algorithm.

Source: [Li and Panigrahi, *Deterministic Minimum Cut in Poly-logarithmic Maximum Flows*
(Theorem 2.2 and proof, pp. 7–9)][li2021deterministicmincutv2],
for counting calls on graphs of bounded total size. The explicit cost axioms here model that
accounting; no particular algorithm is asserted to meet them. -/
structure CallCost where
  /-- Running-time bound on a query with the given vertex and edge counts. -/
  work : ℕ → ℕ → ℕ
  /-- Reading the edges is covered by the time bound. -/
  read_edges : ∀ n m, m ≤ work n m
  /-- The costs of two queries fit in the cost at their combined size. -/
  combine : ∀ n m v e, work n m + work v e ≤ work (n + v) (m + e)
  /-- A constant dilation of both size coordinates costs at most a constant factor. -/
  scale : ∀ c : ℕ, 1 ≤ c → ∃ K : ℕ, ∀ n m, work (c * n) (c * m) ≤ K * work n m

private theorem cost_mono (F : CallCost) {a b n m : ℕ} (ha : a ≤ n) (hb : b ≤ m) :
    F.work a b ≤ F.work n m := by
  have h := F.combine a b (n - a) (m - b)
  rw [Nat.add_sub_of_le ha, Nat.add_sub_of_le hb] at h
  omega

private theorem one_batch (F : CallCost) (calls : List (ℕ × ℕ)) :
    (calls.map (fun p ↦ F.work p.1 p.2)).sum ≤
      F.work (calls.map Prod.fst).sum (calls.map Prod.snd).sum := by
  induction calls with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Nat.add_le_add_left ih _).trans (F.combine ..)

/-- **Total oracle time for size-bounded batches of maximum-flow queries.**
Let the cost $F(n,m)$ of a query with $n$ vertices and $m$ edges satisfy $m \le F(n,m)$, be
jointly superadditive, $F(n,m) + F(v,e) \le F(n+v, m+e)$, and for each positive integer $c$
admit a constant $K_c$ with $F(cn, cm) \le K_c F(n,m)$ for all $n, m$. Then for each positive
integer $c$ there is a constant $K$, independent of the input and batch count, such that the
queries of $k$ batches cost at most $K k F(n,m)$ in total whenever each batch has at most $cn$
vertices and $cm$ edges in total, and this total is at least the total number of edges. The
bound is on the sum over all individual queries, not their maximum. Empty batches and an empty
schedule are allowed.

Source: [Li and Panigrahi, *Deterministic Minimum Cut in Poly-logarithmic Maximum Flows*
(proof of Theorem 2.2, pp. 8–9)][li2021deterministicmincutv2],
for batching disjoint isolating-cut instances. This inequality for arbitrary query sizes and
superadditive cost is derived here; it is independent of which flow algorithm is used. -/
theorem batched_oracle_time (F : CallCost) (c : ℕ) (hc : 1 ≤ c) :
    ∃ K : ℕ, ∀ {k n m : ℕ} (calls : Fin k → List (ℕ × ℕ)),
      (∀ i, ((calls i).map Prod.fst).sum ≤ c * n) →
      (∀ i, ((calls i).map Prod.snd).sum ≤ c * m) →
      let time := ∑ i, ((calls i).map (fun p ↦ F.work p.1 p.2)).sum
      (∑ i, ((calls i).map Prod.snd).sum) ≤ time ∧ time ≤ k * (K * F.work n m) := by
  obtain ⟨K, hK⟩ := F.scale c hc
  refine ⟨K, fun {k n m} calls hn hm ↦ ⟨Finset.sum_le_sum (fun i _ ↦ ?_), ?_⟩⟩
  · induction calls i with
    | nil => simp
    | cons p ps ih => exact Nat.add_le_add (F.read_edges ..) ih
  · calc
      _ ≤ ∑ _i : Fin k, K * F.work n m := Finset.sum_le_sum fun i _ ↦
        (one_batch F (calls i)).trans ((cost_mono F (hn i) (hm i)).trans (hK n m))
      _ = _ := by simp

/-- **An undirected maximum-flow oracle query with two terminal sets.**
The $m$ edge labels specify pairs of endpoints among $n$ vertices and natural weights. The
source and sink terminal groups are nonempty and disjoint. Zero weights are allowed; in
particular, positive polynomially bounded weights are a special case.

Source: [Li and Panigrahi, *Deterministic Minimum Cut in Poly-logarithmic Maximum Flows*
(proof of Theorem 2.2, pp. 7–9)][li2021deterministicmincutv2],
for undirected terminal-group queries. The labels and record layout are used here. -/
structure Query where
  /-- Number of vertices in this call. -/
  n : ℕ
  /-- Number of labelled edges in this call. -/
  m : ℕ
  /-- First endpoint of each undirected edge. -/
  left : Fin m → Fin n
  /-- Second endpoint of each undirected edge. -/
  right : Fin m → Fin n
  /-- Weight of each original labelled edge. -/
  weight : Fin m → ℕ
  /-- Vertices that must lie on the returned side. -/
  sources : Finset (Fin n)
  /-- Vertices that must lie outside the returned side. -/
  sinks : Finset (Fin n)
  sources_nonempty : sources.Nonempty
  sinks_nonempty : sinks.Nonempty
  disjoint : Disjoint sources sinks

/-- **Maximum-flow oracles and the max-flow call model for cut problems.**
Consider $k$ batches of weighted undirected graph queries with nonempty disjoint terminal
groups. Every returned source side separates the groups and minimizes original boundary
weight. If each batch totals at most $cn$ vertices and $cm$ edges, the sum of the individual
oracle charges is at most $KkF(n,m)$, with $K$ depending only on $c$ and the cost model.
Here $c$ is a fixed positive integer, $F$ dominates edge count, is jointly superadditive,
and has bounded cost at fixed
dilations. The bound counts oracle charges, not the elapsed time of the reference solver.

Source: [Li and Panigrahi, *Deterministic Minimum Cut in Poly-logarithmic Maximum Flows*
(Theorem 2.2 and its batching argument, pp. 7–9)][li2021deterministicmincutv2],
for the terminal queries and bounded aggregate sizes. The abstract cost inequality is proved
here; neither a near-linear execution time nor a probability of success is asserted. -/
theorem batched_terminal_cuts (F : CallCost) (c : ℕ) (hc : 1 ≤ c) :
    ∃ K : ℕ, ∀ {k n m : ℕ} (batch : Fin k → List Query),
      (∀ i, ((batch i).map Query.n).sum ≤ c * n) →
      (∀ i, ((batch i).map Query.m).sum ≤ c * m) →
      (∀ i, ∀ Q ∈ batch i,
        let X := oracle Q.left Q.right Q.weight Q.sources Q.sinks
          Q.sources_nonempty Q.sinks_nonempty
        Q.sources ⊆ X ∧ Disjoint X Q.sinks ∧ ∀ Y, Q.sources ⊆ Y → Disjoint Y Q.sinks →
          ∑ e ∈ EndpointMapMultigraph.cut Q.left Q.right X, Q.weight e ≤
            ∑ e ∈ EndpointMapMultigraph.cut Q.left Q.right Y, Q.weight e) ∧
      (∑ i, ((batch i).map (fun Q ↦ F.work Q.n Q.m)).sum) ≤ k * (K * F.work n m) := by
  obtain ⟨K, hK⟩ := batched_oracle_time F c hc
  refine ⟨K, fun {k n m} batch hn hm ↦ ⟨fun _ Q _ ↦ ?_, ?_⟩⟩
  · exact oracle_spec Q.left Q.right Q.weight Q.sources Q.sinks Q.sources_nonempty
      Q.sinks_nonempty Q.disjoint
  · let sizes i := (batch i).map (fun Q ↦ (Q.n, Q.m))
    have h := hK sizes (n := n) (m := m)
      (by simpa [sizes, List.map_map, Function.comp_def] using hn)
      (by simpa [sizes, List.map_map, Function.comp_def] using hm)
    simpa [sizes, List.map_map, Function.comp_def] using h.2

end TerminalCut

end Cslib.Algorithms.Lean.Graph.MaxFlowMinCut
