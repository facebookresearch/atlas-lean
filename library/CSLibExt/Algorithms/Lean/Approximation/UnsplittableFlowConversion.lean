/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Unsplittable flow conversion

A `Network` has vertices `Fin V` and directed edges `Fin E`: edge `e` runs from `src e` to
`tgt e`, with capacity `cap e` and cost `cost e` per unit of flow. Demand `i : Fin S`, of amount
`dem i`, is to be sent from the common `source` to `sink i`. A splittable flow (`IsFlow`) is a
nonnegative function on the edges whose net outflow at each vertex is its `supply`; an
unsplittable flow (`IsUnsplittable`) sends each demand along one simple path (`IsPath`) from the
source to its sink. `conjecture` asks that, in every valid network (`IsValid`) in which no demand
exceeds any capacity (the no-bottleneck condition), every splittable flow `x` within the
capacities have an unsplittable counterpart `y` with `y e ≤ x e + dmax` on every edge and
`totalCost y ≤ totalCost x`.

`conjecture_refuted` shows that `conjecture` is false: some valid network without bottlenecks has
a splittable flow `x` within its capacities such that every unsplittable flow `y` with
`y e ≤ x e + dmax` on every edge costs more than `x`.

`conjecture` is a form of Goemans' conjecture on single-source unsplittable flows with costs.
Skutella reports the conjecture (§7, p. 21, of the manuscript in the references): Dinitz, Garg and
Goemans turn a splittable flow into an unsplittable one while increasing the flow on any edge by
less than `dmax`, and Goemans conjectured that this result generalizes to the problem with costs.
Skutella's Theorem 2 (p. 6) proves it when the demands divide one another, with the cost bounded by
that of the initial flow. In 2022, Morell and Skutella (§5, p. 491), whose digraphs are acyclic
(§1.1, p. 478), gave it as their Conjecture 2 without its lower bounds: given costs on the arcs and
a flow `x`, there is an unsplittable flow `y` with `c(y) ≤ c(x)` and `y_a ≤ x_a + d_max` on every
arc `a`. Their Conjecture 2 also asked for `x_a − d_max ≤ y_a`, and was, in their words, "a
strengthening of a famous, yet still unresolved conjecture of Goemans", which "does not take the
lower bounds on y into account". Neither statement has capacities or the no-bottleneck condition.
The network below is acyclic, its costs are nonnegative, and it meets the hypotheses that
`conjecture` adds.

## The counterexample

The network is the seven-vertex instance of the Archive of Formal Proofs entry
`Dinitz_Garg_Goemans_Counterexample` (see the references), with larger capacities. It has vertices
`s`, `u`, `v`, `w`, `t₁`, `t₂` and `t₃`, and edges `s → t₁` and `u → t₃` of cost `2`, `s → t₂` of
cost `3`, and `s → u`, `u → v`, `v → t₁`, `v → w`, `w → t₂` and `w → t₃` of cost `0`. Demands of
`15`, `10` and `15` go from `s` to `t₁`, `t₂` and `t₃`, so that `dmax = 15`. The flow `x` carries
`10`, `6`, `24`, `14`, `10`, `5`, `9`, `4` and `5` on the edges `s → t₁`, `s → t₂`, `s → u`,
`u → v`, `u → t₃`, `v → t₁`, `v → w`, `w → t₂` and `w → t₃`, and costs `58`. Each demand has
exactly two paths: a direct one (`s → t₁`, `s → t₂` or `s → u → t₃`) that costs `30` for the whole
demand, and one through `u → v` that costs `0`. If at most one demand takes its direct path, then
`s → u`, `u → v` or `v → w` carries `40`, `30` or `25`, more than `x + 15` allows there (`39`, `29`
or `24`). So every such `y` sends at least two demands along their direct paths, and costs at
least `60`.

The entry states the instance with capacities equal to `x`, so that `x` saturates every edge, and
with the flow given on the two paths of each demand (`10` and `5`, `6` and `4`, `10` and `5`).
Eight of those capacities are below the largest demand, `15`, so that instance does not meet the
no-bottleneck condition of `conjecture`. Here each edge has capacity `max (x e) 15`: `24` on
`s → u` and `15` on every other edge. Capacities enter `conjecture` only through its hypotheses,
so the entry's bound applies unchanged. The entry's abstract attributes the counterexample to Dmitry
Rybin, whose announcement on X (on 22 July 2026, by the entry's bibliography) is unrefereed; the
entry verifies it in Isabelle.

## Main declarations

* `Network`, `supply`, `outflow`, `IsFlow`, `IsPath`, `IsUnsplittable`, `dmax`, `totalCost`,
  `IsValid` and `IsCapacityFeasible`: single-source networks and their splittable and
  unsplittable flows.
* `conjecture`: the statement that every capacity-feasible splittable flow of a valid network
  without bottlenecks converts to an unsplittable flow of no greater cost that exceeds it by at
  most `dmax` on each edge.
* `conjecture_refuted`: `conjecture` is false.

## Implementation notes

The network is acyclic, so the walks from each vertex are finitely many; they are listed
explicitly. An induction along the chain condition of `IsPath` shows that every path from the
source to a sink is one of the listed walks, and hence one of the two routes of its demand. The
kernel then checks the eight choices of routes, with exact rational arithmetic.

## References

* M. Skutella, Approximating the single source unsplittable min-cost flow problem, Math. Program.
  91 (2002) 493–514; read in the author's manuscript, Preprint 685 (2000) of the Institut für
  Mathematik, Technische Universität Berlin, as revised on 25 April 2001,
  https://depositonce.tu-berlin.de/handle/11303/15957: §7 (p. 21) and Theorem 2 (p. 6).
* S. Morell and M. Skutella, Single source unsplittable flows with arc-wise lower and upper bounds,
  Math. Program. 192 (2022) 477–496, read in the open-access published version: §1.1 (p. 478) and
  §5, Conjecture 2 and the sentences after it (p. 491).
* Y. Dinitz, N. Garg and M. X. Goemans, On the single-source unsplittable flow problem,
  Combinatorica 19 (1999) 17–41.
* D. Rybin, Counterexample to the Dinitz-Garg-Goemans Cost Conjecture, post on X, 22 July 2026, as
  the bibliography of the entry below gives it; an unrefereed announcement.
* Arthur Freitas Ramos, David Barros Hulak and Ruy Jose Guerra Barretto de Queiroz, A Formal
  Counterexample to the Cost-Preserving Single-Source Unsplittable Flow Conjecture, Archive of
  Formal Proofs, 22 July 2026, https://isa-afp.org/entries/Dinitz_Garg_Goemans_Counterexample.html;
  release of 26 October 2026, theory `Dinitz_Garg_Goemans_Counterexample`: `demand_amount`,
  `arc_capacity`, `arc_cost`, `split_flow`, `all_source_terminal_paths`, `split_flow_cost`,
  `bounded_unsplittable_cost` and `no_weak_dgg_rounding`. It is the formal proof of the
  counterexample.
* J. Ge, N. Xie, L. Li and J. Li, Goemans's Unsplittable-Flow Conjecture: The Anatomy of
  AI-Assisted Counterexample Discovery, arXiv:2611.23244v1, unrefereed: an analysis of the example,
  whose abstract describes a construction that selects its topology and characterizes all
  counterexamples on it.
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.ComputerScience.UnsplittableFlowConversionWanted

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OWR-2489-003`), CC BY 4.0. -/

/-- A single-source multi-sink network with rational data. -/
structure Network where
  /-- The number of vertices; the vertices are `Fin V`. -/
  V : ℕ
  /-- The number of directed edges; the edges are `Fin E`. -/
  E : ℕ
  /-- The number of demands; demand `i : Fin S` is delivered to `sink i`. -/
  S : ℕ
  /-- The tail vertex of each edge. -/
  src : Fin E → Fin V
  /-- The head vertex of each edge. -/
  tgt : Fin E → Fin V
  /-- The capacity of each edge. -/
  cap : Fin E → ℚ
  /-- The cost per unit of flow on each edge. -/
  cost : Fin E → ℚ
  /-- The common source vertex of all demands. -/
  source : Fin V
  /-- The vertex to which each demand is delivered; distinct demands may share a vertex. -/
  sink : Fin S → Fin V
  /-- The amount of each demand. -/
  dem : Fin S → ℚ

/-- Net supply required at a vertex: total demand at the source, minus the
demands sunk at each sink, zero elsewhere. -/
def supply (N : Network) (v : Fin N.V) : ℚ :=
  (if v = N.source then ∑ i : Fin N.S, N.dem i else 0) -
    ∑ i ∈ Finset.univ.filter (fun i => N.sink i = v), N.dem i

/-- Net outflow of `x` at `v`. -/
def outflow (N : Network) (x : Fin N.E → ℚ) (v : Fin N.V) : ℚ :=
  (∑ e ∈ Finset.univ.filter (fun e => N.src e = v), x e) -
    (∑ e ∈ Finset.univ.filter (fun e => N.tgt e = v), x e)

/-- A splittable flow: nonnegative edge values meeting every vertex supply. -/
def IsFlow (N : Network) (x : Fin N.E → ℚ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ v, outflow N x v = supply N v

/-- A simple directed path from `s` to `t`: consecutive edges link, the
first starts at `s`, the last ends at `t`, and no vertex repeats (empty
paths only join a vertex to itself). -/
def IsPath (N : Network) (s t : Fin N.V) (p : List (Fin N.E)) : Prop :=
  List.IsChain (fun e₁ e₂ => N.tgt e₁ = N.src e₂) p ∧
  List.Nodup (s :: p.map N.tgt) ∧
  (∀ e, p.head? = some e → N.src e = s) ∧
  (∀ e, p.getLast? = some e → N.tgt e = t) ∧
  (p = [] → s = t)

/-- An unsplittable flow: each demand rides a single source-sink path. -/
def IsUnsplittable (N : Network) (y : Fin N.E → ℚ) : Prop :=
  ∃ paths : Fin N.S → List (Fin N.E),
    (∀ i, IsPath N N.source (N.sink i) (paths i)) ∧
    ∀ e, y e = ∑ i ∈ Finset.univ.filter (fun i => e ∈ paths i), N.dem i

/-- Maximum demand (`0` when there are no sinks). -/
def dmax (N : Network) : ℚ :=
  (List.finRange N.S).foldl (fun m i => max m (N.dem i)) 0

/-- Total cost of a flow. -/
def totalCost (N : Network) (x : Fin N.E → ℚ) : ℚ :=
  ∑ e : Fin N.E, N.cost e * x e

/-- Valid networks: strictly positive demands, nonnegative costs, and
sinks away from the source (standard flow conventions; the source record
is silent on signs). -/
def IsValid (N : Network) : Prop :=
  (∀ i, 0 < N.dem i) ∧ (∀ e, 0 ≤ N.cost e) ∧
    ∀ i, N.sink i ≠ N.source

/-- A flow respects edge capacities. -/
def IsCapacityFeasible (N : Network) (x : Fin N.E → ℚ) : Prop :=
  ∀ e, x e ≤ N.cap e

/-- **Conjecture.** Goemans' *cost-preserving single-source unsplittable-flow conjecture*, in this
folder's form, asserts that for every network with one source, finitely many vertices and arcs, and
rational data, namely a capacity and a nonnegative cost on each arc and positive demands, each at a
sink other than the source and none larger than any capacity, every splittable flow $x$ that meets
the demands within the capacities has an unsplittable flow $y$ with $y_e \le x_e + d_{\max}$ on
every arc $e$ and $\sum_e c_e y_e \le \sum_e c_e x_e$. Here a splittable flow is nonnegative on
every arc and conserves flow, the source sending out the total demand and each sink taking in the
demands at it; an unsplittable flow routes each demand along a single simple path from the source to
its sink, its value on an arc being the sum of the demands routed through that arc; $c_e$ is the
cost of the arc $e$; and $d_{\max}$ is the largest demand. -/
def conjecture : Prop :=
  ∀ N : Network, IsValid N →
    ∀ x : Fin N.E → ℚ, IsFlow N x → IsCapacityFeasible N x →
      (∀ i e, N.dem i ≤ N.cap e) →
      ∃ y : Fin N.E → ℚ, IsFlow N y ∧ IsUnsplittable N y ∧
        (∀ e, y e ≤ x e + dmax N) ∧ totalCost N y ≤ totalCost N x

/-! ### Numbering of the counterexample

The vertices are `0 = s`, `1 = u`, `2 = v`, `3 = w`, `4 = t₁`, `5 = t₂` and `6 = t₃`. The edges are
`0 = s → t₁`, `1 = s → t₂`, `2 = s → u`, `3 = u → v`, `4 = u → t₃`, `5 = v → t₁`, `6 = v → w`,
`7 = w → t₂` and `8 = w → t₃`. Demand `i` goes to `t₁`, `t₂` or `t₃` for `i = 0, 1, 2`. -/

/-- The seven-vertex network, with capacity `max (x e) 15` on each edge `e`, where `x` is
`fractionalFlow`. It is reducible, so that instance search sees `Fin counterexample.E` as
`Fin 9`. -/
private abbrev counterexample : Network where
  V := 7
  E := 9
  S := 3
  src := ![0, 0, 0, 1, 1, 2, 2, 3, 3]
  tgt := ![4, 5, 1, 2, 6, 4, 3, 5, 6]
  cap := ![15, 15, 24, 15, 15, 15, 15, 15, 15]
  cost := ![2, 3, 0, 0, 2, 0, 0, 0, 0]
  source := 0
  sink := ![4, 5, 6]
  dem := ![15, 10, 15]

/-- The splittable flow: the edge loads of sending `10` and `5` units of demand `0`, `6` and `4` of
demand `1`, and `10` and `5` of demand `2` along their routes `paidRoute` and `freeRoute`. -/
private def fractionalFlow : Fin counterexample.E → ℚ := ![10, 6, 24, 14, 10, 5, 9, 4, 5]

private theorem counterexample_isValid : IsValid counterexample := by
  unfold IsValid
  decide

private theorem isFlow_fractionalFlow : IsFlow counterexample fractionalFlow := by
  unfold IsFlow outflow supply
  decide +kernel

private theorem isCapacityFeasible_fractionalFlow :
    IsCapacityFeasible counterexample fractionalFlow := by
  unfold IsCapacityFeasible
  decide

private theorem dem_le_cap : ∀ i e, counterexample.dem i ≤ counterexample.cap e := by
  decide

private theorem dmax_counterexample : dmax counterexample = 15 := by
  decide

private theorem totalCost_fractionalFlow : totalCost counterexample fractionalFlow = 58 := by
  decide +kernel

/-- The walks from each vertex: the lists of edges, each leaving the head of the one before, whose
first edge leaves that vertex. -/
private def walksFrom : Fin 7 → List (List (Fin 9)) :=
  ![[[], [0], [1], [2], [2, 3], [2, 4], [2, 3, 5], [2, 3, 6], [2, 3, 6, 7], [2, 3, 6, 8]],
    [[], [3], [4], [3, 5], [3, 6], [3, 6, 7], [3, 6, 8]],
    [[], [5], [6], [6, 7], [6, 8]],
    [[], [7], [8]],
    [[]], [[]], [[]]]

private theorem cons_mem_walksFrom : ∀ e : Fin 9, ∀ p ∈ walksFrom (counterexample.tgt e),
    e :: p ∈ walksFrom (counterexample.src e) := by
  decide

/-- Every list of edges with the chain condition of `IsPath` whose first edge leaves `v` is one of
the walks from `v`. -/
private theorem mem_walksFrom {p : List (Fin 9)} {v : Fin 7}
    (hchain : p.IsChain fun e₁ e₂ => counterexample.tgt e₁ = counterexample.src e₂)
    (hhead : ∀ e, p.head? = some e → counterexample.src e = v) : p ∈ walksFrom v := by
  induction p generalizing v with
  | nil =>
    revert v
    decide
  | cons e p ih =>
    obtain ⟨hrel, hp⟩ := List.isChain_cons.mp hchain
    obtain rfl := hhead e rfl
    exact cons_mem_walksFrom e p (ih hp fun e' he' => (hrel e' he').symm)

/-- The direct route of each demand, `s → t₁`, `s → t₂` or `s → u → t₃`, which costs `30` for the
whole demand. -/
private def paidRoute : Fin 3 → List (Fin 9) :=
  ![[0], [1], [2, 4]]

/-- The route of each demand through `u → v`, which costs `0`. -/
private def freeRoute : Fin 3 → List (Fin 9) :=
  ![[2, 3, 5], [2, 3, 6, 7], [2, 3, 6, 8]]

private theorem walksFrom_source : ∀ i : Fin 3, ∀ p ∈ walksFrom 0,
    (∀ e, p.getLast? = some e → counterexample.tgt e = counterexample.sink i) →
      (p = [] → counterexample.source = counterexample.sink i) →
        p = paidRoute i ∨ p = freeRoute i := by
  decide

/-- The paths from the source to the sink of demand `i` are its two routes. -/
private theorem isPath_iff (i : Fin 3) (p : List (Fin 9)) :
    IsPath counterexample counterexample.source (counterexample.sink i) p ↔
      p = paidRoute i ∨ p = freeRoute i := by
  refine ⟨fun ⟨hchain, _, hhead, hlast, hnil⟩ =>
    walksFrom_source i p (mem_walksFrom hchain hhead) hlast hnil, ?_⟩
  rintro (rfl | rfl) <;> revert i <;> unfold IsPath <;> decide

private theorem freeRoute_ne_paidRoute : ∀ i, freeRoute i ≠ paidRoute i := by
  decide

/-- The routing that sends demand `i` along `paidRoute i` when `c i` holds, and along
`freeRoute i` otherwise. -/
private def route (c : Fin 3 → Bool) (i : Fin 3) : List (Fin 9) :=
  if c i then paidRoute i else freeRoute i

/-- The edge loads of the routing `route c`. -/
private def routeLoad (c : Fin 3 → Bool) (e : Fin 9) : ℚ :=
  ∑ i ∈ Finset.univ.filter (fun i => e ∈ route c i), counterexample.dem i

/-- A routing whose loads stay within `fractionalFlow + 15` sends at least two demands along their
direct routes, so that it costs at least `60`: otherwise the edge `s → u`, `u → v` or `v → w`
carries `40`, `30` or `25`, above `39`, `29` or `24`. -/
private theorem sixty_le_totalCost_routeLoad (c : Fin 3 → Bool)
    (h : ∀ e, routeLoad c e ≤ fractionalFlow e + 15) :
    60 ≤ totalCost counterexample (routeLoad c) := by
  revert c
  decide +kernel

/--
**Negation of Goemans' cost-preserving no-bottleneck unsplittable-flow conjecture, as a statement.**
There are a network with one source, finitely many vertices and arcs, and rational data, namely a
capacity and a nonnegative cost on each arc and positive demands, each at a sink other than the
source and none larger than any capacity, and a splittable flow $x$ that meets the demands within
the capacities, such that no unsplittable flow $y$ has both $y_e \le x_e + d_{\max}$ on every arc
$e$ and $\sum_e c_e y_e \le \sum_e c_e x_e$. Here a splittable flow is nonnegative on every arc and
conserves flow, the source sending out the total demand and each sink taking in the demands at it;
an unsplittable flow routes each demand along a single simple path from the source to its sink, its
value on an arc being the sum of the demands routed through that arc; $c_e$ is the cost of the arc
$e$; and $d_{\max}$ is the largest demand.

Skutella writes (§7): "Goemans (personal communication, January 2000) conjectures that the basic
result of Dinitz, Garg, and Goemans [4] discussed above can be generalized to the problem with
costs." In 2022, Morell and Skutella (§5) called it "a famous, yet still unresolved conjecture of
Goemans (see [16])", their reference [16] being Skutella's paper. The Archive of Formal Proofs entry
states: "This entry verifies the finite counterexample announced by Dmitry Rybin in July 2026."

As of 7 December 2026, the Lean statement `conjecture_refuted` is proved in this library (Lean 4,
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

Source: M. Skutella, Approximating the single source unsplittable min-cost flow problem, Math.
Program. 91 (2002) 493–514, §7, read in the author's manuscript, Preprint 685 (2000) of the Institut
für Mathematik, Technische Universität Berlin, as revised on 25 April 2001,
https://depositonce.tu-berlin.de/handle/11303/15957, p. 21; S. Morell and M. Skutella, Single source
unsplittable flows with arc-wise lower and upper bounds, Math. Program. 192 (2022) 477–496, §5, p.
491; A. Freitas Ramos, D. Barros Hulak, R. J. G. B. de Queiroz, A Formal Counterexample to the
Cost-Preserving Single-Source Unsplittable Flow Conjecture, Archive of Formal Proofs, release of 26
October 2026, https://isa-afp.org/entries/Dinitz_Garg_Goemans_Counterexample.html; D. Rybin,
Counterexample to the Dinitz-Garg-Goemans Cost Conjecture, post on X, 22 July 2026, as the entry's
bibliography gives it (unrefereed). -/
public theorem conjecture_refuted : ¬ conjecture := by
  intro h
  obtain ⟨y, -, ⟨paths, hpaths, hy⟩, hbound, hcost⟩ :=
    h counterexample counterexample_isValid fractionalFlow isFlow_fractionalFlow
      isCapacityFeasible_fractionalFlow dem_le_cap
  obtain ⟨c, hc⟩ : ∃ c, ∀ i, paths i = route c i := by
    refine ⟨fun i => decide (paths i = paidRoute i), fun i => ?_⟩
    rcases (isPath_iff i (paths i)).mp (hpaths i) with h | h <;>
      simp [route, h, freeRoute_ne_paidRoute]
  have hy' : y = routeLoad c := funext fun e => by simp only [hy e, routeLoad, hc]
  subst hy'
  have h60 := sixty_le_totalCost_routeLoad c fun e => dmax_counterexample ▸ hbound e
  linarith [totalCost_fractionalFlow]

end MathlibExt.ComputerScience.UnsplittableFlowConversionWanted
