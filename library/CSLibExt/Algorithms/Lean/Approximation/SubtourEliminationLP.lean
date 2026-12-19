/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TspDefs
public import MathlibExt.Combinatorics.Graph.MaxFlowMinCut
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Sym
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Sym2
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The subtour elimination LP of a metric TSP instance

The cities of a symmetric TSP instance $(n, w, B)$ (`TspInstance`) are
$V = \{0, \dots, n - 1\}$, here `Fin n`, and an entry of the weight matrix $w$ outside the list
is read as $0$, as in `TourLength`. The variables of the LP are indexed by the edge set $E$ of
the complete graph on $V$ (`Edge n`), and the cost of an edge $e = uv$ with $u < v$ is
$c_e = w_{u,v}$ (`edgeCost`). For $S \subseteq V$, $x(\delta(S))$ is the cut capacity of $S$ for
the capacities $x$ (`cutValue`). The subtour elimination LP (Held–Karp relaxation) minimizes
$\sum_{e \in E} c_e x_e$ (`objective`) over the points $x \in \mathbb{R}^E$ that satisfy the
degree constraints, the cut constraints and $x \ge 0$ (`IsFeasible`); `lpValue` is its optimal
value $\mathrm{OPT}_{\mathrm{LP}}$, the real infimum of the objective over the feasible points,
and `minTourLength` is the minimum tour length $\mathrm{OPT}$.

## Main results

* `cutValue_eq_sum`: $x(\delta(S))$ is the sum of $x_e$ over the edges $e$ with exactly one
  endpoint in $S$;
* `le_one_of_two_le_cutValue_pair`: with the degree constraints at $u$ and $v$, the cut
  constraint of $\{u, v\}$ implies $x_{uv} \le 1$;
* `isFeasible_cycleIndicator`: for $n \ge 3$, the indicator vector of the edges of every closed
  tour $\sigma(0), \dots, \sigma(n - 1), \sigma(0)$ through all the cities is feasible;
* `lpValue_le_minTourLength`: for $n \ge 3$ and a symmetric weight matrix,
  $\mathrm{OPT}_{\mathrm{LP}} \le \mathrm{OPT}$;
* `isLeast_lpValue` and `exists_isOptimal`: for $n \ge 3$, the infimum
  $\mathrm{OPT}_{\mathrm{LP}}$ is attained, by an optimal solution;
* `isFeasible_iff_of_isMinOn`: a point is feasible exactly when it satisfies the degree and
  nonnegativity constraints and the cut constraint of a global minimum cut.

`IsFeasible` leaves out the bounds $x_e \le 1$ of the LP in the thesis: for $n \ge 3$ the other
constraints imply them (`IsFeasible.le_one`). The costs are natural numbers, hence nonnegative.

## References

* [David P. Williamson, *Analysis of the Held-Karp Heuristic for the Traveling Salesman
  Problem*][williamson1990heldkarp]
* [Martin Grötschel, László Lovász and Alexander Schrijver, *Geometric Algorithms and
  Combinatorial Optimization*][grotschel1988geometric]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Approximation.SubtourEliminationLP

open MetaMathlibExt.Complexity.NPComplete.Tsp (TspInstance TourLength)
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted
  (cutCapacity cutCapacity_insert_sub_singleton cutCapacity_singleton)
open SimpleGraph (completeGraph)

/-- **Edges of the complete graph.** For $n \in \mathbb{N}$, the edge set $E$ of the complete
graph on $V = \{0, \dots, n - 1\}$: the unordered pairs $uv = \{u, v\}$ of distinct
$u, v \in V$.

Source: [David P. Williamson, *Analysis of the Held-Karp Heuristic for the Traveling Salesman
Problem* (§1.2, the variables $x_{ij}$, $1 \le i < j \le n$, of LP (1.1), p. 17, in the scan the
author posts)][williamson1990heldkarp]. -/
abbrev Edge (n : ℕ) : Type := (completeGraph (Fin n)).edgeSet

/-- **Entries of the weight matrix.** For a symmetric TSP instance $(n, w, B)$ and
$u, v \in V = \{0, \dots, n - 1\}$, the entry $w_{u,v}$ of $w$ in row $u$ and column $v$, rows
and columns numbered from $0$, read as $0$ when it lies outside the list (no row $u$, or row $u$
too short).

Source: derived here. -/
def weight (i : TspInstance) (u v : Fin i.1) : ℕ := (i.2.1.getD u []).getD v 0

/-- **Metric TSP instances.** A symmetric TSP instance $(n, w, B)$ is metric when its costs
$c(uv) = w_{u,v}$, natural numbers, are symmetric,
$w_{u,v} = w_{v,u}$ for all $u, v \in V = \{0, \dots, n - 1\}$, and satisfy the triangle
inequality $w_{u,z} \le w_{u,v} + w_{v,z}$ for all pairwise distinct $u, v, z \in V$. An entry of
$w$ outside the list is read as $0$.

Source: [David P. Williamson, *Analysis of the Held-Karp Heuristic for the Traveling
Salesman Problem* (§1.1, symmetric instances and the triangle inequality for distinct
$i, j, k$, p. 15, in the scan the author posts)][williamson1990heldkarp]. -/
structure IsMetric (i : TspInstance) : Prop where
  symm : ∀ u v : Fin i.1, weight i u v = weight i v u
  triangle : ∀ u v z : Fin i.1, u ≠ v → v ≠ z → u ≠ z →
    weight i u z ≤ weight i u v + weight i v z

/-- **Costs of the edges.** For a symmetric TSP instance $(n, w, B)$, the cost of an edge
$e = uv$ with $u < v$ is $c_e = w_{u,v}$, the entry of $w$ in the row of the smaller endpoint and
the column of the larger one.

Source: derived here. -/
def edgeCost (i : TspInstance) (e : Edge i.1) : ℕ := weight i e.1.inf e.1.sup

/-- **Value of a vector on a cut.** For $x \in \mathbb{R}^E$ and $S \subseteq V$, the value
$x(\delta(S))$ is the cut capacity $\sum_{u \in S} \sum_{v \in V \setminus S} \kappa(u, v)$ of
$S$ for the capacities $\kappa(u, v) = x_{uv}$ if $u \ne v$ and
$\kappa(v, v) = 0$.

Sources:
- [David P. Williamson, *Analysis of the Held-Karp Heuristic for the Traveling
  Salesman Problem* (§1.2, the cut form of the subtour constraints, p. 18, in the scan the
  author posts)][williamson1990heldkarp]
- [Martin Grötschel, László Lovász and Alexander Schrijver, *Geometric Algorithms and
  Combinatorial Optimization* (§8.5, the notation $x(\delta(W))$ of (8.5.28), p. 263, first
  edition)][grotschel1988geometric] -/
noncomputable def cutValue {n : ℕ} (x : Edge n → ℝ) (S : Finset (Fin n)) : ℝ :=
  cutCapacity (fun u v => if h : u ≠ v then x ⟨s(u, v), h⟩ else 0) S

/-- **Feasible points of the subtour elimination LP.** A vector $x \in \mathbb{R}^E$ is feasible
when it satisfies the degree constraints $x(\delta(v)) = 2$ for every $v \in V$, where
$\delta(v) = \delta(\{v\})$; the cut constraints $x(\delta(S)) \ge 2$ for every $S$ with
$\emptyset \ne S \subsetneq V$; and $x \ge 0$, that is, $x_e \ge 0$ for every $e \in E$.

Sources:
- [David P. Williamson, *Analysis of the Held-Karp Heuristic for the Traveling
  Salesman Problem* (§1.2, LP (1.1), p. 17, which the thesis credits to Held and Karp, with
  its subtour constraints in the cut form of p. 18, in the scan the author
  posts)][williamson1990heldkarp]; that LP also has the bounds $x_e \le 1$, which this
  definition leaves out
- [Martin Grötschel, László Lovász and Alexander Schrijver, *Geometric Algorithms and
  Combinatorial Optimization* (§8.5, constraints (8.5.26) and (8.5.28), p. 263, first
  edition)][grotschel1988geometric] -/
structure IsFeasible {n : ℕ} (x : Edge n → ℝ) : Prop where
  degree : ∀ v : Fin n, cutValue x {v} = 2
  cut : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 2 ≤ cutValue x S
  nonneg : ∀ e, 0 ≤ x e

/-- **Objective of the subtour elimination LP.** For a symmetric TSP instance $(n, w, B)$ and
$x \in \mathbb{R}^E$, the objective value $\sum_{e \in E} c_e x_e$, where $c_e$ is the cost of
the edge $e$.

Source: [David P. Williamson, *Analysis of the Held-Karp Heuristic for the Traveling
Salesman Problem* (§1.2, LP (1.1), p. 17, in the scan the author posts)][williamson1990heldkarp]. -/
noncomputable def objective (i : TspInstance) (x : Edge i.1 → ℝ) : ℝ :=
  ∑ e, (edgeCost i e : ℝ) * x e

/-- **Optimal value of the subtour elimination LP.** For a symmetric TSP instance $(n, w, B)$,
the optimal value of the subtour elimination LP (Held–Karp relaxation) is
$\mathrm{OPT}_{\mathrm{LP}} = \inf\{\sum_{e \in E} c_e x_e : x \in \mathbb{R}^E \text{ feasible}\}$,
the real infimum of the objective values of the feasible points; by the convention
$\inf \emptyset = 0$ for the real infimum, it is $0$ when no point is feasible.

Source: [David P. Williamson, *Analysis of the Held-Karp Heuristic for the Traveling
Salesman Problem* (§1.2, LP (1.1) and its name, the Subtour LP, p. 17, with the cut form of
p. 18, in the scan the author posts)][williamson1990heldkarp]. -/
noncomputable def lpValue (i : TspInstance) : ℝ :=
  sInf (objective i '' {x | IsFeasible x})

/-- **Optimal solutions of the subtour elimination LP.** For a symmetric TSP instance
$(n, w, B)$, a vector $x \in \mathbb{R}^E$ is an optimal solution when it is feasible and
minimizes the objective over the feasible points:
$\sum_{e \in E} c_e x_e \le \sum_{e \in E} c_e y_e$ for every feasible $y \in \mathbb{R}^E$.

Source: [David P. Williamson, *Analysis of the Held-Karp Heuristic for the Traveling
Salesman Problem* (§1.2, LP (1.1), p. 17, in the scan the author posts)][williamson1990heldkarp]. -/
def IsOptimal (i : TspInstance) (x : Edge i.1 → ℝ) : Prop :=
  IsFeasible x ∧ IsMinOn (objective i) {y | IsFeasible y} x

/-- **Minimum tour length.** For a symmetric TSP instance $(n, w, B)$, $\mathrm{OPT}$ is the
least length $\sum_{j < n} w_{\sigma(j), \sigma((j + 1) \bmod n)}$ of the tour
$(\sigma(0), \dots, \sigma(n - 1))$ over the permutations $\sigma$ of
$V = \{0, \dots, n - 1\}$, that is, over the orders in which a tour visits each city exactly
once.

Source: [David P. Williamson, *Analysis of the Held-Karp Heuristic for the Traveling Salesman
Problem* (§1.2, the cost of the optimal tour, p. 16, in the scan the author
posts)][williamson1990heldkarp]. -/
noncomputable def minTourLength (i : TspInstance) : ℕ :=
  ⨅ σ : Equiv.Perm (Fin i.1), TourLength i.2.1 (List.ofFn fun j => (σ j : ℕ))

/-- **Indicator vector of a tour.** For a permutation $\sigma$ of $V = \{0, \dots, n - 1\}$, the
vector $\chi \in \mathbb{R}^E$ with $\chi_e = 1$ if $e = \sigma(j)\sigma((j + 1) \bmod n)$ for
some $j < n$ and $\chi_e = 0$ otherwise: the indicator vector of the edges of the closed tour
$\sigma(0), \sigma(1), \dots, \sigma(n - 1), \sigma(0)$.

Source: [Martin Grötschel, László Lovász and Alexander Schrijver, *Geometric Algorithms and
Combinatorial Optimization* (§8.5, the incidence vectors of tours, p. 263, first
edition)][grotschel1988geometric]. -/
noncomputable def cycleIndicator {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) : ℝ :=
  if ∃ j, e.1 = s(σ j, σ (finRotate n j)) then 1 else 0

/-! ### Cut values -/

-- The capacities whose cut capacity is `cutValue`.
private noncomputable def cap {n : ℕ} (x : Edge n → ℝ) (u v : Fin n) : ℝ :=
  if h : u ≠ v then x ⟨s(u, v), h⟩ else 0

private lemma cutValue_eq_cutCapacity {n : ℕ} (x : Edge n → ℝ) (S : Finset (Fin n)) :
    cutValue x S = cutCapacity (cap x) S :=
  rfl

private lemma cap_symm {n : ℕ} (x : Edge n → ℝ) (u v : Fin n) : cap x u v = cap x v u := by
  unfold cap
  by_cases h : u = v
  · subst h
    rfl
  · rw [dite_eq_left h, dite_eq_left (Ne.symm h)]
    exact congrArg x (Subtype.ext Sym2.eq_swap)

private lemma cap_nonneg {n : ℕ} {x : Edge n → ℝ} (hx : ∀ e, 0 ≤ x e) (u v : Fin n) :
    0 ≤ cap x u v := by
  unfold cap
  split_ifs
  · exact hx _
  · exact le_rfl

private lemma continuous_cutValue {n : ℕ} (S : Finset (Fin n)) :
    Continuous fun x : Edge n → ℝ => cutValue x S := by
  simp only [cutValue_eq_cutCapacity, cutCapacity]
  refine continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => ?_
  by_cases h : u ≠ v
  · simp only [cap, dite_eq_left h]
    exact continuous_apply _
  · simp only [cap, dite_eq_right h]
    exact continuous_const

/-- **Cut values are sums over cuts.** For $x \in \mathbb{R}^E$ and $S \subseteq V$, let
$\delta(S)$ be the set of edges with exactly one endpoint in $S$, that is, with an endpoint in
$S$ and an endpoint outside $S$. Then $x(\delta(S)) = \sum_{e \in \delta(S)} x_e$.

Source: derived here. -/
theorem cutValue_eq_sum {n : ℕ} (x : Edge n → ℝ) (S : Finset (Fin n)) :
    cutValue x S = ∑ e ∈ Finset.univ.filter
      (fun e : Edge n => (∃ u ∈ e.1, u ∈ S) ∧ ∃ v ∈ e.1, v ∉ S), x e := by
  rw [cutValue_eq_cutCapacity, cutCapacity, ← Finset.sum_product']
  have hne : ∀ p ∈ S ×ˢ (Finset.univ \ S), p.1 ≠ p.2 := by
    intro p hp h
    simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
    exact hp.2 (h ▸ hp.1)
  refine Finset.sum_bij (fun p hp => ⟨s(p.1, p.2), hne p hp⟩) (fun p hp => ?_)
    (fun p hp q hq h => ?_) (fun e he => ?_) (fun p hp => ?_)
  · simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨p.1, Sym2.mem_mk_left _ _, hp.1⟩, ⟨p.2, Sym2.mem_mk_right _ _, hp.2⟩⟩
  · simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp hq
    have h' : s(p.1, p.2) = s(q.1, q.2) := congrArg Subtype.val h
    rcases Sym2.eq_iff.1 h' with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
    · exact Prod.ext h₁ h₂
    · exact absurd (h₁ ▸ hp.1) hq.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨⟨a, ha, haS⟩, ⟨b, hb, hbS⟩⟩ := he
    have hab : a ≠ b := fun h => hbS (h ▸ haS)
    refine ⟨(a, b), by simp [haS, hbS], Subtype.ext ?_⟩
    exact ((Sym2.mem_and_mem_iff hab).1 ⟨ha, hb⟩).symm
  · simp only [cap]
    rw [dite_eq_left (hne p hp)]

/-- **The cut constraint of a pair bounds its edge.** Let $x \in \mathbb{R}^E$ and let $e = uv$
be an edge. If $x$ satisfies the degree constraints $x(\delta(u)) = 2$ and $x(\delta(v)) = 2$ at
the endpoints of $e$ and the cut constraint $x(\delta(\{u, v\})) \ge 2$, then $x_e \le 1$.

Source: derived here. -/
theorem le_one_of_two_le_cutValue_pair {n : ℕ} {x : Edge n → ℝ} {e : Edge n} {u v : Fin n}
    (he : e.1 = s(u, v)) (hu : cutValue x {u} = 2) (hv : cutValue x {v} = 2)
    (huv : 2 ≤ cutValue x {u, v}) : x e ≤ 1 := by
  have hne : u ≠ v := by
    have h := e.2
    rw [he] at h
    exact h
  have hx : cap x u v = x e := by
    unfold cap
    rw [dite_eq_left hne]
    exact congrArg x (Subtype.ext he.symm)
  have key := cutCapacity_insert_sub_singleton (cap_symm x) (S := {v}) (x := u)
    (by simpa using hne)
  rw [Finset.sum_singleton, hx] at key
  rw [cutValue_eq_cutCapacity] at hu hv huv
  linarith

/-- **Coordinates of feasible points are at most one.** Let $n \ge 3$ and let
$x \in \mathbb{R}^E$ be a feasible point of the subtour elimination LP. Then $x_e \le 1$ for
every edge $e$.

Source: derived here. -/
theorem IsFeasible.le_one {n : ℕ} {x : Edge n → ℝ} (hx : IsFeasible x) (hn : 3 ≤ n)
    (e : Edge n) : x e ≤ 1 := by
  have hpair : ∀ z : Sym2 (Fin n), ∃ u v, z = s(u, v) := Sym2.ind fun u v => ⟨u, v, rfl⟩
  obtain ⟨u, v, he⟩ := hpair e.1
  refine le_one_of_two_le_cutValue_pair he (hx.degree u) (hx.degree v)
    (hx.cut _ (Finset.insert_nonempty _ _) fun h => ?_)
  have hcard := congrArg Finset.card h
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have := Finset.card_le_two (a := u) (b := v)
  omega

/-! ### Indicator vectors of tours -/

private lemma val_finRotate {n : ℕ} (i : Fin n) :
    (finRotate n i : ℕ) = if (i : ℕ) + 1 = n then 0 else (i : ℕ) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [coe_finRotate]
  simp [Fin.ext_iff]

private lemma finRotate_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  rw [val_finRotate] at h'
  have := i.isLt
  split_ifs at h' <;> omega

private lemma finRotate_finRotate_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finRotate n (finRotate n i) ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  rw [val_finRotate, val_finRotate] at h'
  have := i.isLt
  split_ifs at h' with h₁ h₂ h₂ <;> simp_all <;> omega

-- A set of positions closed under the rotation and holding one position holds all of them.
private lemma forall_of_finRotate {n : ℕ} (hn : 2 ≤ n) {P : Fin n → Prop}
    (hP : ∀ j, P j → P (finRotate n j)) {j₀ : Fin n} (h₀ : P j₀) (k : Fin n) : P k := by
  obtain ⟨m, hm⟩ := (isCycle_finRotate_of_le hn).exists_pow_eq (finRotate_ne_self hn j₀)
    (finRotate_ne_self hn k)
  rw [← hm]
  clear hm
  induction m with
  | zero => simpa using h₀
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hP _ ih

private lemma cap_cycleIndicator {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    cap (cycleIndicator σ) a b =
      if b = σ (finRotate n (σ.symm a)) ∨ b = σ ((finRotate n).symm (σ.symm a)) then 1
      else 0 := by
  unfold cap cycleIndicator
  by_cases hab : a = b
  · subst hab
    have h₁ : a ≠ σ (finRotate n (σ.symm a)) := fun h => finRotate_ne_self hn (σ.symm a)
      (σ.injective (by rw [← h, Equiv.apply_symm_apply]))
    have h₂ : a ≠ σ ((finRotate n).symm (σ.symm a)) := fun h => finRotate_ne_self hn
      ((finRotate n).symm (σ.symm a))
      (by rw [Equiv.apply_symm_apply]; exact σ.injective (by rw [← h, Equiv.apply_symm_apply]))
    rw [dite_eq_right (not_not.mpr rfl), ite_eq_right (not_or.mpr ⟨h₁, h₂⟩)]
  · rw [dite_eq_left hab]
    congr 1
    apply propext
    constructor
    · rintro ⟨j, hj⟩
      rcases Sym2.eq_iff.1 hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left
        rw [Equiv.symm_apply_apply]
      · right
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    · rintro (h | h)
      · subst h
        refine ⟨σ.symm a, ?_⟩
        change s(a, _) = _
        rw [Equiv.apply_symm_apply]
      · subst h
        refine ⟨(finRotate n).symm (σ.symm a), ?_⟩
        change s(a, _) = _
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Sym2.eq_swap]

private lemma cutValue_cycleIndicator_singleton {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    (a : Fin n) : cutValue (cycleIndicator σ) {a} = 2 := by
  have hnext : σ (finRotate n (σ.symm a)) ≠ a := fun h => finRotate_ne_self (by omega)
    (σ.symm a) (σ.injective (by rw [h, Equiv.apply_symm_apply]))
  have hprev : σ ((finRotate n).symm (σ.symm a)) ≠ a := fun h => finRotate_ne_self (by omega)
    ((finRotate n).symm (σ.symm a))
    (by rw [Equiv.apply_symm_apply]; exact σ.injective (by rw [h, Equiv.apply_symm_apply]))
  have hne : σ (finRotate n (σ.symm a)) ≠ σ ((finRotate n).symm (σ.symm a)) := fun h =>
    finRotate_finRotate_ne_self hn (σ.symm a) (by rw [σ.injective h, Equiv.apply_symm_apply])
  rw [cutValue_eq_cutCapacity, cutCapacity_singleton]
  simp_rw [cap_cycleIndicator (by omega) σ a]
  rw [Finset.sum_boole]
  have hset : (Finset.univ \ {a}).filter (fun b => b = σ (finRotate n (σ.symm a)) ∨
      b = σ ((finRotate n).symm (σ.symm a))) =
      {σ (finRotate n (σ.symm a)), σ ((finRotate n).symm (σ.symm a))} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
      true_and, Finset.mem_insert]
    constructor
    · exact fun h => h.2
    · rintro (rfl | rfl)
      · exact ⟨hnext, Or.inl rfl⟩
      · exact ⟨hprev, Or.inr rfl⟩
  rw [hset, Finset.card_pair hne]
  norm_num

private lemma two_le_cutValue_cycleIndicator {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    {S : Finset (Fin n)} (hS : S.Nonempty) (hSV : S ≠ Finset.univ) :
    2 ≤ cutValue (cycleIndicator σ) S := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ : ∃ b, b ∉ S := by
    by_contra h
    push Not at h
    exact hSV (Finset.eq_univ_of_forall h)
  obtain ⟨j, hj, hj'⟩ : ∃ j, σ j ∈ S ∧ σ (finRotate n j) ∉ S := by
    by_contra h
    push Not at h
    have := forall_of_finRotate (by omega) (P := fun j => σ j ∈ S) h (j₀ := σ.symm a)
      (by simpa using ha) (σ.symm b)
    exact hb (by simpa using this)
  obtain ⟨k, hk, hk'⟩ : ∃ k, σ k ∉ S ∧ σ (finRotate n k) ∈ S := by
    by_contra h
    push Not at h
    have := forall_of_finRotate (by omega) (P := fun j => σ j ∉ S) h (j₀ := σ.symm b)
      (by simpa using hb) (σ.symm a)
    exact this (by simpa using ha)
  have hp : (σ j, σ (finRotate n j)) ≠ (σ (finRotate n k), σ k) := by
    intro h
    simp only [Prod.mk.injEq] at h
    have h₁ := σ.injective h.1
    have h₂ := σ.injective h.2
    exact finRotate_finRotate_ne_self hn k (by rw [← h₁, h₂])
  have h₁ : cap (cycleIndicator σ) (σ j) (σ (finRotate n j)) = 1 := by
    rw [cap_cycleIndicator (by omega), ite_eq_left (Or.inl (by rw [Equiv.symm_apply_apply]))]
  have h₂ : cap (cycleIndicator σ) (σ (finRotate n k)) (σ k) = 1 := by
    rw [cap_cycleIndicator (by omega),
      ite_eq_left (Or.inr (by rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]))]
  rw [cutValue_eq_cutCapacity, cutCapacity, ← Finset.sum_product']
  calc (2 : ℝ) = ∑ p ∈ {(σ j, σ (finRotate n j)), (σ (finRotate n k), σ k)},
        cap (cycleIndicator σ) p.1 p.2 := by
        rw [Finset.sum_pair hp, h₁, h₂]
        norm_num
    _ ≤ ∑ p ∈ S ×ˢ (Finset.univ \ S), cap (cycleIndicator σ) p.1 p.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
          cap_nonneg (fun e => ?_) _ _
        · intro p hp'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
          rcases hp' with rfl | rfl
          · exact Finset.mem_product.2 ⟨hj, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hj'⟩⟩
          · exact Finset.mem_product.2 ⟨hk', Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hk⟩⟩
        · unfold cycleIndicator
          split_ifs <;> norm_num

/-- **Indicator vectors of tours are feasible.** Let $n \ge 3$ and let $\sigma$ be a permutation
of $V = \{0, \dots, n - 1\}$. The indicator vector of the edges of the closed tour
$\sigma(0), \sigma(1), \dots, \sigma(n - 1), \sigma(0)$ is a feasible point
of the subtour elimination LP.

Source: [Martin Grötschel, László Lovász and Alexander Schrijver, *Geometric Algorithms and
Combinatorial Optimization* (§8.5, p. 263: the incidence vector of a tour satisfies (8.5.26) and
(8.5.28), first edition)][grotschel1988geometric]. -/
theorem isFeasible_cycleIndicator {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    IsFeasible (cycleIndicator σ) where
  degree a := cutValue_cycleIndicator_singleton hn σ a
  cut _ hS hSV := two_le_cutValue_cycleIndicator hn σ hS hSV
  nonneg e := by
    unfold cycleIndicator
    split_ifs <;> norm_num

/-! ### The LP value and the minimum tour length -/

private lemma sum_map_range_eq_sum_fin {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → M) :
    ((List.range n).map F).sum = ∑ j : Fin n, F j := by
  rw [← Finset.sum_range]
  rfl

private lemma objective_nonneg (i : TspInstance) {x : Edge i.1 → ℝ} (hx : ∀ e, 0 ≤ x e) :
    0 ≤ objective i x :=
  Finset.sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (hx e)

private lemma bddBelow_objective (i : TspInstance) :
    BddBelow (objective i '' {x | IsFeasible x}) :=
  ⟨0, by
    rintro _ ⟨x, hx, rfl⟩
    exact objective_nonneg i hx.nonneg⟩

/-- **Objective value of a tour's indicator vector.** Let $(n, w, B)$ be a symmetric TSP
instance with $n \ge 3$ whose weight matrix is symmetric, $w_{u,v} = w_{v,u}$ for all
$u, v \in V = \{0, \dots, n - 1\}$, and let $\sigma$ be a permutation of $V$. The objective value
of the indicator vector $\chi$ of the edges of the closed tour
$\sigma(0), \sigma(1), \dots, \sigma(n - 1), \sigma(0)$ is the length of the
tour $(\sigma(0), \dots, \sigma(n - 1))$:
$\sum_{e \in E} c_e \chi_e = \sum_{j < n} w_{\sigma(j), \sigma((j + 1) \bmod n)}$.

Source: derived here. -/
theorem objective_cycleIndicator (i : TspInstance)
    (hsymm : ∀ u v : Fin i.1, weight i u v = weight i v u) (hn : 3 ≤ i.1)
    (σ : Equiv.Perm (Fin i.1)) :
    objective i (cycleIndicator σ) = TourLength i.2.1 (List.ofFn fun j => (σ j : ℕ)) := by
  have hadj : ∀ j, σ j ≠ σ (finRotate i.1 j) := fun j h =>
    finRotate_ne_self (by omega) j (σ.injective h).symm
  let f : Fin i.1 → Edge i.1 := fun j => ⟨s(σ j, σ (finRotate i.1 j)), hadj j⟩
  have hf : Function.Injective f := by
    intro j j' h
    have h' : s(σ j, σ (finRotate i.1 j)) = s(σ j', σ (finRotate i.1 j')) :=
      congrArg Subtype.val h
    rcases Sym2.eq_iff.1 h' with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
    · exact σ.injective h₁
    · exact absurd (by rw [σ.injective h₂, ← σ.injective h₁])
        (finRotate_finRotate_ne_self hn j)
  have hind : ∀ e, cycleIndicator σ e = if e ∈ Finset.univ.image f then 1 else 0 := by
    intro e
    unfold cycleIndicator
    congr 1
    apply propext
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, Subtype.ext hj.symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, rfl⟩
  have hcost : ∀ j, edgeCost i (f j) = weight i (σ j) (σ (finRotate i.1 j)) := by
    intro j
    simp only [edgeCost, f, Sym2.inf_mk, Sym2.sup_mk]
    rcases le_total (σ j) (σ (finRotate i.1 j)) with h | h
    · rw [inf_eq_left.2 h, sup_eq_right.2 h]
    · rw [inf_eq_right.2 h, sup_eq_left.2 h, hsymm]
  have htour : (TourLength i.2.1 (List.ofFn fun j => (σ j : ℕ)) : ℝ) =
      ∑ j, (weight i (σ j) (σ (finRotate i.1 j)) : ℝ) := by
    rw [TourLength, List.length_ofFn, sum_map_range_eq_sum_fin, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h₁ : (List.ofFn fun j => (σ j : ℕ)).getD j 0 = σ j := by
      simp [List.getD_eq_getElem?_getD]
    have h₂ : (List.ofFn fun j => (σ j : ℕ)).getD (((j : ℕ) + 1) % i.1) 0 =
        σ (finRotate i.1 j) := by
      have hr : ((j : ℕ) + 1) % i.1 = finRotate i.1 j := by
        rw [val_finRotate]
        split_ifs with h
        · simp [h]
        · exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
      rw [hr]
      simp [List.getD_eq_getElem?_getD]
    rw [h₁, h₂]
    rfl
  rw [objective]
  simp_rw [hind, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_image hf.injOn]
  simp_rw [hcost]
  exact htour.symm

/-- **The LP value is at most the minimum tour length.** Let $(n, w, B)$ be a symmetric TSP
instance with $n \ge 3$ whose weight matrix is symmetric, $w_{u,v} = w_{v,u}$ for all
$u, v \in V = \{0, \dots, n - 1\}$. Then
$\mathrm{OPT}_{\mathrm{LP}} \le \mathrm{OPT}$: the optimal value of the subtour elimination LP is
at most the minimum tour length.

Source: [David P. Williamson, *Analysis of the Held-Karp Heuristic for the Traveling
Salesman Problem* (§1.2, pp. 16–17: the LP is a relaxation of the tours, and its value is at
most the cost of the optimal tour, in the scan the author posts)][williamson1990heldkarp]. -/
theorem lpValue_le_minTourLength (i : TspInstance)
    (hsymm : ∀ u v : Fin i.1, weight i u v = weight i v u) (hn : 3 ≤ i.1) :
    lpValue i ≤ minTourLength i := by
  obtain ⟨σ, hσ⟩ := ciInf_mem fun σ : Equiv.Perm (Fin i.1) =>
    TourLength i.2.1 (List.ofFn fun j => (σ j : ℕ))
  rw [minTourLength, ← hσ, ← objective_cycleIndicator i hsymm hn σ]
  exact csInf_le (bddBelow_objective i) ⟨_, isFeasible_cycleIndicator hn σ, rfl⟩

/-- **The LP attains its optimal value.** Let $(n, w, B)$ be a symmetric TSP instance with
$n \ge 3$. Then $\mathrm{OPT}_{\mathrm{LP}}$ is the least objective value
$\sum_{e \in E} c_e x_e$ of a feasible point $x \in \mathbb{R}^E$: the infimum that defines it is
a minimum.

Source: derived here, for the LP of [David P. Williamson, *Analysis of the Held-Karp Heuristic
for the Traveling Salesman Problem* (§1.2, LP (1.1), p. 17, in the scan the author
posts)][williamson1990heldkarp]. -/
theorem isLeast_lpValue (i : TspInstance) (hn : 3 ≤ i.1) :
    IsLeast (objective i '' {x | IsFeasible x}) (lpValue i) := by
  have hne : {x : Edge i.1 → ℝ | IsFeasible x}.Nonempty :=
    ⟨_, isFeasible_cycleIndicator hn 1⟩
  have hclosed : IsClosed {x : Edge i.1 → ℝ | IsFeasible x} := by
    have hset : {x : Edge i.1 → ℝ | IsFeasible x} =
        {x | (∀ v, cutValue x {v} = 2) ∧
          (∀ S : Finset (Fin i.1), S.Nonempty → S ≠ Finset.univ → 2 ≤ cutValue x S) ∧
          ∀ e, 0 ≤ x e} := by
      ext x
      exact ⟨fun h => ⟨h.degree, h.cut, h.nonneg⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    rw [hset]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun v => ?_).inter ((isClosed_iInter fun S =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => ?_).inter (isClosed_iInter fun e => ?_))
    · exact isClosed_eq (continuous_cutValue _) continuous_const
    · exact isClosed_le continuous_const (continuous_cutValue _)
    · exact isClosed_le continuous_const (continuous_apply e)
  have hcompact : IsCompact {x : Edge i.1 → ℝ | IsFeasible x} :=
    isCompact_Icc.of_isClosed_subset hclosed fun x hx =>
      ⟨fun e => hx.nonneg e, fun e => hx.le_one hn e⟩
  have hcont : Continuous (objective i) :=
    continuous_finsetSum _ fun e _ => continuous_const.mul (continuous_apply e)
  obtain ⟨x, hx, hmin⟩ := hcompact.exists_isMinOn hne hcont.continuousOn
  have hleast : IsLeast (objective i '' {x | IsFeasible x}) (objective i x) :=
    ⟨Set.mem_image_of_mem _ hx, by
      rintro _ ⟨y, hy, rfl⟩
      exact isMinOn_iff.1 hmin y hy⟩
  rwa [lpValue, hleast.csInf_eq]

/-- **Optimal solutions attain the LP value.** For a symmetric TSP instance $(n, w, B)$ and an
optimal solution $x \in \mathbb{R}^E$ of the subtour elimination LP,
$\sum_{e \in E} c_e x_e = \mathrm{OPT}_{\mathrm{LP}}$.

Source: derived here. -/
theorem IsOptimal.objective_eq_lpValue {i : TspInstance} {x : Edge i.1 → ℝ}
    (hx : IsOptimal i x) : objective i x = lpValue i := by
  have hleast : IsLeast (objective i '' {x | IsFeasible x}) (objective i x) :=
    ⟨Set.mem_image_of_mem _ hx.1, by
      rintro _ ⟨y, hy, rfl⟩
      exact isMinOn_iff.1 hx.2 y hy⟩
  rw [lpValue, hleast.csInf_eq]

/-- **The LP has an optimal solution.** Let $(n, w, B)$ be a symmetric TSP instance with
$n \ge 3$. Then the subtour elimination LP has an optimal solution $x \in \mathbb{R}^E$.

Source: derived here, for the LP of [David P. Williamson, *Analysis of the Held-Karp Heuristic
for the Traveling Salesman Problem* (§1.2, LP (1.1), p. 17, in the scan the author
posts)][williamson1990heldkarp]. -/
theorem exists_isOptimal (i : TspInstance) (hn : 3 ≤ i.1) : ∃ x, IsOptimal i x := by
  obtain ⟨⟨x, hx, hxv⟩, hlow⟩ := isLeast_lpValue i hn
  refine ⟨x, hx, isMinOn_iff.2 fun y hy => ?_⟩
  rw [hxv]
  exact hlow ⟨y, hy, rfl⟩

/-! ### Separation -/

/-- **Separation by a global minimum cut.** Let $x \in \mathbb{R}^E$ and let $S$ be a global
minimum cut for the capacities $x$: $\emptyset \ne S \subsetneq V$, and
$x(\delta(S)) \le x(\delta(T))$ for every $T$ with $\emptyset \ne T \subsetneq V$. Then $x$ is a
feasible point of the subtour elimination LP if and only if it satisfies the degree constraints
$x(\delta(v)) = 2$ for every $v \in V$, the nonnegativity constraints $x_e \ge 0$ for every
$e \in E$, and the cut constraint $x(\delta(S)) \ge 2$ of $S$.

Source: [Martin Grötschel, László Lovász and Alexander Schrijver, *Geometric Algorithms and
Combinatorial Optimization* (§8.5, p. 264, first edition)][grotschel1988geometric]. -/
theorem isFeasible_iff_of_isMinOn {n : ℕ} {x : Edge n → ℝ} {S : Finset (Fin n)}
    (hS : S.Nonempty) (hSV : S ≠ Finset.univ)
    (hmin : IsMinOn (cutValue x) {T | T.Nonempty ∧ T ≠ Finset.univ} S) :
    IsFeasible x ↔ (∀ v, cutValue x {v} = 2) ∧ (∀ e, 0 ≤ x e) ∧ 2 ≤ cutValue x S :=
  ⟨fun hx => ⟨hx.degree, hx.nonneg, hx.cut S hS hSV⟩, fun ⟨hdeg, hnonneg, hcut⟩ =>
    ⟨hdeg, fun T hT hTV => hcut.trans (isMinOn_iff.1 hmin T ⟨hT, hTV⟩), hnonneg⟩⟩

end Cslib.Algorithms.Lean.Approximation.SubtourEliminationLP
