/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Compiler.SSA.Interference
public import MathlibExt.Combinatorics.SimpleGraph.IntervalPathCover
public import MathlibExt.Combinatorics.SimpleGraph.PerfectElimination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.Extr
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Spill everywhere in register allocation

Without holes, spilling deletes vertices from the interference graph. With holes,
register demand is counted at each program point using the remaining live ranges.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Compiler.SpillEverywhere

/-- **Spill costs and interference.** On a finite variable type, allow an interval graph
of live intervals for straight-line code or a chordal graph for strict SSA. Each variable
has a nonnegative real spill cost. -/
structure Problem (V : Type*) [Fintype V] where
  /-- The interference graph. Its clique number is Maxlive, the original register pressure. -/
  graph : SimpleGraph V
  /-- A closed interval representation or a perfect elimination order. -/
  kind : (∃ l r : V → ℝ, SimpleGraph.IntervalPathCover.Model graph l r) ∨ graph.IsChordal
  /-- Cost of spilling each variable. -/
  weight : V → ℝ
  /-- Zero costs are allowed. -/
  nonneg : ∀ v, 0 ≤ weight v

variable {V : Type*} [Fintype V] (D : Problem V)

/-- The total weight of a set of spilled variables. -/
noncomputable def cost (W : Finset V) : ℝ := ∑ v ∈ W, D.weight v

/-- Register pressure without holes after deleting every vertex of the spill set. -/
noncomputable def remainingPressure (W : Finset V) : ℕ :=
  (D.graph.induce {v | v ∉ W}).cliqueNum

/-- **The spill everywhere problem.** Given an interval or chordal interference graph with
nonnegative weights and $r$ registers, $W$ solves the case without holes if the graph induced
by the unspilled variables has clique number at most $r$ and no other feasible spill set
has lower total weight. A spill frees the register over the whole live range.

Source: F. Bouchez, A. Darte and F. Rastello, "On the complexity of spill everywhere under
SSA form", *Proceedings of the 2007 ACM SIGPLAN/SIGBED Conference on Languages, Compilers,
and Tools for Embedded Systems (LCTES 2007)*, ACM, 2007, pp. 103–112,
doi:10.1145/1254766.1254782, author copy with the same theorem numbering arXiv:0710.3642v1
<https://arxiv.org/abs/0710.3642>, Section 2: the configurations (basic blocks give interval
graphs, strict SSA gives chordal graphs), the models with and without holes, weighted and
unweighted costs, Maxlive $\Omega$, the four targets $\Omega' \le \Omega - 1$,
$\Omega' \le \Omega - k$, $\Omega' \le k$ and $\Omega' \le r$, and the formulation as a
node deletion problem. (not read; unverified) -/
def IsOptimal (r : ℕ) (W : Finset V) : Prop :=
  remainingPressure D W ≤ r ∧ IsMinOn (cost D) {U | remainingPressure D U ≤ r} W

/-- For any register budget an optimum without holes exists. This uses
`Set.exists_min_image` on the feasible spill sets and `SimpleGraph.cliqueNum_of_isEmpty`
for the graph left by spilling all variables. -/
theorem exists_optimal (r : ℕ) : ∃ W, IsOptimal D r W := by
  classical
  let feasible : Set (Finset V) := {W | remainingPressure D W ≤ r}
  have h : feasible.Nonempty := by
    refine ⟨Finset.univ, ?_⟩
    let emptyRemaining : IsEmpty {v : V // v ∉ (Finset.univ : Finset V)} :=
      ⟨fun v => v.property (Finset.mem_univ _)⟩
    change remainingPressure D Finset.univ ≤ r
    rw [remainingPressure, SimpleGraph.cliqueNum_of_isEmpty]
    exact Nat.zero_le r
  obtain ⟨W, hW, hmin⟩ := Set.exists_min_image feasible (cost D) feasible.toFinite h
  exact ⟨W, hW, isMinOn_iff.mpr hmin⟩

/-- For a fixed decrease $k$, the target is Maxlive minus $k$, truncated at zero. -/
def IsOptimalDecrease (k : ℕ) (D : Problem V) (W : Finset V) : Prop :=
  IsOptimal D (D.graph.cliqueNum - k) W

/-- The incremental problem without holes asks for a decrease of one. -/
def IsIncremental (W : Finset V) : Prop := IsOptimalDecrease 1 D W

/-- The few-registers problem fixes the budget $r$ before taking the problem instance. -/
def IsOptimalFewRegisters (r : ℕ) (D : Problem V) (W : Finset V) : Prop :=
  IsOptimal D r W

/-- In the unweighted case every spill has unit cost. -/
def IsUnweighted : Prop := ∀ v, D.weight v = 1

/-- In the unweighted case the total cost is the number of spilled variables, by
`Finset.sum_const` for the constant weight one. -/
theorem cost_eq_card (h : IsUnweighted D) (W : Finset V) : cost D W = W.card := by
  unfold IsUnweighted at h
  simp only [cost, h, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Live ranges on program points realizing the given interference graph. A variable is
live at its definition and all its uses. Distinct variables interfere exactly when live
at a common point. -/
structure LiveRanges {V : Type*} (G : SimpleGraph V) (Point : Type*) where
  /-- Liveness before spilling. -/
  live : V → Point → Prop
  /-- The defining point of each variable. -/
  definition : V → Point
  /-- Points at which a variable is used. -/
  usedAt : V → Point → Prop
  /-- The defining point is in the live range. -/
  live_definition : ∀ v, live v (definition v)
  /-- Every use belongs to the live range. -/
  live_use : ∀ v p, usedAt v p → live v p
  /-- Intersections of different live ranges give precisely the edges of the graph. -/
  adj_iff : ∀ v u, G.Adj v u ↔ v ≠ u ∧ ∃ p, live v p ∧ live u p

namespace LiveRanges

variable {V Point : Type*} {G : SimpleGraph V}

/-- With holes, an unspilled variable occupies a register throughout its live range.
For a spilled variable only the definition and use points remain. -/
def Occupies (L : LiveRanges G Point) (W : Finset V) (v : V) (p : Point) : Prop :=
  L.live v p ∧ (v ∉ W ∨ p = L.definition v ∨ L.usedAt v p)

/-- A variable in the spill set occupies a register exactly at its definition and uses. -/
theorem occupies_of_mem (L : LiveRanges G Point) {W : Finset V} {v : V} (hv : v ∈ W)
    (p : Point) : L.Occupies W v p ↔ p = L.definition v ∨ L.usedAt v p := by
  refine ⟨fun h => h.2.resolve_left (not_not.mpr hv), fun h => ⟨?_, Or.inr h⟩⟩
  rcases h with rfl | h
  · exact L.live_definition v
  · exact L.live_use v p h

variable [Quiver Point] (P : SSA.Program Point V) (strict : P.IsStrict)
  (reachable : ∀ v u, P.operandUse v u → Nonempty (Quiver.Path P.cfg.entry u.label))

/-- A strict SSA program with reachable uses supplies live ranges for its interference
graph. The point for a φ operand is the corresponding predecessor's label. -/
def ofSSA : LiveRanges P.interferenceGraph Point where
  live := P.LiveAt
  definition := P.definition
  usedAt v p := ∃ u, P.operandUse v u ∧ p = u.label
  live_definition _ := Or.inl rfl
  live_use v _ := by
    rintro ⟨u, hu, rfl⟩
    exact P.liveAt_use strict hu (reachable v u hu)
  adj_iff _ _ := Iff.rfl

/-- In a strict SSA program with reachable uses, occupancy means either unspilled
liveness in the sense of `SSA.Program.LiveAt`, a definition, or an operand use at
the given label. -/
theorem occupies_ofSSA_iff (W : Finset V) (v : V) (p : Point) :
    (ofSSA P strict reachable).Occupies W v p ↔
      (v ∉ W ∧ P.LiveAt v p) ∨ p = P.definition v ∨ ∃ u, P.operandUse v u ∧ p = u.label := by
  by_cases h : v ∈ W
  · rw [occupies_of_mem _ h]
    simp only [h, not_true_eq_false, false_and, false_or]
    rfl
  · refine ⟨fun hx => Or.inl ⟨h, hx.1⟩, fun hx => ⟨?_, Or.inl h⟩⟩
    rcases hx with ⟨_, hl⟩ | rfl | ⟨u, hu, rfl⟩
    · exact hl
    · exact Or.inl rfl
    · exact P.liveAt_use strict hu (reachable v u hu)

end LiveRanges

/-- **Spill everywhere with holes.** For live ranges realizing the interference graph,
$W$ fits $r$ registers at every point, counting each occupying variable once, and has
minimum cost among all spill sets meeting these pointwise bounds. -/
def IsOptimalWithHoles {Point : Type*} (L : LiveRanges D.graph Point) (r : ℕ)
    (W : Finset V) : Prop :=
  let feasible : Set (Finset V) := {U | ∀ p, {v | L.Occupies U v p}.ncard ≤ r}
  W ∈ feasible ∧ IsMinOn (cost D) feasible W

end Cslib.Compiler.SpillEverywhere
