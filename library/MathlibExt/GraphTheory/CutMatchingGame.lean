/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

/-! # The cut-matching game with round-labelled multiedges

The history table is indexed by the round and the endpoint selected by the cut player. Thus a
later round can repeat a matching without identifying its edges with earlier ones.
-/

namespace WantedExt.GraphTheory.KhandekarRaoVaziraniCutMatchingGame

@[expose] public section

open scoped BigOperators

/-- **A side of a bisection.**
A side is a finite set $S$ of vertices of size $\lfloor n/2\rfloor$. When $n$ is even and
equals the number of vertices, its complement has the same size.

Source: Orecchia, Schulman, Vazirani and Vishnoi, *On Partitioning Graphs via Single Commodity
Flows*, STOC 2008, [§1, pp. 1–2](https://theory.epfl.ch/vishnoi/Publications_files/OSVV08.pdf#page=1),
for the equal sides chosen in the even-order game. -/
abbrev Bisection (V : Type*) (n : ℕ) := {S : Finset V // S.card = n / 2}

/-- A perfect matching across a cut, represented by a bijection of its two sides. -/
abbrev Matching {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (S : Bisection V n) := ↥S.val ≃ ↥S.valᶜ

/-- A game state: a multigraph (Mathlib `Graph`) with vertices in `V` whose edges carry
identities in `ℕ × V`. In the game, the edge `(t, x)` is the edge added in round `t` at the
vertex `x` of that round's chosen side. -/
abbrev State (V : Type*) := Graph V (ℕ × V)

/-- **A strategy for the cut player.**
Given the round number and the current multigraph, a cut strategy selects a side of size
$\lfloor n/2\rfloor$.

Source: Orecchia, Schulman, Vazirani and Vishnoi, *On Partitioning Graphs via Single Commodity
Flows*, STOC 2008, [§1, pp. 1–2](https://theory.epfl.ch/vishnoi/Publications_files/OSVV08.pdf#page=1),
for the cut player’s choice of a bisection. -/
abbrev CutPlayer (V : Type*) (n : ℕ) := ℕ → State V → Bisection V n

/-- **A strategy for the matching player.**
Given the round number, the current multigraph and the proposed side $S$, a matching strategy
returns a bijection from $S$ to its complement.

Source: Orecchia, Schulman, Vazirani and Vishnoi, *On Partitioning Graphs via Single Commodity
Flows*, STOC 2008, [§1, pp. 1–2](https://theory.epfl.ch/vishnoi/Publications_files/OSVV08.pdf#page=1),
for the response by a perfect matching. -/
abbrev MatchingPlayer (V : Type*) [Fintype V] [DecidableEq V] (n : ℕ) :=
  ℕ → State V → (S : Bisection V n) → Matching S

/-- **Edge Expansion.**
For a multigraph $H$ with vertex labels in $V$, take the minimum of $|\partial_H S|/|S|$
over nonempty $S\subseteq V$ with $|S|\le n/2$. The boundary counts each edge label with
one endpoint in $S$ and one outside it, including parallel edges separately. The value is zero
if there is no admissible set. On an arbitrary multigraph an infinite boundary is assigned
cardinality zero; every boundary of a finite-round game state is finite.

Source: Orecchia, Schulman, Vazirani and Vishnoi, *On Partitioning Graphs via Single Commodity
Flows*, [§1, p. 1](https://theory.epfl.ch/vishnoi/Publications_files/OSVV08.pdf#page=1),
for expansion on finite graphs with $n=|V|$. -/
noncomputable def edgeExpansion {V : Type*} [Fintype V] [DecidableEq V]
    (n : ℕ) (H : State V) : ℝ := by
  classical
  let ratios := (((Finset.univ : Finset V).powerset.erase ∅).filter
    fun S => S.card ≤ n / 2).image fun S =>
      ({e : ℕ × V | ∃ u ∈ S, ∃ v : V, v ∉ S ∧ H.IsLink e u v}.ncard : ℝ) /
        (S.card : ℝ)
  exact if h : ratios.Nonempty then ratios.min' h else 0

/-- A routing of `M` in `G`: for each `x ∈ S`, nonnegative weights summing to `1` on finitely
many walks of `G` from `x` to `M x` (a walk decomposition of a single-commodity flow with unit
supply on `S` and unit demand on its complement). -/
structure Routing {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) (S : Bisection V n) (M : Matching S) where
  /-- Finitely supported weights on the walks chosen for a terminal pair. -/
  paths : ∀ x : S.val, (G.Walk x.val (M x).val) →₀ ℝ
  nonneg : ∀ (x : S.val) p, 0 ≤ paths x p
  unit : ∀ x : S.val, (paths x).sum (fun _ w => w) = 1

/-- The load of a routing `R` on an edge `e`: the sum, over the terminals `x ∈ S` and the walks
`p` that `R` weights for `x`, of the weight of `p` times the number of times `p` traverses `e`.
Repeated traversals of the same edge each count. -/
noncomputable def Routing.load {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {G : SimpleGraph V} {S : Bisection V n} {M : Matching S}
    (R : Routing G S M) (e : Sym2 V) : ℝ := by
  classical
  exact ∑ x : S.val, (R.paths x).sum fun p w => w * (p.edges.count e : ℝ)

/-- **Plays of the cut-matching game with a fixed horizon.**
The two strategies determine a sequence of $T+1$ states starting from an edgeless multigraph.
Each step adds a matching with its own edge labels. The game records the terminal expansion
criterion for a winning cut strategy and the simultaneous routing criterion for a fixed play.

Source: Orecchia, Schulman, Vazirani and Vishnoi, *On Partitioning Graphs via Single Commodity
Flows*, STOC 2008, [§1, pp. 1–2](https://theory.epfl.ch/vishnoi/Publications_files/OSVV08.pdf#page=1),
for the game. The fixed horizon and routing predicate are part of the model here. -/
structure Game (V : Type*) [Fintype V] [DecidableEq V] (n T : ℕ) where
  /-- The multigraph at time zero and after each successive round. -/
  run : CutPlayer V n → MatchingPlayer V n → Fin (T + 1) → State V
  vertices : ∀ cut response t, (run cut response t).vertexSet = Set.univ
  initial : ∀ cut response, run cut response 0 = Graph.noEdge Set.univ (ℕ × V)
  step : ∀ cut response (t : Fin T) (e : ℕ × V) (u v : V),
    let H := run cut response t.castSucc
    let S := cut (t.val + 1) H
    let M := response (t.val + 1) H S
    (run cut response t.succ).IsLink e u v ↔ H.IsLink e u v ∨
      ∃ x : S.val, e = (t.val + 1, x.val) ∧
        ((u = x.val ∧ v = (M x).val) ∨ (v = x.val ∧ u = (M x).val))
  /-- The cut strategies which force the stated terminal expansion. -/
  Wins : CutPlayer V n → ℝ → Prop
  wins_iff : ∀ cut γ, Wins cut γ ↔
    0 < γ ∧ ∀ response, γ ≤ edgeExpansion n (run cut response (Fin.last T))
  /-- Existence of simultaneous routes for the matchings within a given congestion budget. -/
  IsRoutedWithCongestion : CutPlayer V n → MatchingPlayer V n → SimpleGraph V → ℝ → Prop
  routed_iff : ∀ cut response G κ, IsRoutedWithCongestion cut response G κ ↔
    0 ≤ κ ∧ ∃ R : ∀ t : Fin T,
      let H := run cut response t.castSucc
      let S := cut (t.val + 1) H
      Routing G S (response (t.val + 1) H S),
      ∀ e ∈ G.edgeSet, (∑ t : Fin T, (R t).load e) ≤ κ

end

private abbrev EntryTable (V : Type*) := ℕ × V → Option V

-- For edge (t,x), x is already an endpoint. Its table entry records the other one.
private def stateOf {V : Type*} (tab : EntryTable V) : State V where
  vertexSet := Set.univ
  IsLink e u v := ∃ y, tab e = some y ∧ ((u = e.2 ∧ v = y) ∨ (v = e.2 ∧ u = y))
  isLink_symm := by
    intro e _; constructor; rintro u v ⟨y, hy, h⟩; exact ⟨y, hy, h.symm⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e u v a b ⟨y, hy, h⟩ ⟨z, hz, h'⟩
    have he := Option.some.inj (hy.symm.trans hz); subst z
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  left_mem_of_isLink := by simp

private def history {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (cut : CutPlayer V n) (response : MatchingPlayer V n) : ℕ → EntryTable V
  | 0 => fun _ ↦ none
  | t + 1 =>
    let old := history cut response t
    let H := stateOf old
    let S := cut (t + 1) H
    let M := response (t + 1) H S
    fun e ↦ if e.1 = t + 1 then
      if hx : e.2 ∈ S.val then some (M ⟨e.2, hx⟩).val else none
    else old e

private theorem future_empty {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (cut : CutPlayer V n) (response : MatchingPlayer V n) (t : ℕ) (e : ℕ × V) (h : t < e.1) :
    history cut response t e = none := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [history, h.ne'] using ih (by omega)

private theorem next_link {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (cut : CutPlayer V n) (response : MatchingPlayer V n) (t : ℕ) (e : ℕ × V) (u v : V) :
    let H := stateOf (history cut response t)
    let S := cut (t + 1) H
    let M := response (t + 1) H S
    (stateOf (history cut response (t + 1))).IsLink e u v ↔ H.IsLink e u v ∨
      ∃ x : S.val, e = (t + 1, x.val) ∧
        ((u = x.val ∧ v = (M x).val) ∨ (v = x.val ∧ u = (M x).val)) := by
  intro H S M
  obtain ⟨r, x⟩ := e
  by_cases ht : r = t + 1
  · subst r
    have old := future_empty cut response t (t + 1, x) (by simp)
    have hold : ¬ H.IsLink (t + 1, x) u v := by
      rintro ⟨y, hy, _⟩; rw [old] at hy; contradiction
    rw [or_iff_right hold]
    have entry : history cut response (t + 1) (t + 1, x) =
        if hx : x ∈ S.val then some (M ⟨x, hx⟩).val else none := by simp [history, M, S, H]
    change (∃ y, history cut response (t + 1) (t + 1, x) = some y ∧ _) ↔ _
    rw [entry]; by_cases hx : x ∈ S.val <;> simp [hx]
  · simp [H, S, M, stateOf, history, ht]

private noncomputable abbrev ratio {V : Type*} (H : State V) (S : Finset V) : ℝ :=
  ({e : ℕ × V | ∃ u ∈ S, ∃ v : V, v ∉ S ∧ H.IsLink e u v}.ncard : ℝ) / S.card

private lemma expansion_ge_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {n : ℕ} (hn : 2 ≤ n) (H : State V) (γ : ℝ) : γ ≤ edgeExpansion n H ↔
    ∀ S : Finset V, S.Nonempty → S.card ≤ n / 2 → γ ≤ ratio H S := by
  classical
  let small := ((Finset.univ : Finset V).powerset.erase ∅).filter (fun S ↦ S.card ≤ n / 2)
  have mem (S : Finset V) : S ∈ small ↔ S.Nonempty ∧ S.card ≤ n / 2 := by
    simp only [small, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset,
      Finset.subset_univ, and_true, Finset.ne_empty_iff_nonempty]
  obtain ⟨x⟩ := ‹Nonempty V›
  have hs : small.Nonempty := ⟨{x}, (mem _).mpr ⟨Finset.singleton_nonempty _, by simp; omega⟩⟩
  have hi := hs.image (ratio H)
  have eqn : edgeExpansion n H = (small.image (ratio H)).min' hi := by
    unfold edgeExpansion; exact dite_eq_left hi
  rw [eqn, Finset.le_min'_iff]
  simp only [Finset.forall_mem_image, mem, and_imp]

private noncomputable def anyResponse {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (hcard : Fintype.card V = n) (heven : Even n) : MatchingPlayer V n := by
  intro _ _ S
  apply Fintype.equivOfCardEq
  rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, S.property, hcard]
  obtain ⟨k, hk⟩ := heven; omega

-- All edges of the multigraph after t rounds carry one of finitely many labels,
-- even though the ambient edge-label type contains all natural numbers.
private lemma history_finite {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (cut : CutPlayer V n) (response : MatchingPlayer V n) (t : ℕ) :
    (stateOf (history cut response t)).edgeSet.Finite := by
  apply ((Set.finite_Iic t).prod (Set.finite_univ (α := V))).subset
  intro e he
  obtain ⟨u, v, y, hy, _⟩ := (stateOf (history cut response t)).exists_isLink_of_mem_edgeSet he
  refine ⟨?_, Set.mem_univ _⟩
  change e.1 ≤ t
  by_contra! late
  rw [future_empty cut response t e late] at hy
  contradiction

/-- **The Khandekar-Rao-Vazirani cut-matching game.**
For even $n=|V|\ge2$, start with the edgeless multigraph on $V$. In each of $T$ rounds the
cut player chooses a bisection after seeing the current state. The matching player chooses
a perfect matching between the two sides. Add its edges to the state, with distinct labels
for distinct rounds, even when they join the same pair of vertices.

A cut strategy wins at target $\gamma>0$ when every response gives terminal edge expansion
at least $\gamma$. This expansion is the minimum of $|\partial S|/|S|$ over nonempty
$S\subseteq V$ with $|S|\le n/2$. Every run has finitely many edges and counts parallel edges
separately.

For fixed strategies and an input graph, routing at congestion $\kappa$ means that
$\kappa\ge0$ and each prescribed pair in each round can send one unit between its endpoints.
The unit may be split among finitely many walks. The aggregate load, counting every traversal
across all pairs and rounds, must be at most $\kappa$ on every input edge.

Sources:
- Khandekar, Rao and Vazirani, *Graph Partitioning using Single Commodity Flows*, STOC 2006,
  [§3.2, p. 388](https://people.eecs.berkeley.edu/~vazirani/pubs/partitioning.pdf#page=4),
  for obtaining a matching by decomposing a single-commodity flow across a bisection.
  The routing condition here tests the pairs of an already prescribed matching.
- Orecchia, Schulman, Vazirani and Vishnoi, *On Partitioning Graphs via Single Commodity
  Flows*, STOC 2008, [§1, pp. 1–2 of the authors’ copy](https://theory.epfl.ch/vishnoi/Publications_files/OSVV08.pdf#page=1),
  for the two-player game on the multiset union of matchings with target one. The horizon
  and positive expansion target are parameters here. -/
public noncomputable def cutMatchingGame (V : Type*) [Fintype V] [DecidableEq V]
    (n T : ℕ) (hcard : Fintype.card V = n) (heven : Even n) (hn : 2 ≤ n) : Game V n T := by
  classical
  have hV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let play (cut : CutPlayer V n) (response : MatchingPlayer V n) (t : Fin (T + 1)) :=
    stateOf (history cut response t.val)
  refine {
    run := play
    vertices := fun _ _ _ ↦ rfl
    initial := fun _ _ ↦ Graph.ext rfl (fun e x y ↦ by simp [play, stateOf, history])
    step := fun cut response t ↦ next_link cut response t.val
    Wins := fun cut γ ↦ 0 < γ ∧ Nonempty (MatchingPlayer V n) ∧
      ∀ response S, S.Nonempty → S.card ≤ n / 2 → γ ≤ ratio (play cut response (Fin.last T)) S
    wins_iff := ?_
    IsRoutedWithCongestion := fun cut response G κ ↦ 0 ≤ κ ∧ ∃ R : ∀ t : Fin T,
      let H := play cut response t.castSucc
      let S := cut (t.val + 1) H
      Routing G S (response (t.val + 1) H S),
      ∀ e ∈ G.edgeSet, (∑ t : Fin T, (R t).load e) ≤ κ
    routed_iff := fun _ _ _ _ ↦ Iff.rfl }
  intro cut γ
  have hr : Nonempty (MatchingPlayer V n) := ⟨anyResponse hcard heven⟩
  simp only [hr, true_and, expansion_ge_iff hn]

end WantedExt.GraphTheory.KhandekarRaoVaziraniCutMatchingGame
