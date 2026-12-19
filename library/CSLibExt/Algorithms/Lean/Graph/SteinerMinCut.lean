/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.GomoryHuCuts
public import MathlibExt.Combinatorics.Optimization.ConstrainedForest
public import MathlibExt.Combinatorics.SimpleGraph.MengerEdge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset

/-!
# Steiner minimum cuts

A shore is a vertex set, and `cutEdges` is its undirected edge boundary. We use finite
vertex types so that boundary weights are finite sums and minima are attained. Parallel
edges can be represented by their total weight, and loops never cross a cut. Values of
`w` off the edge set do not enter the sums. The decidability instances for vertices and
adjacency serve the finite-set and `IsSTEdgeCut` APIs and can be supplied classically.

The shore formulation also makes sense with signed weights and without connectivity.
For positive weights we prove agreement with minimization over arbitrary edge deletions
separating terminals. In a connected graph this common value is positive.

## References

* [J. Li and D. Panigrahi, *Deterministic Min-cut in Poly-logarithmic Max-flows*
  (§§1–2)][li2021deterministicmincut].
* [M. Henzinger, S. Rao and D. Wang, *Local Flow Partitioning for Faster Edge Connectivity*
  (§2)][henzinger2019localflow].
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Graph

open Finset
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsSTCut isSTCut_iff)
open MathlibExt.Combinatorics.Optimization.ConstrainedForest (cutEdges)
open MathlibExt.Combinatorics.SimpleGraph.MengerEdgeWanted (IsSTEdgeCut)

variable {V : Type*} [DecidableEq V] {R S : Finset V}

/-- A shore `S` of an `R`-Steiner cut contains some but not all terminals in `R`.
This condition does not depend on the graph or its weights.

Source: [J. Li and D. Panigrahi, *Deterministic Min-cut in Poly-logarithmic Max-flows*
(§1, before Theorem 1.2)][li2021deterministicmincut] for terminal separation;
[M. Henzinger, S. Rao and D. Wang, *Local Flow Partitioning for Faster Edge Connectivity*
(§2)][henzinger2019localflow] for the two sides of a cut meeting a set. -/
def IsSteinerCut (R S : Finset V) : Prop :=
  (S ∩ R).Nonempty ∧ ¬ R ⊆ S

variable [Fintype V]

/-- A shore splits the terminals precisely when it is an oriented cut for some terminal pair. -/
theorem isSteinerCut_iff_exists_isSTCut :
    IsSteinerCut R S ↔ ∃ s ∈ R, ∃ t ∈ R, IsSTCut s t S := by
  constructor
  · rintro ⟨⟨s, hs⟩, h⟩
    obtain ⟨t, ht, htS⟩ := not_subset.mp h
    exact ⟨s, (mem_inter.mp hs).2, t, ht, (mem_inter.mp hs).1, htS⟩
  · rintro ⟨s, hs, t, ht, hsS, htS⟩
    exact ⟨⟨s, mem_inter.mpr ⟨hsS, hs⟩⟩, fun h => htS (h ht)⟩

/-- Deleting the boundary of a Steiner cut separates two terminals on opposite sides.
Derived here by following a walk in the remaining graph. -/
theorem IsSteinerCut.exists_isSTEdgeCut (h : IsSteinerCut R S) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ s ∈ R, ∃ t ∈ R, IsSTCut s t S ∧ IsSTEdgeCut G s t (cutEdges G S) := by
  classical
  obtain ⟨s, hs, t, ht, hst⟩ := isSteinerCut_iff_exists_isSTCut.mp h
  refine ⟨s, hs, t, ht, hst, ?_, fun hreach => hst.2 ?_⟩
  · intro e he
    simp only [mem_coe, cutEdges, mem_filter, SimpleGraph.mem_edgeFinset] at he
    exact he.1
  rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
  have hsS := hst.1
  clear ht hst
  induction hreach with
  | refl => exact hsS
  | @tail u v _ hadj hu =>
    obtain ⟨huv, hkeep⟩ := SimpleGraph.deleteEdges_adj.mp hadj
    by_contra hv
    apply hkeep
    simp only [mem_coe, cutEdges, mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨G.mem_edgeSet.mpr huv, u, hu, v, hv, rfl⟩

variable (G : SimpleGraph V) (w : Sym2 V → ℝ)

/-- For at least two terminals in a finite undirected graph, `steinerMinCutValue` is the
minimum sum of edge weights across a shore splitting the terminals. The definition permits
arbitrary real weights; its edge-deletion interpretation below uses positive weights.

Source: [J. Li and D. Panigrahi, *Deterministic Min-cut in Poly-logarithmic Max-flows*
(§1, before Theorem 1.2; §2, before Definition 2.1)][li2021deterministicmincut].
The formulation by shores is derived here. -/
noncomputable def steinerMinCutValue (R : Finset V) (hR : 2 ≤ R.card) : ℝ := by
  classical
  refine (univ.filter (IsSteinerCut R)).inf' ?_ (fun S => ∑ e ∈ cutEdges G S, w e)
  obtain ⟨s, hs, t, ht, hst⟩ := one_lt_card.mp hR
  exact ⟨{s}, mem_filter.mpr ⟨mem_univ _, isSteinerCut_iff_exists_isSTCut.mpr
    ⟨s, hs, t, ht, by simp [isSTCut_iff, hst.symm]⟩⟩⟩

/-- For a finite undirected graph with real edge weights and at least two terminals, some
shore splitting the terminals attains the Steiner minimum, and no such shore has smaller
boundary weight. Derived here by finite minimization. -/
theorem steinerMinCutValue_isLeast (hR : 2 ≤ R.card) :
    IsLeast {a | ∃ S, IsSteinerCut R S ∧ ∑ e ∈ cutEdges G S, w e = a}
      (steinerMinCutValue G w R hR) := by
  classical
  unfold steinerMinCutValue
  constructor
  · generalize_proofs h
    obtain ⟨S, hS, eq⟩ := exists_mem_eq_inf' h (fun S => ∑ e ∈ cutEdges G S, w e)
    exact ⟨S, (mem_filter.mp hS).2, eq.symm⟩
  · rintro _ ⟨S, hS, rfl⟩
    exact inf'_le (fun S => ∑ e ∈ cutEdges G S, w e) (mem_filter.mpr ⟨mem_univ _, hS⟩)

/-- With positive edge weights and at least two terminals, the Steiner value is also the
least total weight of any edge set whose deletion disconnects two terminals.

Source: [J. Li and D. Panigrahi, *Deterministic Min-cut in Poly-logarithmic Max-flows*
(§1, before Theorem 1.2)][li2021deterministicmincut]. Agreement with the boundary minimum
is derived here by taking the reachable side after deleting a separating edge set. -/
theorem steinerMinCutValue_isLeast_edgeCuts [DecidableRel G.Adj]
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (hR : 2 ≤ R.card) :
    IsLeast {a | ∃ s ∈ R, ∃ t ∈ R, ∃ C, IsSTEdgeCut G s t C ∧ ∑ e ∈ C, w e = a}
      (steinerMinCutValue G w R hR) := by
  classical
  have hmin := steinerMinCutValue_isLeast G w hR
  constructor
  · obtain ⟨S, hS, hval⟩ := hmin.1
    obtain ⟨s, hs, t, ht, -, hcut⟩ := hS.exists_isSTEdgeCut G
    exact ⟨s, hs, t, ht, cutEdges G S, hcut, hval⟩
  · rintro _ ⟨s, hs, t, ht, C, hC, rfl⟩
    let H := G.deleteEdges (↑C : Set (Sym2 V))
    let S := univ.filter (H.Reachable s)
    have hmem (u : V) : u ∈ S ↔ H.Reachable s u := by simp [S]
    have hS : IsSteinerCut R S := isSteinerCut_iff_exists_isSTCut.mpr
      ⟨s, hs, t, ht, (hmem s).mpr .rfl, fun h => hC.2 ((hmem t).mp h)⟩
    refine (hmin.2 ⟨S, hS, rfl⟩).trans (sum_le_sum_of_subset_of_nonneg ?_
      fun e he _ => (hw e (hC.1 he)).le)
    intro e he
    simp only [cutEdges, mem_filter, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨heG, u, hu, v, hv, rfl⟩ := he
    by_contra hkeep
    have hadj : H.Adj u v := SimpleGraph.deleteEdges_adj.mpr ⟨G.mem_edgeSet.mp heG, hkeep⟩
    exact hv ((hmem v).mpr (((hmem u).mp hu).trans hadj.reachable))

/-- In a finite connected undirected graph with positive edge weights, the Steiner minimum
for at least two terminals is positive. Derived here from the edge-deletion characterization. -/
theorem steinerMinCutValue_pos (hG : G.Connected) (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    (hR : 2 ≤ R.card) : 0 < steinerMinCutValue G w R hR := by
  classical
  obtain ⟨s, _, t, _, C, hC, hval⟩ := (steinerMinCutValue_isLeast_edgeCuts G w hw hR).1
  obtain ⟨e, he, -⟩ := (hG.preconnected s t).some.exists_mem_edges_of_not_reachable_deleteEdges hC.2
  rw [← hval]
  exact sum_pos (fun i hi => hw i (hC.1 hi)) ⟨e, he⟩

/-- With exactly two distinct terminals the Steiner value equals the ordinary minimum
`s`–`t` cut value for boundary weight, even for signed weights. Either orientation is
allowed in a Steiner cut, whereas `minSTCutValue` puts `s` on the chosen side.

Source: [J. Li and D. Panigrahi, *Deterministic Min-cut in Poly-logarithmic Max-flows*
(§1, before Theorem 1.2)][li2021deterministicmincut] for the two-terminal case.
The extension to signed boundary weights is derived here by complementation. -/
theorem steinerMinCutValue_pair {s t : V} (hst : s ≠ t) :
    steinerMinCutValue G w {s, t} (card_pair hst).ge =
      minSTCutValue (fun S => ∑ e ∈ cutEdges G S, w e) s t hst := by
  classical
  obtain ⟨X, hX⟩ := exists_isMinimumSTCut (fun S => ∑ e ∈ cutEdges G S, w e) hst
  rw [minSTCutValue_eq hst hX]
  rw [isMinimumSTCut_iff] at hX
  apply (steinerMinCutValue_isLeast G w (card_pair hst).ge).unique
  refine ⟨⟨X, isSteinerCut_iff_exists_isSTCut.mpr ⟨s, by simp, t, by simp, hX.1⟩, rfl⟩, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  have hor : IsSTCut s t S ∨ IsSTCut s t Sᶜ := by
    rw [isSteinerCut_iff_exists_isSTCut] at hS
    simp only [mem_insert, mem_singleton, isSTCut_iff, mem_compl] at hS ⊢
    grind
  rcases hor with h | h
  · exact hX.2 S h
  have heq : cutEdges G Sᶜ = cutEdges G S := by
    ext e
    simp only [cutEdges, mem_filter, mem_compl, not_not]
    exact and_congr_right fun _ =>
      ⟨fun ⟨u, hu, v, hv, he⟩ => ⟨v, hv, u, hu, he.trans Sym2.eq_swap⟩,
       fun ⟨u, hu, v, hv, he⟩ => ⟨v, hv, u, hu, he.trans Sym2.eq_swap⟩⟩
  simpa only [heq] using hX.2 Sᶜ h

/-- With every vertex a terminal, on at least two vertices, the Steiner value is the global
minimum boundary weight: both shores must be nonempty and there is no further restriction.
For positive edge weights this is the weighted edge connectivity.

Source: [J. Li and D. Panigrahi, *Deterministic Min-cut in Poly-logarithmic Max-flows*
(§1, before Theorem 1.2)][li2021deterministicmincut] for the all-terminal case.
The extension to signed boundary weights is derived here. -/
theorem steinerMinCutValue_univ (hV : 2 ≤ Fintype.card V) :
    IsLeast {a | ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∑ e ∈ cutEdges G S, w e = a}
      (steinerMinCutValue G w univ (by simpa using hV)) := by
  have split (S : Finset V) : IsSteinerCut univ S ↔ S.Nonempty ∧ Sᶜ.Nonempty := by
    simp only [IsSteinerCut, inter_univ, not_subset, Finset.Nonempty, mem_univ, true_and, mem_compl]
  simpa only [split, and_assoc] using
    (steinerMinCutValue_isLeast G w (R := univ) (by simpa using hV))

/-- A trivial global minimum cut minimizes boundary weight over *all* proper nonempty
shores and has a singleton on one side. The minimum is not taken just over singletons.

Source: [M. Henzinger, S. Rao and D. Wang, *Local Flow Partitioning for Faster Edge
Connectivity* (§2)][henzinger2019localflow] for the size criterion for nontrivial cuts;
we use its negation among cuts minimizing the weighted objective. -/
def IsTrivialGlobalMinCut (S : Finset V) : Prop :=
  S.Nonempty ∧ Sᶜ.Nonempty ∧
    (∀ T : Finset V, T.Nonempty → Tᶜ.Nonempty →
      ∑ e ∈ cutEdges G S, w e ≤ ∑ e ∈ cutEdges G T, w e) ∧
    (S.card = 1 ∨ Sᶜ.card = 1)

/-- Derived here: a proper nonempty shore gives a trivial global minimum cut exactly when
its boundary has the all-terminal minimum weight and the two sides do not both have size
strictly greater than one. -/
theorem isTrivialGlobalMinCut_iff (hV : 2 ≤ Fintype.card V) (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) :
    IsTrivialGlobalMinCut G w S ↔
      (∑ e ∈ cutEdges G S, w e) = steinerMinCutValue G w univ (by simpa using hV) ∧
      ¬ (1 < S.card ∧ 1 < Sᶜ.card) := by
  have hmin := steinerMinCutValue_univ G w hV
  have hp := card_pos.mpr hS
  have hq := card_pos.mpr hSc
  constructor
  · rintro ⟨-, -, hleast, hsize⟩
    obtain ⟨T, hT, hTc, hval⟩ := hmin.1
    exact ⟨le_antisymm ((hleast T hT hTc).trans_eq hval) (hmin.2 ⟨S, hS, hSc, rfl⟩), by omega⟩
  · rintro ⟨hval, hsize⟩
    exact ⟨hS, hSc, fun T hT hTc => hval.trans_le (hmin.2 ⟨T, hT, hTc, rfl⟩), by omega⟩

end Cslib.Algorithms.Lean.Graph
