/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Dimer configurations and the dimer partition function

## Main definitions

* `SimpleGraph.dimerModel`: the dimer configurations, the dimer partition function and the
  Boltzmann dimer probability measure of a finite simple graph with edge weights.

## Main results

* `SimpleGraph.dimerConfigurations_edgeSet`: dimer configurations as edge sets.
* `SimpleGraph.dimerPartitionFunction_pos`: the partition function is positive when the weights
  are positive and a dimer configuration exists.
* `SimpleGraph.dimerPartitionFunction_one`: with unit weights it counts the dimer configurations.
* `SimpleGraph.dimerMeasure_one`: with unit weights the Boltzmann measure is uniform.

## Conventions

* A dimer configuration is a subgraph `M : G.Subgraph` with `M.IsPerfectMatching`.
* Edge weights are a function `G.edgeSet → ℝ`.
* The Boltzmann measure is a `PMF` on the finite set of dimer configurations.
-/

public section

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
-- The dimer configurations of `G`: its perfect matchings, as subgraphs of `G`.
noncomputable def dimerConfigurations : Finset G.Subgraph :=
  univ.filter fun M => M.IsPerfectMatching

open Classical in
-- The weight of a subgraph `M` of `G`: the product of `wt e` over the edges `e` of `G` in `M`.
noncomputable def dimerWeight (wt : G.edgeSet → ℝ) (M : G.Subgraph) : ℝ :=
  ∏ e ∈ univ.filter (fun e : G.edgeSet => (e : Sym2 V) ∈ M.edgeSet), wt e

-- The dimer partition function of `G` with edge weights `wt`.
noncomputable def dimerPartitionFunction (wt : G.edgeSet → ℝ) : ℝ :=
  ∑ M ∈ G.dimerConfigurations, G.dimerWeight wt M

variable {G}

theorem mem_dimerConfigurations {M : G.Subgraph} :
    M ∈ G.dimerConfigurations ↔ M.IsPerfectMatching := by
  classical
  simp [dimerConfigurations]

omit [DecidableEq V] in
private theorem dimerWeight_pos {wt : G.edgeSet → ℝ} (hwt : ∀ e, 0 < wt e) (M : G.Subgraph) :
    0 < G.dimerWeight wt M := by
  classical
  unfold dimerWeight
  exact prod_pos fun e _ => hwt e

/-- **The dimer partition function is positive.** Let $G = (V, E)$ be a finite simple graph with
positive edge weights $\mathrm{wt} : E \to (0, \infty)$, and let $Z(G, \mathrm{wt})$ be the sum,
over the dimer configurations $M$ of $G$ (the sets $M \subseteq E$ such that every vertex is
incident to exactly one edge of $M$), of $\prod_{e \in M} \mathrm{wt}(e)$. If $G$ has a dimer
configuration, then $Z(G, \mathrm{wt}) > 0$.

Source: derived here. -/
theorem dimerPartitionFunction_pos {wt : G.edgeSet → ℝ} (hwt : ∀ e, 0 < wt e)
    (hne : G.dimerConfigurations.Nonempty) : 0 < G.dimerPartitionFunction wt := by
  unfold dimerPartitionFunction
  exact sum_pos (fun M _ => dimerWeight_pos hwt M) hne

variable (G)

-- The Boltzmann dimer probability measure: each dimer configuration `M` gets the mass `w(M) / Z`.
noncomputable def dimerMeasure (wt : G.edgeSet → ℝ) (hwt : ∀ e, 0 < wt e)
    (hne : G.dimerConfigurations.Nonempty) : PMF G.dimerConfigurations :=
  PMF.ofFintype (fun M => ENNReal.ofReal (G.dimerWeight wt M / G.dimerPartitionFunction wt)) (by
    have hZ := dimerPartitionFunction_pos hwt hne
    rw [← ENNReal.ofReal_sum_of_nonneg fun M _ => div_nonneg (dimerWeight_pos hwt _).le hZ.le,
      ← sum_div, sum_coe_sort G.dimerConfigurations fun M => G.dimerWeight wt M]
    change ENNReal.ofReal (G.dimerPartitionFunction wt / G.dimerPartitionFunction wt) = 1
    rw [div_self hZ.ne', ENNReal.ofReal_one])

attribute [nolint docBlame] dimerConfigurations dimerWeight dimerPartitionFunction dimerMeasure

/-- **Dimer configuration and partition function on a finite weighted graph.** Let
$G = (V, E)$ be a finite simple graph with $|V| = 2n$ even ($n \ge 1$) and positive edge weights
$\mathrm{wt} : E \to (0, \infty)$. A dimer configuration (or perfect matching) of $G$ is a set
$M \subseteq E$ such that every vertex is incident to exactly one edge of $M$, and
$\mathcal{M}(G)$ is the set of dimer configurations of $G$. The first component is
$\mathcal{M}(G)$. The second is the dimer partition function

$$Z(G, \mathrm{wt}) = \sum_{M \in \mathcal{M}(G)} \prod_{e \in M} \mathrm{wt}(e).$$

The third is the Boltzmann dimer probability measure on $\mathcal{M}(G)$, defined when
$\mathcal{M}(G) \ne \emptyset$: it gives each $M \in \mathcal{M}(G)$ the probability
$\prod_{e \in M} \mathrm{wt}(e) / Z(G, \mathrm{wt})$.

The first two components are given by the same formulas for every finite simple graph and all
real edge weights: when $|V|$ is odd, $G$ has no dimer configuration and $Z(G, \mathrm{wt}) = 0$,
and when $V$ is empty, the empty configuration is the only one and $Z(G, \mathrm{wt}) = 1$. Only
the measure needs positive weights and $\mathcal{M}(G) \ne \emptyset$, which give
$Z(G, \mathrm{wt}) > 0$.

Representing a dimer configuration by the subgraph of $G$ with its edges and all vertices, and
the measure by a probability mass function on the finite set $\mathcal{M}(G)$, is introduced
here.

Source: as defined on the repository page [Dimer configuration and partition function on a
finite weighted graph](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/Probability/random-fields/dimer-models-and-height-functions/dimer-configuration-and-partition-function.md),
which credits [P. W. Kasteleyn, *The statistics of dimers on a lattice: I. The number of dimer
arrangements on a quadratic lattice* (Section 2)][kasteleyn1961statistics]
(not read; unverified); [R. Kenyon, *Lectures on dimers* (Section 2)][kenyon2009lectures]
(not read; unverified). -/
noncomputable def dimerModel (wt : G.edgeSet → ℝ) :
    Finset G.Subgraph × ℝ ×
      ((∀ e, 0 < wt e) → G.dimerConfigurations.Nonempty → PMF G.dimerConfigurations) :=
  (G.dimerConfigurations, G.dimerPartitionFunction wt, G.dimerMeasure wt)

theorem dimerModel_eq (wt : G.edgeSet → ℝ) :
    G.dimerModel wt = (G.dimerConfigurations, G.dimerPartitionFunction wt, G.dimerMeasure wt) := by
  unfold dimerModel
  rfl

/-- **Dimer configurations as edge sets.** Let $G = (V, E)$ be a finite simple graph, and represent
each dimer configuration of $G$ by the subgraph of $G$ with all vertices and the edges of the
configuration, so that every vertex has exactly one neighbour in it. Two such subgraphs with the
same edge set are equal, and a set $s$ of unordered pairs of vertices is the edge set of one of
them if and only if $s \subseteq E$ and every vertex of $G$ lies in exactly one pair of $s$.

Source: derived here. -/
theorem dimerConfigurations_edgeSet :
    Set.InjOn Subgraph.edgeSet (G.dimerConfigurations : Set G.Subgraph) ∧
      ∀ s : Set (Sym2 V), (∃ M ∈ G.dimerConfigurations, M.edgeSet = s) ↔
        s ⊆ G.edgeSet ∧ ∀ v, ∃! e, e ∈ s ∧ v ∈ e := by
  refine ⟨fun M₁ h₁ M₂ h₂ h => Subgraph.IsMatching.injOn_edgeSet
    (mem_dimerConfigurations.1 h₁).1 (mem_dimerConfigurations.1 h₂).1 h, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨M, hM, rfl⟩
    refine ⟨M.edgeSet_subset, fun v => ?_⟩
    obtain ⟨w, hw, hu⟩ := Subgraph.isPerfectMatching_iff.1 (mem_dimerConfigurations.1 hM) v
    refine ⟨s(v, w), ⟨Subgraph.mem_edgeSet.2 hw, Sym2.mem_mk_left v w⟩, ?_⟩
    rintro e ⟨he, hv⟩
    obtain ⟨w', rfl⟩ := Sym2.mem_iff_exists.1 hv
    rw [hu w' (Subgraph.mem_edgeSet.1 he)]
  · rintro ⟨hs, hu⟩
    have hle : fromEdgeSet s ≤ G := fun a b hab =>
      (mem_edgeSet G).1 (hs ((fromEdgeSet_adj s).1 hab).1)
    refine ⟨toSubgraph (fromEdgeSet s) hle, mem_dimerConfigurations.2 ?_, ?_⟩
    · refine Subgraph.isPerfectMatching_iff.2 fun v => ?_
      obtain ⟨e, ⟨he, hve⟩, heu⟩ := hu v
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
      refine ⟨w, ?_, fun w' hw' => ?_⟩
      · change (fromEdgeSet s).Adj v w
        exact (fromEdgeSet_adj s).2 ⟨he, G.ne_of_adj ((mem_edgeSet G).1 (hs he))⟩
      have h := (fromEdgeSet_adj s).1 (show (fromEdgeSet s).Adj v w' from hw')
      exact Sym2.congr_right.1 (heu s(v, w') ⟨h.1, Sym2.mem_mk_left v w'⟩)
    · ext e
      induction e using Sym2.ind with
      | h a b =>
        rw [Subgraph.mem_edgeSet, toSubgraph_adj, fromEdgeSet_adj]
        exact ⟨fun h => h.1, fun h => ⟨h, G.ne_of_adj ((mem_edgeSet G).1 (hs h))⟩⟩

open Classical in
theorem sum_dimerConfigurations {β : Type*} [AddCommMonoid β] (f : G.Subgraph → β)
    (g : Finset (Sym2 V) → β)
    (hfg : ∀ M ∈ G.dimerConfigurations, f M = g {e ∈ G.edgeFinset | e ∈ M.edgeSet}) :
    ∑ M ∈ G.dimerConfigurations, f M =
      ∑ s ∈ G.edgeFinset.powerset with ∀ v, #{e ∈ s | v ∈ e} = 1, g s := by
  classical
  obtain ⟨hinj, hiff⟩ := G.dimerConfigurations_edgeSet
  have hcard (s : Finset (Sym2 V)) (v : V) : #{e ∈ s | v ∈ e} = 1 ↔ ∃! e, e ∈ s ∧ v ∈ e := by
    rw [card_eq_one_iff_existsUnique]
    simp only [mem_filter]
  have hedge (M : G.Subgraph) : (({e ∈ G.edgeFinset | e ∈ M.edgeSet} : Finset (Sym2 V)) :
      Set (Sym2 V)) = M.edgeSet := by
    ext e
    simp only [coe_filter, mem_edgeFinset, Set.mem_ofPred_eq, and_iff_right_iff_imp]
    exact fun h => M.edgeSet_subset h
  refine sum_bij (fun M _ => {e ∈ G.edgeFinset | e ∈ M.edgeSet}) (fun M hM => ?_)
    (fun M₁ h₁ M₂ h₂ h => hinj h₁ h₂ ?_) (fun s hs => ?_) (fun M hM => hfg M hM)
  · obtain ⟨-, hu⟩ := (hiff M.edgeSet).1 ⟨M, hM, rfl⟩
    refine mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), fun v => (hcard _ v).2 ?_⟩
    simpa only [← mem_coe, hedge] using hu v
  · rw [← hedge M₁, ← hedge M₂, h]
  · obtain ⟨hs₁, hs₂⟩ := mem_filter.1 hs
    obtain ⟨M, hM, hMs⟩ := (hiff s).2 ⟨fun e he => mem_edgeFinset.1 (mem_powerset.1 hs₁ he),
      fun v => by simpa only [mem_coe] using (hcard s v).1 (hs₂ v)⟩
    refine ⟨M, hM, ?_⟩
    rw [← coe_inj, hedge, hMs]

theorem card_dimerConfigurations :
    #G.dimerConfigurations = #{s ∈ G.edgeFinset.powerset | ∀ v, #{e ∈ s | v ∈ e} = 1} := by
  classical
  simpa only [card_eq_sum_ones] using G.sum_dimerConfigurations (fun _ => 1) (fun _ => 1)
    fun _ _ => rfl

theorem dimerPartitionFunction_eq_sum (wt : G.edgeSet → ℝ) :
    G.dimerPartitionFunction wt =
      ∑ s ∈ G.edgeFinset.powerset with ∀ v, #{e ∈ s | v ∈ e} = 1,
        ∏ e ∈ univ.filter (fun e : G.edgeSet => (e : Sym2 V) ∈ s), wt e := by
  classical
  unfold dimerPartitionFunction
  refine G.sum_dimerConfigurations _ _ fun M _ => ?_
  unfold dimerWeight
  refine prod_congr (filter_congr fun e _ => ?_) fun _ _ => rfl
  rw [mem_filter, mem_edgeFinset]
  exact ⟨fun h => ⟨e.2, h⟩, fun h => h.2⟩

/-- **With unit weights the partition function counts the dimer configurations.** Let
$G = (V, E)$ be a finite simple graph, and let $Z(G, 1)$ be its dimer partition function with all
edge weights equal to $1$: the sum, over the dimer configurations $M$ of $G$ (the sets
$M \subseteq E$ such that every vertex is incident to exactly one edge of $M$), of
$\prod_{e \in M} 1$. Then $Z(G, 1)$ is the number of dimer configurations of $G$.

Source: derived here. -/
theorem dimerPartitionFunction_one :
    G.dimerPartitionFunction (fun _ => 1) = #G.dimerConfigurations := by
  classical
  unfold dimerPartitionFunction dimerWeight
  simp

/-- **With unit weights the Boltzmann measure is uniform.** Let $G = (V, E)$ be a finite simple
graph with at least one dimer configuration (a set $M \subseteq E$ such that every vertex is
incident to exactly one edge of $M$), and let $N \ge 1$ be the number of its dimer configurations.
With all edge weights equal to $1$, the Boltzmann dimer probability measure gives every dimer
configuration of $G$ the probability $1 / N$.

Source: derived here. -/
theorem dimerMeasure_one (hne : G.dimerConfigurations.Nonempty) (M : G.dimerConfigurations) :
    G.dimerMeasure (fun _ => 1) (fun _ => one_pos) hne M =
      (#G.dimerConfigurations : ENNReal)⁻¹ := by
  classical
  have hN : (0 : ℝ) < #G.dimerConfigurations := by exact_mod_cast hne.card_pos
  unfold dimerMeasure
  rw [PMF.ofFintype_apply, dimerPartitionFunction_one]
  unfold dimerWeight
  rw [prod_const_one, one_div, ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_natCast]

end SimpleGraph
