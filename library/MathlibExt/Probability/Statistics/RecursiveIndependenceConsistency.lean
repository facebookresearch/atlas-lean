/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.RecursiveIndependenceSearch
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Consistency of finite marginal-test searches

With a fixed finite set of coordinates, the event of a wrong component is contained in the
union of the edge-decision error events. No independence of these decisions is needed.
Consistency here requires vanishing errors under both the null and the alternative; power
alone at a fixed nonvanishing size is not enough. See Nilsson, Peña, Björkegren and Tegnér,
BMC Bioinformatics 8 (2007), 150, the consistency argument following Theorem 1.
-/

@[expose] public section

namespace MathlibExt.Probability.RecursiveIndependence

open Filter MeasureTheory Topology

/-- If the error probability of each pairwise decision tends to zero, the output converges
in probability to the vertices other than `y` reachable from `y` along the directed relation
`truth`. Sample laws may vary with sample size. For the symmetric marginal dependence graph of
a PCWT law, the population characterization identifies these vertices with the relevant set. -/
theorem tendsto_search_error {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ m, IsProbabilityMeasure (P m)] (y : V) (truth : V → V → Bool)
    (test : ℕ → Ω → V → V → Bool) (output : ℕ → Ω → Finset V)
    (run : ∀ m ω, ∃ c, SearchRun (test m ω) {y} (Finset.univ.erase y) (output m ω) c)
    (consistent : ∀ i j, Tendsto (fun m => P m {ω | test m ω i j ≠ truth i j}) atTop (𝓝 0)) :
    Tendsto (fun m => P m {ω | ∃ k, ¬ (k ∈ output m ω ↔ k ≠ y ∧
      Relation.ReflTransGen (fun a b => truth a b = true) y k)}) atTop (𝓝 0) := by
  have bound (m : ℕ) : {ω | ∃ k, ¬ (k ∈ output m ω ↔ k ≠ y ∧
      Relation.ReflTransGen (fun a b => truth a b = true) y k)} ⊆
      ⋃ ij : V × V, {ω | test m ω ij.1 ij.2 ≠ truth ij.1 ij.2} := by
    intro ω bad
    by_contra good
    have eq : test m ω = truth := by
      funext i j
      by_contra h
      exact good (Set.mem_iUnion.mpr ⟨(i,j), h⟩)
    obtain ⟨k, hk⟩ := bad
    obtain ⟨c, hc⟩ := run m ω
    exact hk (eq ▸ hc.mem_iff_reachable)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => 0) tendsto_const_nhds
      (h := fun m => ∑ ij : V × V, P m {ω | test m ω ij.1 ij.2 ≠ truth ij.1 ij.2})
  · simpa using tendsto_finsetSum Finset.univ (fun (ij : V × V) _ => consistent ij.1 ij.2)
  · exact .of_forall fun _ => zero_le
  · exact .of_forall fun m => (measure_mono (bound m)).trans (measure_iUnion_fintype_le ..)

end MathlibExt.Probability.RecursiveIndependence
