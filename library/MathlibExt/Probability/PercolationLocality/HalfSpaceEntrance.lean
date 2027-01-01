/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.HalfSpaceCrossing
public import MathlibExt.Probability.PercolationLocality.FirstExitWalk
public import MathlibExt.Probability.Percolation.Exploration

/-! # First entrance into an upper half-space without exposing any of its internal bonds -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph ProductBondPercolation StatMech MeasureTheory Filter Topology
open scoped NNReal

variable {V : Type*} (G : SimpleGraph V) (D : V → V → ℝ) (o : V) (t : ℝ)

/-- **Bonds below a target.** From a finite window discard precisely the bonds for which both
endpoints have modular weight at least $\exp(t)$ relative to $o$.

Source: Local definition for the half-space crossing argument; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def lowerWindow (F : Finset (Sym2 V)) : Finset (Sym2 V) := by
  classical
  exact F.filter (fun e => e ∉ ({v | Real.exp t ≤ D o v} : Set V).sym2)

/-- **First-entrance vertex.** The vertex $y$ meets the height target and can be reached from
$o$ in the upper half-space using only the finite window's bonds not wholly above the target.

Source: Local definition for the half-space crossing argument; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def entranceEvent (F : Finset (Sym2 V)) (y : V) : Set (Sym2 V → Bool) :=
  {ω | Real.exp t ≤ D o y ∧ ω ∈ windowConnection (upperGraph G D o) (lowerWindow D o t F) o y}

/-- **First entrance uses no internal target bonds.** The event that a given vertex is an
entrance point is determined by the lower window $F_{-}$.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem entrance_dependsOn (F : Finset (Sym2 V)) (y : V) :
    StatMech.DependsOn (entranceEvent G D o t F y) (lowerWindow D o t F : Set (Sym2 V)) :=
  fun ω η ha => and_congr_right fun _ => windowConnection_dependsOn _ _ _ _ ω η ha

/-- **Entrance decomposition.** When the root $o$ is below the target, a finite-window crossing
is equivalent to the existence of an entrance vertex among the endpoints of its bonds.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem halfSpaceWindow_entrances [DecidableEq V] (F : Finset (Sym2 V)) (ho : D o o < Real.exp t) :
    halfSpaceWindow G D o t F = ⋃ y ∈ F.biUnion Sym2.toFinset, entranceEvent G D o t F y := by
  classical
  ext ω
  constructor
  · intro h
    obtain ⟨z, hz, ⟨w⟩⟩ := Set.mem_iUnion₂.mp h
    let H := upperGraph G D o
    let S := {v | D o v < Real.exp t}
    obtain ⟨x, y, a, e, _, hx, hy, ha, _⟩ := split_first_exit w S ho (not_lt.mpr hz)
    have hxy := mem_window_edges.mp (show s(x,y) ∈ (openSubgraph H ω ⊓ fromEdgeSet
      (F : Set (Sym2 V))).edgeSet from e)
    have hlow {i : Sym2 V} (hi : i ∈ F) (hno : ¬∀ v ∈ i, Real.exp t ≤ D o v) :
        i ∈ lowerWindow D o t F := Finset.mem_filter.mpr ⟨hi, fun hm => hno
          (fun v hv => Set.mem_sym2_iff_subset.mp hm hv)⟩
    have hp : ω ∈ windowConnection H (lowerWindow D o t F) o x := by
      refine ⟨a.transfer _ (fun i hi => ?_)⟩
      obtain ⟨hH, hω, hF⟩ := mem_window_edges.mp (a.edges_subset_edgeSet hi)
      refine mem_window_edges.mpr ⟨hH, hω, hlow hF (fun hall => ?_)⟩
      let v := i.out.1
      have hv : v ∈ i := Sym2.out_fst_mem i
      exact (ha v (Walk.mem_support_of_mem_edges hi hv)).not_ge (hall v hv)
    have he : (openSubgraph H ω ⊓ fromEdgeSet (lowerWindow D o t F : Set (Sym2 V))).Adj x y :=
      mem_window_edges.mpr ⟨hxy.1, hxy.2.1, hlow hxy.2.2
        (fun hall => hx.not_ge (hall x (Sym2.mem_mk_left x y)))⟩
    refine Set.mem_iUnion₂.mpr ⟨y, Finset.mem_biUnion.mpr ⟨s(x,y), hxy.2.2,
      Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y)⟩, le_of_not_gt hy, hp.trans he.reachable⟩
  · intro h
    obtain ⟨y, _, hy, hw⟩ := Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion₂.mpr ⟨y, hy, windowConnection_mono _ o y (Finset.filter_subset _ _) hw⟩

end MathlibExt.Probability.PercolationLocality
