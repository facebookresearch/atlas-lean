/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ShiftHalfSpace
public import MathlibExt.Probability.PercolationLocality.CylinderSelection

/-! # Independence across a first-entrance boundary -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph ProductBondPercolation StatMech MeasureTheory Filter Topology
open scoped NNReal

variable {V : Type*} (G : SimpleGraph V)

private theorem trim_window [DecidablePred (· ∈ G.edgeSet)] (F : Finset (Sym2 V))
    (ω : Sym2 V → Bool) :
    let W := F.filter (fun e => e ∈ G.edgeSet)
    openSubgraph G ω ⊓ fromEdgeSet (W : Set (Sym2 V)) =
      openSubgraph G ω ⊓ fromEdgeSet (F : Set _) := by
  classical
  dsimp only
  ext x y
  change s(x,y) ∈ (openSubgraph G ω ⊓ _).edgeSet ↔ s(x,y) ∈ (openSubgraph G ω ⊓ _).edgeSet
  rw [mem_window_edges, mem_window_edges, Finset.mem_filter]
  tauto

/-- **An upper window uses only upper graph edges.** The hitting event ignores every bond in the
observation window $F$ which is not an edge of the upper graph.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem halfSpaceWindow_trim_dep (D : V → V → ℝ) (o : V) (t : ℝ) (K : Finset (Sym2 V))
    [DecidablePred (· ∈ (upperGraph G D o).edgeSet)] :
    StatMech.DependsOn (halfSpaceWindow G D o t K)
      ((K.filter (· ∈ (upperGraph G D o).edgeSet) : Finset _) : Set _) := by
  let H := upperGraph G D o
  let L := K.filter (· ∈ H.edgeSet)
  have he (z : V) : windowConnection H L o z = windowConnection H K o z := by
    ext ω
    change (openSubgraph H ω ⊓ fromEdgeSet (L : Set _)).Reachable o z ↔ _
    rw [trim_window H K ω]; rfl
  have heq : halfSpaceWindow G D o t L = halfSpaceWindow G D o t K := by
    unfold halfSpaceWindow
    exact Set.iUnion_congr fun z => Set.iUnion_congr fun _ => he z
  rw [← heq]
  exact (halfSpaceWindow_properties G D o t L).2

/-- **Disjoint entrance and continuation windows.** If $y$ has weight at least $e^t$ from $o$,
none of the lower-window bonds at $o$ is an upper edge at $y$. The weights here are modular
ratios for a group action with finite suborbits.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem lower_disjoint_upper {Γ : Type*} [Group Γ] [MulAction Γ V]
    (hf : ∀ u v : V, (suborbit Γ u v).Finite) {o y : V} {t : ℝ}
    (hy : Real.exp t ≤ modularRatio Γ o y) (F K : Finset (Sym2 V))
    [DecidablePred (· ∈ (upperGraph G (modularRatio Γ) y).edgeSet)] :
    Disjoint (lowerWindow (modularRatio Γ) o t F)
      (K.filter (· ∈ (upperGraph G (modularRatio Γ) y).edgeSet)) := by
  classical
  apply Finset.disjoint_left.mpr
  rintro ⟨a,b⟩ hL hU
  have hno := (Finset.mem_filter.mp hL).2
  obtain ⟨_, ha, hb⟩ := upper_adj.mp (Finset.mem_filter.mp hU).2
  have lift (z : V) (hz : 1 ≤ modularRatio Γ y z) : Real.exp t ≤ modularRatio Γ o z := by
    rw [← modularRatio_mul Γ hf o y z]
    exact hy.trans (le_mul_of_one_le_right ((Real.exp_pos _).le.trans hy) hz)
  exact hno (Set.mk_mem_sym2_iff.mpr ⟨lift a ha, lift b hb⟩)

end MathlibExt.Probability.PercolationLocality
