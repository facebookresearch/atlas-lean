/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ShiftHalfSpace
public import MathlibExt.Probability.PercolationLocality.EmbeddedWindow

/-! # Comparing half-space hitting probabilities in finite balls and ambient graphs -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open StatMech MeasureTheory ProductBondPercolation Filter Topology
open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted
open scoped NNReal

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- **The half-space event is measurable.** On a countable graph $G$ the unrestricted upper
half-space crossing is a countable union of finite-coordinate events.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem measurableSet_halfSpaceEvent [Countable V] (G : SimpleGraph V) (D : V → V → ℝ)
    (o : V) (t : ℝ) : MeasurableSet (halfSpaceEvent G D o t) := by
  classical
  have h : halfSpaceEvent G D o t = ⋃ F, halfSpaceWindow G D o t F := by
    ext ω
    simp only [halfSpaceWindow, halfSpaceEvent, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, hw⟩
      have hh := Set.ext_iff.mp (iUnion_windowConnection (upperGraph G D o) o y) ω
      obtain ⟨F, hF⟩ := Set.mem_iUnion.mp (hh.mpr hw)
      exact ⟨F, y, hy, hF⟩
    · rintro ⟨F, y, hy, hw⟩; exact ⟨y, hy, hw.mono inf_le_left⟩
  rw [h]
  exact MeasurableSet.iUnion fun F => Percolation.measurableSet_of_dependsOn
    (ih_indicator_dependsOn_of_event (halfSpaceWindow_properties G D o t F).2)

/-- **Open upper half-space edges.** Two vertices are joined by an open upper edge exactly when
they are adjacent, both weights are at least $1$, and the corresponding bond is open.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem open_upper_adj {D : V → V → ℝ} {o x y : V} {ω : Sym2 V → Bool} :
    (openSubgraph (upperGraph G D o) ω).Adj x y ↔
      G.Adj x y ∧ 1 ≤ D o x ∧ 1 ≤ D o y ∧ ω s(x,y) = true := by
  simp only [openSubgraph, SimpleGraph.inf_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq,
    upper_adj]
  exact ⟨fun ⟨⟨hw, _⟩, hg, hx, hy⟩ => ⟨hg, hx, hy, hw⟩,
    fun ⟨hg, hx, hy, hw⟩ => ⟨⟨hw, hg.ne⟩, hg, hx, hy⟩⟩

private theorem map_hit {D : V → V → ℝ} {D' : W → W → ℝ} (f : G ↪g H) (o : V)
    (hD : ∀ z, D' (f o) (f z) = D o z) (t : ℝ) :
    (fun (ω : Sym2 W → Bool) i => ω (f.toEmbedding.sym2Map i)) ⁻¹' halfSpaceEvent G D o t ⊆
      halfSpaceEvent H D' (f o) t := by
  rintro ω ⟨y, hy, hw⟩
  let e : openSubgraph (upperGraph G D o) (fun i => ω (f.toEmbedding.sym2Map i)) →g
      openSubgraph (upperGraph H D' (f o)) ω := ⟨f, by
    intro x z h
    obtain ⟨hA, hx, hz, hb⟩ := open_upper_adj.mp h
    exact open_upper_adj.mpr ⟨f.map_rel_iff.mpr hA, (hD x).symm ▸ hx, (hD z).symm ▸ hz, hb⟩⟩
  exact ⟨f y, (hD y).symm ▸ hy, hw.map e⟩

/-- **Half-space probability under embedding.** An induced graph embedding that preserves weights
from the root $o$ cannot decrease the crossing probability into the target graph.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem halfSpaceProb_embed [Countable V] {D : V → V → ℝ} {D' : W → W → ℝ} (f : G ↪g H)
    (o : V) (hD : ∀ z, D' (f o) (f z) = D o z) (p : ℝ≥0) (hp : p ≤ 1) (t : ℝ) :
    halfSpaceProb G D o p hp t ≤ halfSpaceProb H D' (f o) p hp t := by
  let μ := bernoulliProductMeasure (E := Sym2 W) p hp
  let π := fun (ω : Sym2 W → Bool) i => ω (f.toEmbedding.sym2Map i)
  have hm : Measurable π := Measurable.of_eval (fun i => measurable_pi_apply _)
  change (bernoulliProductMeasure (E := Sym2 V) p hp).real _ ≤ _
  rw [Measure.real, ← bernoulli_precomp_map f.toEmbedding.sym2Map p hp, Measure.map_apply hm
    (measurableSet_halfSpaceEvent G D o t)]
  exact measureReal_mono (μ := μ) (map_hit f o hD t) (measure_ne_top μ _)

/-- **Ball half-space probability.** Test the same weight threshold using only vertices and
bonds of the radius-$r$ induced ball. The root weights are inherited from the ambient graph.

Source: Local definition for the half-space crossing argument; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def ballHalfProb (G : SimpleGraph V) (D : V → V → ℝ) (o : V)
    (p : ℝ≥0) (hp : p ≤ 1) (t : ℝ) (r : ℕ) : ℝ :=
  halfSpaceProb (ball G o r) (fun x y => D x.val y.val) ⟨o, by simp⟩ p hp t

/-- **A ball crossing is a global crossing.** For every countable graph the half-space test in
the ball $B(o,r)$ is bounded above by its ambient crossing probability.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem ballHalfProb_le [Countable V] (G : SimpleGraph V) (D : V → V → ℝ) (o : V)
    (p : ℝ≥0) (hp : p ≤ 1) (t : ℝ) (r : ℕ) :
    ballHalfProb G D o p hp t r ≤ halfSpaceProb G D o p hp t :=
  halfSpaceProb_embed (G := ball G o r) (H := G) (D := fun x y => D x.val y.val) (D' := D)
    (SimpleGraph.Embedding.induce {x | G.dist o x ≤ r}) ⟨o, by simp⟩ (fun _ => rfl) p hp t

end MathlibExt.Probability.PercolationLocality
