/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.Sprinkling
public import MathlibExt.Probability.PercolationLocality.ModularRatio
public import MathlibExt.Probability.PercolationLocality.TwoPoint
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Half-space connections and their change under sprinkling -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph StatMech MeasureTheory Filter Topology
open scoped NNReal

variable {V : Type*} (G : SimpleGraph V) (D : V → V → ℝ) (o : V)

/-- **Upper half-space graph.** For a weight function $D$ and root $o$, retain just the edges
with both endpoints $x$ satisfying $D(o,x)\ge1$. Vertices outside this set are isolated.

Source: Local definition for the half-space crossing argument; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def upperGraph : SimpleGraph V := G ⊓ fromEdgeSet ({v | 1 ≤ D o v} : Set V).sym2

/-- **Half-space crossing.** A bond configuration has an open path from $o$ to a vertex with
weight at least $\exp(t)$, using only edges in the upper half-space graph. For positive
heights and modular weights such a crossing has positive length.

Source: Local definition for the half-space crossing argument; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def halfSpaceEvent (t : ℝ) : Set (Sym2 V → Bool) :=
  {ω | ∃ y, Real.exp t ≤ D o y ∧ y ∈ ProductBondPercolation.gcluster (upperGraph G D o) ω o}

/-- **Half-space hitting probability.** The probability of an upper half-space crossing to
height at least $t$ under independent Bernoulli bond percolation of density $p$.

Source: Local definition for the half-space crossing argument; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def halfSpaceProb (p : ℝ≥0) (hp : p ≤ 1) (t : ℝ) : ℝ :=
  (bernoulliProductMeasure p hp).real (halfSpaceEvent G D o t)

/-- **Finite-window half-space test.** Test for a crossing to height $t$ using open bonds in
a specified finite set of unordered vertex pairs.

Source: Local definition for the half-space crossing argument; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def halfSpaceWindow (t : ℝ) (F : Finset (Sym2 V)) : Set (Sym2 V → Bool) :=
  ⋃ y : V, ⋃ (_ : Real.exp t ≤ D o y), windowConnection (upperGraph G D o) F o y

/-- **Finite determination of a window crossing.** The finite-window half-space test is
increasing and depends only on bonds in the window $F$.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem halfSpaceWindow_properties (t : ℝ) (F : Finset (Sym2 V)) :
    IsIncreasing (halfSpaceWindow G D o t F) ∧
      StatMech.DependsOn (halfSpaceWindow G D o t F) (F : Set (Sym2 V)) := by
  constructor
  · intro ω η h hω
    obtain ⟨y, hy, hw⟩ := Set.mem_iUnion₂.mp hω
    exact Set.mem_iUnion₂.mpr ⟨y, hy, windowConnection_increasing _ _ _ _ h hw⟩
  · exact ih_dependsOn_iUnion (fun y => ih_dependsOn_iUnion
      (fun _ => windowConnection_dependsOn (upperGraph G D o) F o y))

/-- **Window exhaustion for a half-space crossing.** On a countable graph $G$, probabilities of
finite-window half-space crossings converge to the unrestricted probability as windows exhaust
all bonds under inclusion.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem tendsto_halfSpaceWindow [Countable V] (p : ℝ≥0) (hp : p ≤ 1) (t : ℝ) :
    Tendsto (fun F => (bernoulliProductMeasure p hp).real (halfSpaceWindow G D o t F)) atTop
      (𝓝 (halfSpaceProb G D o p hp t)) := by
  have hmono : Monotone (halfSpaceWindow G D o t) := by
    intro F F' h ω hω
    obtain ⟨y, hy, hw⟩ := Set.mem_iUnion₂.mp hω
    exact Set.mem_iUnion₂.mpr ⟨y, hy, windowConnection_mono _ o y h hw⟩
  have hu : (⋃ F, halfSpaceWindow G D o t F) = halfSpaceEvent G D o t := by
    ext ω
    simp only [halfSpaceWindow, halfSpaceEvent, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨F, y, hy, hw⟩; exact ⟨y, hy, hw.mono inf_le_left⟩
    · rintro ⟨y, hy, hw⟩
      change ω ∈ {ω | y ∈ ProductBondPercolation.gcluster (upperGraph G D o) ω o} at hw
      rw [← iUnion_windowConnection] at hw
      obtain ⟨F, hF⟩ := Set.mem_iUnion.mp hw
      exact ⟨F, y, hy, hF⟩
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hu] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht

/-- **Sprinkling for a half-space crossing.** On a countable graph, the probability of an
upper half-space crossing at density $p^\theta$ is at most the $\theta$-th power of the
probability of that crossing at density $p$, for $0\le p\le1$ and real $\theta\ge1$.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem halfSpace_sprinkling [Countable V] (p : ℝ≥0) (hp : p ≤ 1) {θ : ℝ} (hθ : 1 ≤ θ) (t : ℝ) :
    halfSpaceProb G D o (p ^ θ) (NNReal.rpow_le_one hp (by linarith)) t ≤
      halfSpaceProb G D o p hp t ^ θ := by
  apply le_of_tendsto_of_tendsto (tendsto_halfSpaceWindow G D o _ _ t)
    ((Real.continuous_rpow_const (by linarith : 0 ≤ θ)).continuousAt.tendsto.comp
      (tendsto_halfSpaceWindow G D o p hp t))
  apply Eventually.of_forall
  intro F
  obtain ⟨hA, hdep⟩ := halfSpaceWindow_properties G D o t F
  exact cylinder_sprinkling hA hdep p hp hθ

attribute [inherit_doc halfSpaceEvent] halfSpaceEvent.eq_1
attribute [inherit_doc halfSpaceWindow] halfSpaceWindow.eq_1
attribute [inherit_doc upperGraph] upperGraph.eq_1

end MathlibExt.Probability.PercolationLocality
