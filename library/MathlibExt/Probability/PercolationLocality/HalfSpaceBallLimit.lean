/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.HalfSpaceBall
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-! # Exhaustion of half-space crossings by induced rooted balls -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ProductBondPercolation StatMech MeasureTheory Filter Topology
open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted
open scoped NNReal

variable {V : Type*} (G : SimpleGraph V) (D : V → V → ℝ) (o : V) (t : ℝ)

private def containedHit (r : ℕ) : Set (Sym2 V → Bool) :=
  {ω | ∃ y, Real.exp t ≤ D o y ∧ ∃ w : (openSubgraph (upperGraph G D o) ω).Walk o y,
    ∀ z ∈ w.support, G.dist o z ≤ r}

private theorem ambient_ball_hit [Countable V] (p : ℝ≥0) (hp : p ≤ 1) (r : ℕ) :
    (bernoulliProductMeasure p hp).real (containedHit G D o t r) = ballHalfProb G D o p hp t r := by
  classical
  let B := {z | G.dist o z ≤ r}
  let inc := Function.Embedding.subtype (fun z => G.dist o z ≤ r)
  let X := (⟨o, by simp⟩ : {z // G.dist o z ≤ r})
  let E := halfSpaceEvent (ball G o r) (fun x y => D x.val y.val) X t
  let π (ω : Sym2 V → Bool) (i : Sym2 B) := ω (inc.sym2Map i)
  have heq : containedHit G D o t r = π ⁻¹' E := by
    ext ω
    let H := openSubgraph (upperGraph G D o) ω
    have hgraph : openSubgraph (upperGraph (ball G o r) (fun x y => D x.val y.val) X) (π ω) =
        H.induce B := by
      ext x y
      change (openSubgraph _ _).Adj x y ↔ (openSubgraph (upperGraph G D o) ω).Adj x.val y.val
      rw [open_upper_adj, open_upper_adj]
      rfl
    constructor
    · rintro ⟨y, hy, w, hs⟩
      refine ⟨⟨y, hs y w.end_mem_support⟩, hy, ?_⟩
      change (openSubgraph _ _).Reachable _ _
      rw [hgraph]; exact ⟨w.induce B hs⟩
    · rintro ⟨y, hy, hw⟩
      change (openSubgraph _ _).Reachable _ _ at hw
      rw [hgraph] at hw
      obtain ⟨w⟩ := hw
      let i := (SimpleGraph.Embedding.induce (G := H) B).toHom
      refine ⟨y.val, hy, w.map i, fun z hz => ?_⟩
      have hsup := SimpleGraph.Walk.support_map i w
      have hz' : z ∈ w.support.map i := hsup ▸ hz
      obtain ⟨z', _, rfl⟩ := List.mem_map.mp hz'
      exact z'.property
  have hm : Measurable π := Measurable.of_eval (fun _ => measurable_pi_apply _)
  have hE : MeasurableSet E := measurableSet_halfSpaceEvent _ _ _ _
  change _ = (bernoulliProductMeasure (E := Sym2 B) p hp).real E
  rw [heq, Measure.real, Measure.real, ← bernoulli_precomp_map inc.sym2Map p hp]
  exact congrArg ENNReal.toReal (Measure.map_apply (μ := bernoulliProductMeasure p hp) hm hE).symm

/-- **Limit of the ball crossing probabilities.** On a countable graph $G$ the upper half-space
crossing probability is the limit of the probabilities in its induced rooted balls: every
witnessing walk has finite support. For connected graphs the balls are metric closed balls.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem tendsto_ballHalfProb [Countable V] (p : ℝ≥0) (hp : p ≤ 1) :
    Tendsto (ballHalfProb G D o p hp t) atTop (𝓝 (halfSpaceProb G D o p hp t)) := by
  classical
  let M := containedHit G D o t
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  have hM : Monotone M := by
    rintro i j hij ω ⟨y, hy, w, hw⟩
    exact ⟨y, hy, w, fun z hz => (hw z hz).trans hij⟩
  have hu : (⋃ r, M r) = halfSpaceEvent G D o t := by
    ext ω
    constructor
    · intro h; obtain ⟨r, y, hy, w, _⟩ := Set.mem_iUnion.mp h; exact ⟨y, hy, ⟨w⟩⟩
    · rintro ⟨y, hy, ⟨w⟩⟩
      exact Set.mem_iUnion.mpr ⟨w.support.toFinset.sup (G.dist o), y, hy, w,
        fun z hz => Finset.le_sup (List.mem_toFinset.mpr hz)⟩
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hM
  rw [hu] at ht
  have hfun : (fun r => μ.real (M r)) = ballHalfProb G D o p hp t :=
    funext (ambient_ball_hit G D o t p hp)
  rw [← hfun]
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht

end MathlibExt.Probability.PercolationLocality
