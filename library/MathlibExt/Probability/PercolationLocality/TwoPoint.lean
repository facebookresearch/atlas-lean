/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ConnectionWindows
import Mathlib.MeasureTheory.Measure.Continuity

/-! # The two-point connectivity inequality on countable graphs -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ProductBondPercolation MeasureTheory Filter Topology
open scoped NNReal

variable {V : Type*} (G : SimpleGraph V) (p : ℝ≥0) (hp : p ≤ 1)

/-- **Two-point connection probability.** For independent Bernoulli bond percolation with
parameter $0\le p\le1$, this is the real-valued mass of configurations on which $y$ lies in
the open cluster of $x$.

Source: Local definition for the two-point estimate on growing graphs; see [T. Hutchcroft,
*Locality of the critical probability for transitive graphs of exponential growth* (§1, equation
(1.3))][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def twoPoint (x y : V) : ℝ :=
  (gbernoulliLaw (V := V) (p : ℝ) p.2 hp).real {ω | y ∈ gcluster G ω x}

/-- **Exhaustion in probability.** On a countable graph $G$ the finite-window connection
probabilities converge to the two-point function as the edge windows exhaust all bonds, ordered
by inclusion.

Source: Local proof for the two-point estimate on growing graphs; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth* (§1, equation
(1.3))][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem tendsto_window [Countable V] (x y : V) :
    Tendsto (fun F => (StatMech.bernoulliProductMeasure (E := Sym2 V) p hp).real
      (windowConnection G F x y)) atTop (𝓝 (twoPoint G p hp x y)) := by
  let μ := StatMech.bernoulliProductMeasure (E := Sym2 V) p hp
  have ht := tendsto_measure_iUnion_atTop (μ := μ) (windowConnection_mono G x y)
  rw [iUnion_windowConnection] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht

/-- **Multiplicative triangle inequality for connectivity.** On a countable graph with
independent Bernoulli bonds, the two-point function satisfies
$\tau(x,y)\tau(y,z)\le\tau(x,z)$.

Source: Local proof for the two-point estimate on growing graphs; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth* (§1, equation
(1.3))][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem twoPoint_mul_le [Countable V] (x y z : V) :
    twoPoint G p hp x y * twoPoint G p hp y z ≤ twoPoint G p hp x z := by
  classical
  let μ := StatMech.bernoulliProductMeasure (E := Sym2 V) p hp
  apply le_of_tendsto ((tendsto_window G p hp x y).mul (tendsto_window G p hp y z))
  apply Eventually.of_forall
  intro F
  have hh := StatMech.ih_harris_of_finite_dependsOn hp F (windowConnection_dependsOn G F x y)
    (windowConnection_dependsOn G F y z) (windowConnection_increasing G F x y)
    (windowConnection_increasing G F y z)
  refine hh.trans (measureReal_mono (μ := μ) (s₂ := {ω | z ∈ gcluster G ω x}) ?_
    (measure_ne_top μ _))
  rintro ω ⟨h₁, h₂⟩
  exact (h₁.mono inf_le_left).trans (h₂.mono inf_le_left)

attribute [inherit_doc twoPoint] twoPoint.eq_1

end MathlibExt.Probability.PercolationLocality
