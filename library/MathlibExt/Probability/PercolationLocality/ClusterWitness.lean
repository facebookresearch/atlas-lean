/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ConnectionWindows
public import MathlibExt.Probability.Percolation.SurfaceReassembly

/-! # Positive association for cluster events witnessed by finite sets of vertices -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory Filter StatMech ProductBondPercolation Topology
open scoped NNReal

variable {V : Type*} (G : SimpleGraph V)

/-- **Finite cluster witness.** The root's open component contains all vertices of a finite
set meeting the fixed criterion $P$. No monotonicity of $P$ itself is needed.

Source: Local definition for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def clusterWitness (u : V) (P : Finset V → Prop) : Set (Sym2 V → Bool) :=
  {ω | ∃ K : Finset V, P K ∧ ∀ z ∈ K, z ∈ gcluster G ω u}

private def win (F : Finset (Sym2 V)) (u : V) (P : Finset V → Prop) : Set (Sym2 V → Bool) :=
  {ω | ∃ K : Finset V, P K ∧ ∀ z ∈ K, ω ∈ windowConnection G F u z}

private theorem dep (F : Finset (Sym2 V)) (u : V) (P : Finset V → Prop) :
    StatMech.DependsOn (win G F u P) (F : Set (Sym2 V)) := fun ω η h => exists_congr fun _ =>
  and_congr_right fun _ => forall_congr' fun z => forall_congr' fun _ =>
    windowConnection_dependsOn G F u z ω η h

private theorem inc (F : Finset (Sym2 V)) (u : V) (P : Finset V → Prop) :
    IsIncreasing (win G F u P) := by
  rintro ω η h ⟨K, hk, hz⟩
  exact ⟨K, hk, fun z hK => windowConnection_increasing G F u z h (hz z hK)⟩

private theorem sub (F : Finset (Sym2 V)) (u : V) (P : Finset V → Prop) :
    win G F u P ⊆ clusterWitness G u P := by
  rintro ω ⟨K, hk, hw⟩; exact ⟨K, hk, fun z hz => (hw z hz).mono inf_le_left⟩

private theorem union_win (u : V) (P : Finset V → Prop) :
    (⋃ F, win G F u P) = clusterWitness G u P := by
  classical
  apply Set.Subset.antisymm (Set.iUnion_subset fun F => sub G F u P)
  rintro ω ⟨K, hk, hw⟩
  have findW (z : V) (hz : z ∈ K) : ∃ F, ω ∈ windowConnection G F u z := by
    apply Set.mem_iUnion.mp; rw [iUnion_windowConnection]; exact hw z hz
  let F (z : V) := if hz : z ∈ K then (findW z hz).choose else ∅
  refine Set.mem_iUnion.mpr ⟨K.biUnion F, K, hk, fun z hz => ?_⟩
  apply windowConnection_mono G u z (Finset.subset_biUnion_of_mem F hz)
  simpa only [F, dite_eq_left hz] using (findW z hz).choose_spec

/-- **Measurable finite-witness event.** On a countable graph $G$ existence of a finite witness
in a root cluster is measurable, regardless of the criterion on its vertex set.

Source: Local proof for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem measurable_clusterWitness [Countable V] (u : V) (P : Finset V → Prop) :
    MeasurableSet (clusterWitness G u P) := by
  classical
  rw [← union_win]
  exact MeasurableSet.iUnion fun F => Percolation.measurableSet_of_dependsOn
    (ih_indicator_dependsOn_of_event (dep G F u P))

private theorem lim_win [Countable V] (p : ℝ≥0) (hp : p ≤ 1) (z : V) (R : Finset V → Prop) :
    let μ := bernoulliProductMeasure (E := Sym2 V) p hp
    Tendsto (fun F => μ.real (win G F z R)) atTop (𝓝 (μ.real (clusterWitness G z R))) := by
  have mo : Monotone (fun F => win G F z R) := by
    rintro F F' h ω ⟨K, hk, hw⟩
    exact ⟨K, hk, fun v hv => windowConnection_mono G _ v h (hw v hv)⟩
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  have hh := tendsto_measure_iUnion_atTop (μ := μ) mo
  rw [union_win] at hh
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hh

/-- **Positive correlation of finite witnesses.** In countable Bernoulli bond percolation, the
events at roots $x,y$ of containing finite witnesses are positively correlated, also for
different witness criteria and for roots in distinct components.

Source: Local proof for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem clusterWitness_harris [Countable V] (p : ℝ≥0) (hp : p ≤ 1) (x y : V)
    (P Q : Finset V → Prop) : let μ := bernoulliProductMeasure (E := Sym2 V) p hp
    μ.real (clusterWitness G x P) * μ.real (clusterWitness G y Q) ≤
      μ.real (clusterWitness G x P ∩ clusterWitness G y Q) := by
  classical
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  have lim (z : V) (R : Finset V → Prop) : Tendsto (fun F => μ.real (win G F z R)) atTop
      (𝓝 (μ.real (clusterWitness G z R))) := by
    have mo : Monotone (fun F => win G F z R) := by
      rintro F F' h ω ⟨K, hk, hw⟩
      exact ⟨K, hk, fun z hz => windowConnection_mono G _ z h (hw z hz)⟩
    have hh := tendsto_measure_iUnion_atTop (μ := μ) mo
    rw [union_win] at hh
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hh
  apply le_of_tendsto ((lim x P).mul (lim y Q)) (Eventually.of_forall ?_)
  intro F
  exact (ih_harris_of_finite_dependsOn hp F (dep G F x P) (dep G F y Q)
    (inc G F x P) (inc G F y Q)).trans (measureReal_mono (μ := μ)
      (Set.inter_subset_inter (sub G F x P) (sub G F y Q)) (measure_ne_top μ _))

/-- **Positive association for three finite-witness events.** For three specified roots $x,y,z$
and possibly different finite-witness criteria, simultaneous occurrence has probability at least
the product of the three probabilities. No separation of the three clusters is assumed.

Source: Local proof for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem clusterWitness_harris_three [Countable V] (p : ℝ≥0) (hp : p ≤ 1) (x y z : V)
    (P Q R : Finset V → Prop) : let μ := bernoulliProductMeasure (E := Sym2 V) p hp
    μ.real (clusterWitness G x P) * μ.real (clusterWitness G y Q) * μ.real (clusterWitness G z R) ≤
      μ.real ((clusterWitness G x P ∩ clusterWitness G y Q) ∩ clusterWitness G z R) := by
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  apply le_of_tendsto (((lim_win G p hp x P).mul (lim_win G p hp y Q)).mul (lim_win G p hp z R))
  apply Eventually.of_forall
  intro F
  have hxy := ih_harris_of_finite_dependsOn hp F (dep G F x P) (dep G F y Q)
    (inc G F x P) (inc G F y Q)
  have hxyz := ih_harris_of_finite_dependsOn hp F (ih_dependsOn_inter (dep G F x P) (dep G F y Q))
    (dep G F z R) (fun _ _ h ⟨hx,hy⟩ => ⟨inc G F x P h hx, inc G F y Q h hy⟩) (inc G F z R)
  exact ((mul_le_mul_of_nonneg_right hxy measureReal_nonneg).trans hxyz).trans
    (measureReal_mono (μ := μ) (Set.inter_subset_inter
      (Set.inter_subset_inter (sub G F x P) (sub G F y Q)) (sub G F z R)) (measure_ne_top μ _))

end MathlibExt.Probability.PercolationLocality
