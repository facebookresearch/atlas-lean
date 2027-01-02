/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.EndpointShares
public import MathlibExt.Probability.PercolationLocality.IncidentSums
public import MathlibExt.Probability.PercolationLocality.MergeHit

/-! # Outgoing and incoming sums of incident ghost weights -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ProductBondPercolation SimpleGraph StatMech MeasureTheory
open scoped ENNReal

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- **Incident mass sent to a vertex.** Let $K$ be the receiving vertex's finite carrier.
For every bond at the sending vertex that touches $K$, send its color weight times $f(K)/|K|$.
An infinite receiving cluster gets zero mass.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def incidentMass (f : Finset V → ℝ≥0∞) (b : Bool → ℝ≥0∞) (ω : Sym2 V → Bool)
    (x y : V) : ℝ≥0∞ := by
  classical
  let K := finiteCarrier G y ω
  exact ∑ z ∈ G.neighborFinset x, b (ω s(x, z)) *
    (if s(x, z) ∈ touching G K then f K / K.card else 0)

variable {G} in
omit [G.LocallyFinite] in
private theorem symmetric_carriers {ω : Sym2 V → Bool} {x y : V} :
    x ∈ finiteCarrier G y ω ↔ y ∈ finiteCarrier G x ω := by
  have imp (u v : V) (hu : u ∈ finiteCarrier G v ω) : v ∈ finiteCarrier G u ω := by
    have hv := mem_finiteCarrier.mp hu
    rw [← carrier_eq_of_connected G ω hv.2]
    exact mem_finiteCarrier.mpr ⟨hv.1, self_mem_gcluster G ω v⟩
  exact ⟨imp x y, imp y x⟩

/-- **Row sum.** The sent mass counts each adjacent bond $e$ with its color weight and the total
weight of its incident finite clusters, counting a shared cluster only once.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem incidentMass_row (f : Finset V → ℝ≥0∞) (he : f ∅ = 0)
    (b : Bool → ℝ≥0∞) (ω : Sym2 V → Bool) (o : V) [DecidablePred (· ∈ gcluster G ω o)] :
    ∑' y, incidentMass G f b ω o y = ∑ z ∈ G.neighborFinset o, b (ω s(o, z)) *
      (f (finiteCarrier G o ω) + if z ∈ gcluster G ω o then 0 else f (finiteCarrier G z ω)) := by
  classical
  let C x := finiteCarrier G x ω
  unfold incidentMass
  rw [tsum_finset_weights]
  apply Finset.sum_congr rfl
  intro z hz
  rw [ENNReal.tsum_mul_left]
  apply congrArg (_ * ·)
  refine Eq.trans (tsum_congr fun y => ?_) (endpoint_share_sum G ω o z f he)
  have hmem : s(o, z) ∈ touching G (C y) ↔ y ∈ (C o : Set V) ∪ (C z : Set V) := by
    rw [mem_touching]
    have hG : s(o, z) ∈ G.edgeSet := (G.mem_neighborFinset o z).mp hz
    simp only [hG, true_and, Sym2.mem_iff, Set.mem_union, Finset.mem_coe]
    exact ⟨fun ⟨x, hx, h⟩ => h.elim
      (fun h => Or.inl ((symmetric_carriers (G := G) (ω := ω)).mp (h ▸ hx)))
      (fun h => Or.inr ((symmetric_carriers (G := G) (ω := ω)).mp (h ▸ hx))), fun h => h.elim
        (fun ho => ⟨o, (symmetric_carriers (G := G) (ω := ω)).mpr ho, Or.inl rfl⟩)
        (fun hz' => ⟨z, (symmetric_carriers (G := G) (ω := ω)).mpr hz', Or.inr rfl⟩)⟩
  change (if s(o, z) ∈ touching G (C y) then f (C y) / (C y).card else 0) = _
  simp only [Set.indicator_apply, hmem]
  dsimp only [C]

/-- **Column sum.** The mass received at $o$ equals twice the sum of color weights on the
bonds touching its carrier, times the vertex's share of that carrier's weight.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem incidentMass_col (f : Finset V → ℝ≥0∞) (b : Bool → ℝ≥0∞) (ω : Sym2 V → Bool) (o : V) :
    let K := finiteCarrier G o ω
    ∑' x, incidentMass G f b ω x o = (2 * ∑ e ∈ touching G K, b (ω e)) * (f K / K.card) := by
  classical
  let K := finiteCarrier G o ω
  let q := f K / K.card
  let T := touching G K
  have hd (x : V) : incidentMass G f b ω x o =
      (∑ y ∈ G.neighborFinset x, if s(x, y) ∈ T then b (ω s(x, y)) else 0) * q := by
    rw [Finset.sum_mul]
    unfold incidentMass
    exact Finset.sum_congr rfl fun y _ => by by_cases h : s(x, y) ∈ T <;> simp [T, K, q] at h ⊢
  rw [show (fun x => incidentMass G f b ω x o) = _ from funext hd, ENNReal.tsum_mul_right,
    sum_all_incident G T (fun e he => (mem_touching.mp he).1) (fun e => b (ω e))]

/-- **Measurability of the transported mass.** On a countable graph $G$, each pair of vertices'
incident mass is a measurable function of the open bonds.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem measurable_incidentMass [Countable V] (f : Finset V → ℝ≥0∞) (b : Bool → ℝ≥0∞) (x y : V) :
    Measurable (fun ω => incidentMass G f b ω x y) := by
  classical
  apply measurable_on_carrier G y (fun K ω => ∑ z ∈ G.neighborFinset x, b (ω s(x, z)) *
    (if s(x, z) ∈ touching G K then f K / K.card else 0))
  intro K
  exact Finset.measurable_fun_sum _ fun z _ =>
    (Measurable.of_discrete.comp (measurable_pi_apply _)).mul measurable_const

end MathlibExt.Probability.PercolationLocality
