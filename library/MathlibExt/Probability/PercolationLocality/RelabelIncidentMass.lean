/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.IncidentMass
public import MathlibExt.Probability.PercolationLocality.TiltedSusceptibility

/-! # Relabelling the mass distributed by incident bonds -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory ProductBondPercolation SimpleGraph StatMech
open scoped NNReal ENNReal

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- **Relabelled cluster carrier.** Under a graph isomorphism $f$ and pullback of the bonds, the
finite root carrier is mapped onto the new carrier, including for an infinite cluster.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem mapped_carrier (e : G ≃g H) (ω : Sym2 W → Bool) (y : V) :
    (finiteCarrier G y (fun i => ω (i.map e))).map e.toEquiv.toEmbedding =
      finiteCarrier H (e y) ω := by
  classical
  let π (i : Sym2 V) := ω (i.map e)
  have hg : e '' gcluster G π y = gcluster H ω (e y) := by
    ext z
    obtain ⟨a, rfl⟩ := e.surjective z
    have h : a ∈ gcluster G π y ↔ e a ∈ gcluster H ω (e y) :=
      (SimpleGraph.Iso.reachable_iff (φ := openBondIso e ω)).symm
    exact ⟨fun ⟨z, hz, he⟩ => h.mp (e.injective he ▸ hz), fun hz => ⟨a, h.mpr hz, rfl⟩⟩
  ext z
  obtain ⟨a, rfl⟩ := e.surjective z
  change e.toEquiv a ∈ Finset.map e.toEquiv.toEmbedding _ ↔ _
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_finiteCarrier, mem_finiteCarrier]
  exact and_congr (hg ▸ Set.finite_image_iff e.injective.injOn).symm
    (SimpleGraph.Iso.reachable_iff (φ := openBondIso e ω)).symm

/-- **Relabelling the incident edge set.** The image of all bonds touching $K$ under a graph
isomorphism is the set of bonds touching the image of $K$.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem mapped_touching [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) (K : Finset V) :
    (touching G K).map e.toEquiv.toEmbedding.sym2Map =
      touching H (K.map e.toEquiv.toEmbedding) := by
  classical
  ext i
  induction i using Sym2.ind with | _ a b =>
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    change e.toEquiv.toEmbedding.sym2Map s(x, y) ∈ Finset.map _ _ ↔ _
    rw [Finset.mem_map', mem_touching, mem_touching]
    change G.Adj x y ∧ _ ↔ H.Adj (e x) (e y) ∧ _
    simp only [e.map_adj_iff, Sym2.mem_iff]
    constructor <;> rintro ⟨ha, z, hz, h⟩
    · exact ⟨ha, e z, Finset.mem_map_of_mem _ hz, h.imp (congrArg e) (congrArg e)⟩
    · obtain ⟨z', hz', rfl⟩ := Finset.mem_map.mp hz
      change e z' = e x ∨ e z' = e y at h
      exact ⟨ha, z', hz', h.imp (fun he => e.injective he) (fun he => e.injective he)⟩

/-- **Incident mass is equivariant.** If the finite-carrier weight is carried along by a graph
isomorphism $f$, pulling back the bonds preserves mass at the corresponding pair of vertices.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem incidentMass_iso [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H)
    (f : Finset V → ℝ≥0∞) (f' : Finset W → ℝ≥0∞) (hf : ∀ K, f' (K.map e.toEquiv.toEmbedding) = f K)
    (b : Bool → ℝ≥0∞) (ω : Sym2 W → Bool) (x y : V) :
    incidentMass H f' b ω (e x) (e y) = incidentMass G f b (fun i => ω (i.map e)) x y := by
  classical
  let K := finiteCarrier G y (fun i => ω (i.map e))
  have hc : finiteCarrier H (e y) ω = K.map e.toEquiv.toEmbedding := (mapped_carrier e ω y).symm
  dsimp only [incidentMass]
  rw [hc, hf, Finset.card_map, ← mapped_touching e]
  symm
  apply Finset.sum_equiv e.toEquiv
  · intro z; rw [G.mem_neighborFinset, H.mem_neighborFinset]; exact e.map_adj_iff.symm
  · intro z _
    have hm : s(e x, e z) ∈ (touching G K).map e.toEquiv.toEmbedding.sym2Map ↔
        s(x, z) ∈ touching G K :=
      Finset.mem_map' (a := s(x, z)) e.toEquiv.toEmbedding.sym2Map
    change b (ω s(e x, e z)) * (if s(x, z) ∈ touching G K then _ else _) =
      b (ω s(e x, e z)) * (if s(e x, e z) ∈ _ then _ else _)
    by_cases hh : s(x, z) ∈ touching G K
    · rw [ite_eq_left hh, ite_eq_left (hm.mpr hh)]
    · rw [ite_eq_right hh, ite_eq_right (mt hm.mp hh)]

/-- **Bernoulli relabelling for a nonnegative integral.** An equivalence of the bond coordinates
preserves the product law $\mathbb P_p$ and the integral of every measurable extended nonnegative
observable.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem bernoulli_relabel_lintegral {I J : Type*} (e : I ≃ J) (p : ℝ≥0) (hp : p ≤ 1)
    (f : (I → Bool) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, f (fun i => ω (e i)) ∂bernoulliProductMeasure p hp =
      ∫⁻ η, f η ∂bernoulliProductMeasure p hp := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : I => Bool) e.symm
  have h (ω : J → Bool) : E ω = fun i => ω (e i) := by
    funext i
    change Equiv.piCongrLeft (fun _ : I => Bool) e.symm ω i = _
    simpa only [Equiv.symm_apply_apply] using
      Equiv.piCongrLeft_apply_apply (fun _ : I => Bool) e.symm ω (e i)
  have he : (bernoulliProductMeasure (E := J) p hp).map E = bernoulliProductMeasure p hp :=
    Measure.infinitePi_map_piCongrLeft (fun _ : I => StatMech.bernoulliMeasure p hp) e.symm
  simp_rw [← h]
  rw [← lintegral_map hf E.measurable, he]

end MathlibExt.Probability.PercolationLocality
