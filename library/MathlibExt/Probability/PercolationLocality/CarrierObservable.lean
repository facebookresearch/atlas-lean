/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ClusterStops
public import MathlibExt.Probability.PercolationLocality.CriticalTwoPoint

/-! # Measurability of finite cluster carriers and their statistics -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech SimpleGraph ProductBondPercolation

variable {V : Type*} [Countable V] (G : SimpleGraph V)

/-- **Measurable vertex connectivity.** On a countable graph the event of an open walk between
two fixed vertices $x,y$ is measurable.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem measurable_connected (u v : V) : MeasurableSet {ω | v ∈ gcluster G ω u} := by
  rw [← iUnion_windowConnection]
  exact MeasurableSet.iUnion fun F => Percolation.measurableSet_of_dependsOn
    (ih_indicator_dependsOn_of_event (windowConnection_dependsOn G F u v))

/-- **Measurability of the finite carrier.** The event that the root's finite carrier is a
prescribed finite set $K$ is measurable. The empty carrier represents an infinite cluster.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem measurable_carrier_eq (u : V) (K : Finset V) :
    MeasurableSet {ω | finiteCarrier G u ω = K} := by
  classical
  have hcl (L : Finset V) : MeasurableSet {ω | gcluster G ω u = (L : Set V)} := by
    have h : {ω | gcluster G ω u = (L : Set V)} = ⋂ x : V,
        if x ∈ L then {ω | x ∈ gcluster G ω u} else {ω | x ∈ gcluster G ω u}ᶜ := by
      ext ω
      rw [Set.mem_iInter, Set.mem_ofPred_eq, Set.ext_iff]
      exact forall_congr' fun x => by by_cases hx : x ∈ L <;> simp [hx]
    rw [h]
    apply MeasurableSet.iInter
    intro x
    by_cases hx : x ∈ L <;> simp only [hx, ite_true, ite_false]
    · exact measurable_connected G u x
    · exact (measurable_connected G u x).compl
  have hfin : MeasurableSet {ω | (gcluster G ω u).Finite} := by
    have h : {ω | (gcluster G ω u).Finite} =
        ⋃ L : Finset V, {ω | gcluster G ω u = (L : Set V)} := by
      ext ω
      exact ⟨fun hf => Set.mem_iUnion.mpr ⟨hf.toFinset, hf.coe_toFinset.symm⟩, fun hh => by
        obtain ⟨L, hL⟩ := Set.mem_iUnion.mp hh
        change (gcluster G ω u).Finite
        rw [show gcluster G ω u = (L : Set V) from hL]; exact L.finite_toSet⟩
    rw [h]; exact MeasurableSet.iUnion hcl
  have he (ω : Sym2 V → Bool) (hf : (gcluster G ω u).Finite) :
      (finiteCarrier G u ω : Set V) = gcluster G ω u := by
    rw [show finiteCarrier G u ω = hf.toFinset from dite_eq_left hf]; exact hf.coe_toFinset
  by_cases hK : K = ∅
  · subst K
    have h : {ω | finiteCarrier G u ω = ∅} = {ω | (gcluster G ω u).Finite}ᶜ := by
      ext ω
      constructor
      · intro h0 hf
        have hu := (he ω hf).symm ▸ self_mem_gcluster G ω u
        exact Finset.notMem_empty _ ((show finiteCarrier G u ω = ∅ from h0) ▸ hu)
      · intro hn; exact dite_eq_right hn
    rw [h]; exact hfin.compl
  · have h : {ω | finiteCarrier G u ω = K} = {ω | gcluster G ω u = (K : Set V)} := by
      ext ω
      constructor
      · intro hh
        by_cases hf : (gcluster G ω u).Finite
        · exact (he ω hf).symm.trans (congrArg (fun L : Finset V => (L : Set V)) hh)
        · exact (hK (hh.symm.trans (dite_eq_right hf))).elim
      · intro hh
        exact Finset.coe_inj.mp ((he ω (hh ▸ K.finite_toSet)).trans hh)
    rw [h]; exact hcl K

/-- **Carrier-dependent observables.** If each statistic for a fixed finite carrier $K$ is
measurable as a function of the bonds, evaluating it on the random finite carrier is measurable.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem measurable_on_carrier {B : Type*} [MeasurableSpace B] (u : V)
    (f : Finset V → (Sym2 V → Bool) → B) (hf : ∀ K, Measurable (f K)) :
    Measurable fun ω => f (finiteCarrier G u ω) ω := by
  intro T hT
  have h : (fun ω => f (finiteCarrier G u ω) ω) ⁻¹' T =
      ⋃ K : Finset V, {ω | finiteCarrier G u ω = K} ∩ f K ⁻¹' T := by
    ext ω
    exact ⟨fun hω => Set.mem_iUnion.mpr ⟨_, rfl, hω⟩, fun hω => by
      obtain ⟨K, hK, hh⟩ := Set.mem_iUnion.mp hω
      change f (finiteCarrier G u ω) ω ∈ T
      rw [show finiteCarrier G u ω = K from hK]; exact hh⟩
  rw [h]; exact MeasurableSet.iUnion fun K => (measurable_carrier_eq G u K).inter (hf K hT)

end MathlibExt.Probability.PercolationLocality
