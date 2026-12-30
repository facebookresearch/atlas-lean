/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.WeightedEncounter
public import MathlibExt.Probability.PercolationLocality.CarrierObservable

/-! # Observing a three-branch high encounter in the bond configuration -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph ProductBondPercolation

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

variable {G} in
/-- **Three-vertex test for a high encounter.** The set of high terminals may be replaced by
three witnesses $x,y,z$, each connected to the center before the patch is deleted but no two
joined afterwards.

Source: Local proof for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem highEncounter_iff {J : SimpleGraph V} {D : V → V → ℝ} {r : ℕ} {a : ℝ} {x : V} :
    HighEncounter G J D r a x ↔ let B := (closedWalkBall G x r : Set V)
      let P z := J.Reachable x z ∧ a ≤ D x z ∧ z ∉ B
      let R := (withinGraph J Bᶜ).Reachable
      ConnectedPatch J B x ∧ ∃ u v w, P u ∧ P v ∧ P w ∧ ¬R u v ∧ ¬R v w ∧ ¬R u w := by
  classical
  constructor
  · rintro ⟨hp, T, hT, u, hu, v, hv, w, hw, h₁, h₂, h₃, hrest⟩
    exact ⟨hp, u, v, w, ⟨(hT u hu).1,(hT u hu).2,h₁⟩,
      ⟨(hT v hv).1,(hT v hv).2,h₂⟩, ⟨(hT w hw).1,(hT w hw).2,h₃⟩, hrest⟩
  · rintro ⟨hp,u,v,w,hu,hv,hw,hrest⟩
    refine ⟨hp, {u,v,w}, ?_, u, by simp, v, by simp, w, by simp, hu.2.2, hv.2.2, hw.2.2, hrest⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨hu.1,hu.2.1⟩
    · exact ⟨hv.1,hv.2.1⟩
    · exact ⟨hw.1,hw.2.1⟩

private theorem meas_exists {Ω I : Type*} [MeasurableSpace Ω] [Countable I] {P : I → Ω → Prop}
    (hm : ∀ i, MeasurableSet {s | P i s}) : MeasurableSet {s | ∃ i, P i s} := by
  have he : {s | ∃ i, P i s} = ⋃ i, {s | P i s} := by
    ext s; exact ⟨fun ⟨i,hi⟩ => Set.mem_iUnion.mpr ⟨i,hi⟩, fun hh => Set.mem_iUnion.mp hh⟩
  rw [he]; exact MeasurableSet.iUnion hm

omit [DecidableEq V] [G.LocallyFinite] in
private theorem cut_meas [Countable V] (B : Set V) (x y : V) :
    MeasurableSet {ω | (withinGraph (openSubgraph G ω) B).Reachable x y} := by
  have he (ω : Sym2 V → Bool) : withinGraph (openSubgraph G ω) B =
      openSubgraph (withinGraph G B) ω :=
    inf_assoc ..
  simp_rw [he]; exact measurable_connected (withinGraph G B) x y

/-- **Measurable high encounters.** On a countable graph $G$ the unrestricted high encounter is a
Borel event in the Bernoulli bond coordinates.

Source: Local proof for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem measurable_highEncounter [Countable V] (D : V → V → ℝ) (r : ℕ) (a : ℝ) (x : V) :
    MeasurableSet {ω | HighEncounter G (openSubgraph G ω) D r a x} := by
  classical
  let B := (closedWalkBall G x r : Set V)
  have hpatch : MeasurableSet {ω | ConnectedPatch (openSubgraph G ω) B x} := by
    have hx : x ∈ B := mem_closedWalkBall.mpr ⟨.nil, Nat.zero_le _⟩
    have he : {ω | ConnectedPatch (openSubgraph G ω) B x} =
        ⋂ z : B, {ω | (withinGraph (openSubgraph G ω) B).Reachable z x} := by
      ext ω; exact ⟨fun h => Set.mem_iInter.mpr fun z => h.2 z z.property,
        fun h => ⟨hx, fun z hz => Set.mem_iInter.mp h ⟨z,hz⟩⟩⟩
    rw [he]; exact MeasurableSet.iInter fun z => cut_meas G B z x
  have hP (z : V) : MeasurableSet {ω | (openSubgraph G ω).Reachable x z ∧ a ≤ D x z ∧ z ∉ B} := by
    by_cases hz : a ≤ D x z ∧ z ∉ B
    · have he : {ω | (openSubgraph G ω).Reachable x z ∧ a ≤ D x z ∧ z ∉ B} =
          {ω | z ∈ gcluster G ω x} := Set.ext fun _ => ⟨And.left, fun h => ⟨h,hz⟩⟩
      rw [he]; exact measurable_connected G x z
    · have he : {ω | (openSubgraph G ω).Reachable x z ∧ a ≤ D x z ∧ z ∉ B} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ h => hz h.2
      rw [he]; exact MeasurableSet.empty
  let P (ω : Sym2 V → Bool) (z : V) := (openSubgraph G ω).Reachable x z ∧ a ≤ D x z ∧ z ∉ B
  let R (ω : Sym2 V → Bool) := (withinGraph (openSubgraph G ω) Bᶜ).Reachable
  let Q (u v w : V) (ω : Sym2 V → Bool) := P ω u ∧ P ω v ∧ P ω w ∧
    ¬R ω u v ∧ ¬R ω v w ∧ ¬R ω u w
  have hQ (u v w : V) : MeasurableSet {ω | Q u v w ω} :=
    (hP u).inter ((hP v).inter ((hP w).inter ((cut_meas G Bᶜ u v).compl.inter
      ((cut_meas G Bᶜ v w).compl.inter (cut_meas G Bᶜ u w).compl))))
  have hall : MeasurableSet {ω | ∃ u v w, Q u v w ω} :=
    meas_exists fun u => meas_exists fun v => meas_exists (hQ u v)
  simp_rw [highEncounter_iff]; exact hpatch.inter hall

end MathlibExt.Probability.PercolationLocality
