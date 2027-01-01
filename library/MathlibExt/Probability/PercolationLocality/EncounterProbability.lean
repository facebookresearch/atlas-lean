/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.EncounterObservable
public import MathlibExt.Probability.PercolationLocality.WeightedReroot

/-! # An unrestricted three-high-branches estimate for finite Bernoulli clusters -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph MeasureTheory StatMech ProductBondPercolation
open scoped NNReal

private def cutIso {V : Type*} {J J' : SimpleGraph V} (e : J ≃g J') {B B' : Set V}
    (h : ∀ z, e z ∈ B' ↔ z ∈ B) : withinGraph J B ≃g withinGraph J' B' where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v; change (withinGraph J' B').Adj (e u) (e v) ↔ _
    rw [withinGraph_adj, withinGraph_adj, h, h, e.map_adj_iff]

private theorem transfer_encounter {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (hc : G.Connected) {J J' : SimpleGraph V} (e : G ≃g G) (j : J ≃g J')
    (hej : ∀ z, j z = e z) (D : V → V → ℝ) (hd : ∀ x z, D (e x) (e z) = D x z)
    (r : ℕ) (a : ℝ) (x : V) (h : HighEncounter G J D r a x) :
    HighEncounter G J' D r a (e x) := by
  let B := (closedWalkBall G x r : Set V)
  let B' := (closedWalkBall G (e x) r : Set V)
  have hB (v : V) : j v ∈ B' ↔ v ∈ B := by
    dsimp only [B,B']; rw [coe_closedWalkBall G hc, coe_closedWalkBall G hc, hej]
    simp only [Set.mem_ofPred_eq, e.dist_eq]
  let inner := cutIso j hB
  let outer := cutIso j (B := Bᶜ) (B' := B'ᶜ) fun z => not_congr (hB z)
  obtain ⟨hpatch,u,v,w,hu,hv,hw,h₁,h₂,h₃⟩ := (highEncounter_iff (G := G)).mp h
  apply (highEncounter_iff (G := G)).mpr
  have terminal {z : V} (hz : J.Reachable x z ∧ a ≤ D x z ∧ z ∉ B) :
      J'.Reachable (e x) (j z) ∧ a ≤ D (e x) (j z) ∧ j z ∉ B' := by
    refine ⟨hej x ▸ hz.1.map j.toHom, ?_, mt (hB z).mp hz.2.2⟩
    rw [hej,hd]; exact hz.2.1
  have patch : ConnectedPatch J' B' (j x) := by
    refine ⟨(hB _).mpr hpatch.1, ?_⟩
    intro z hz; obtain ⟨y,rfl⟩ := j.surjective z
    exact (hpatch.2 y ((hB y).mp hz)).map inner.toHom
  rw [hej x] at patch
  exact ⟨patch, j u,j v,j w, terminal hu, terminal hv, terminal hw,
    mt (SimpleGraph.Iso.reachable_iff (φ := outer)).mp h₁,
    mt (SimpleGraph.Iso.reachable_iff (φ := outer)).mp h₂,
    mt (SimpleGraph.Iso.reachable_iff (φ := outer)).mp h₃⟩

/-- **Probability of three high branches.** For finite clusters of an interior or endpoint
Bernoulli law in a transitive marked graph, the probability that an internally connected
ball at the root separates three terminals of relative modular weight at least $a>0$ is at
most $N/a$, where $N$ bounds doubled-ball size. Paths to the terminals are unrestricted.

Source: Local proof for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem high_encounter_prob_le {V A : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (m : V → V → A) (hc : G.Connected)
    (ht : MarkTransitive G m) (o : V) (r N : ℕ) (hN : ∀ z, (closedWalkBall G z (r + r)).card ≤ N)
    (p : ℝ≥0) (hp : p ≤ 1) {a : ℝ} (ha : 0 < a)
    (hfin : ∀ᵐ ω ∂bernoulliProductMeasure p hp, (gcluster G ω o).Finite) :
    let D := modularRatio (markedAut G m)
    (bernoulliProductMeasure p hp).real {ω | HighEncounter G (openSubgraph G ω) D r a o} ≤ N/a := by
  classical
  let Γ := markedAut G m
  let D := modularRatio Γ (V := V)
  let U x := {ω | HighEncounter G (openSubgraph G ω) D r a x}
  refine finite_weighted_reroot G m hc ht o p hp U (measurable_highEncounter G D r a) ?_
    (div_nonneg (Nat.cast_nonneg _) ha.le) hfin ?_
  · intro g ω x
    let e := markedAutIso G m g
    let j := openBondIso e ω
    constructor
    · intro h
      have h' := transfer_encounter G hc e.symm j.symm (fun _ => rfl) D (fun u v => by
        simpa only [e.apply_symm_apply] using (show D (e (e.symm u)) (e (e.symm v)) = _ from
          modularRatio_smul Γ g (e.symm u) (e.symm v)).symm) r a (e x) h
      rwa [e.symm_apply_apply] at h'
    · exact transfer_encounter G hc e j (fun _ => rfl) D (modularRatio_smul Γ g) r a x
  · intro ω hf
    let K := finiteCarrier G o ω
    let E := K.filter (fun z => ω ∈ U z)
    have h := high_encounter_weight_le G (openSubgraph G ω) D r N ha.le
      (fun u v => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (modularRatio_mul Γ (finite_markedAut_suborbit G m hc)) o K E
      (fun z => mem_finiteCarrier.trans ⟨And.right, fun hz => ⟨hf,hz⟩⟩)
      (Finset.filter_subset ..) (fun z _ => hN z) (fun z hz => (Finset.mem_filter.mp hz).2)
    have hs : ∑ z ∈ K, (U z).indicator (fun _ => D o z) ω = ∑ z ∈ E, D o z := by
      simp only [E,Finset.sum_filter,Set.indicator_apply]
    change (∑ z ∈ K, (U z).indicator (fun _ => D o z) ω) ≤ _
    rw [hs, div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm]; exact h

end MathlibExt.Probability.PercolationLocality
