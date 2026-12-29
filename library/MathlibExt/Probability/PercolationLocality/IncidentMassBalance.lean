/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.RelabelIncidentMass

/-! # The expected mass of incident bonds in a unimodular transitive graph -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech ProductBondPercolation
open scoped NNReal ENNReal

/-- **Integrated incident-mass transport.** For a connected countable locally finite graph whose
mark-preserving group is transitive and unimodular, the expected outgoing sum of an invariant
statistic of the finite carrier $K$ equals its expected incoming sum. Color weights can be any
extended nonnegative function of the open bond bit.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem incidentMass_balance {V A : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (m : V → V → A) (hc : G.Connected) (ht : MarkTransitive G m)
    (hu : ∀ x y : V, modularRatio (markedAut G m) x y = 1) (p : ℝ≥0) (hp : p ≤ 1) (o : V)
    (f : Finset V → ℝ≥0∞) (hi : ∀ (e : G ≃g G) K, f (K.map e.toEquiv.toEmbedding) = f K)
    (b : Bool → ℝ≥0∞) : let μ := bernoulliProductMeasure (E := Sym2 V) p hp
    (∫⁻ ω, ∑' y, incidentMass G f b ω o y ∂μ) = ∫⁻ ω, ∑' x, incidentMass G f b ω x o ∂μ := by
  classical
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  let Γ := markedAut G m
  let F (x y : V) := ∫⁻ ω, incidentMass G f b ω x y ∂μ
  have hF (g : Γ) (x y : V) : F (g • x) (g • y) = F x y := by
    let e := markedAutIso G m g
    let E : Sym2 V ≃ Sym2 V := {
      toFun := Sym2.map e
      invFun := Sym2.map e.symm
      left_inv := by rintro ⟨a,b⟩; simp
      right_inv := by rintro ⟨a,b⟩; simp }
    calc F (g • x) (g • y) = ∫⁻ ω, incidentMass G f b (fun i => ω (E i)) x y ∂μ :=
           lintegral_congr fun ω => incidentMass_iso e f f (hi e) b ω x y
         _ = F x y := bernoulli_relabel_lintegral E p hp _ (measurable_incidentMass G f b x y)
  have h := tilted_mass_transport Γ (exists_markedAut_smul G m ht)
    (finite_markedAut_suborbit G m hc) F hF o
  have hunit (x y : V) : modularRatio Γ x y = 1 := hu x y
  simp only [hunit, ENNReal.ofReal_one, mul_one] at h
  dsimp only
  rw [lintegral_tsum (fun y => (measurable_incidentMass G f b o y).aemeasurable),
    lintegral_tsum (fun x => (measurable_incidentMass G f b x o).aemeasurable)]
  exact h

end MathlibExt.Probability.PercolationLocality
