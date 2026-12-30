/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.EncounterInsertion
public import MathlibExt.Probability.PercolationLocality.SparseTriple

/-! # Three-point test for unrestricted upward connectivity -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech ProductBondPercolation
open scoped NNReal ENNReal

/-- **All-open finite pattern bound.** The probability of a measurable event after forcing a
finite collection of coordinates open times $p^{|F|}$ is at most its unforced probability.

Source: Local proof for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem fill_open_le {E : Type*} [DecidableEq E] [Countable E] (F : Finset E) (p : ℝ≥0)
    (hp : p ≤ 1) {A : Set (E → Bool)} (hA : MeasurableSet A) :
    let μ := bernoulliProductMeasure (E := E) p hp
    (p : ℝ)^F.card * μ.real (fixPattern F (fun _ => true) ⁻¹' A) ≤ μ.real A := by
  let μ := bernoulliProductMeasure (E := E) p hp
  let O := {ω : E → Bool | ∀ i : F, ω i = true}
  have he : O = Set.pi (F : Set E) (fun _ => ({true} : Set Bool)) := by
    ext ω; exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i i.property⟩
  have hO : μ O = (p : ℝ≥0∞)^F.card := by
    rw [he, show μ _ = ∏ _i ∈ F, (StatMech.bernoulliMeasure p hp) {true} from
      Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton true)]
    simp only [bernoulliMeasure_apply_true, Finset.prod_const]
  have hi := finite_pattern_identity p hp F (fun _ => true) hA
  have hr := congrArg ENNReal.toReal hi
  change (μ O * μ _).toReal = (μ (O ∩ A)).toReal at hr
  rw [hO, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal] at hr
  exact hr.trans_le (measureReal_mono Set.inter_subset_right (measure_ne_top μ _))

/-- **Three-root high-hit estimate.** If a high target misses the root ball, the product of its
hitting probabilities from three vertices $x,y,z$ in the ball is bounded by the three pair
connection probabilities and the encounter probability divided by the cost of filling the ball.

Source: Local proof for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem three_hit_le {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (D : V → V → ℝ) (o x y : V) (r : ℕ) (a : ℝ) (S : Set V)
    (hS : ∀ z ∈ S, a ≤ D o z ∧ z ∉ closedWalkBall G o r)
    (hx : x ∈ closedWalkBall G o r) (hy : y ∈ closedWalkBall G o r) (p : ℝ≥0) (hp₀ : 0 < p)
    (hp : p ≤ 1) : let μ := bernoulliProductMeasure (E := Sym2 V) p hp
    let H := targetHit G S
    μ.real (H o) * μ.real (H x) * μ.real (H y) ≤
      twoPoint G p hp o x + twoPoint G p hp x y + twoPoint G p hp o y +
      μ.real {ω | HighEncounter G (openSubgraph G ω) D r a o} /
        (p : ℝ)^(closedWalkBall G o r).sym2.card := by
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  let F := (closedWalkBall G o r).sym2
  let A := {ω | HighEncounter G (openSubgraph G ω) D r a o}
  let B := fixPattern F (fun _ => true) ⁻¹' A
  let J u v := {ω | v ∈ gcluster G ω u}
  let H := targetHit G S
  have hcommon := clusterWitness_harris_three G p hp o x y (fun T => ∃ z ∈ T, z ∈ S)
    (fun T => ∃ z ∈ T, z ∈ S) (fun T => ∃ z ∈ T, z ∈ S)
  simp_rw [← targetHit_eq_witness] at hcommon
  have hsub : (H o ∩ H x) ∩ H y ⊆ ((J o x ∪ J x y) ∪ J o y) ∪ B := by
    rintro ω ⟨⟨ho,h₁⟩,h₂⟩
    by_cases h : x ∈ gcluster G ω o
    · exact Or.inl (Or.inl (Or.inl h))
    by_cases h' : y ∈ gcluster G ω x
    · exact Or.inl (Or.inl (Or.inr h'))
    by_cases h'' : y ∈ gcluster G ω o
    · exact Or.inl (Or.inr h'')
    exact Or.inr (encounter_after_filling G D o r a S hS x y hx hy ω ho h₁ h₂ h h' h'')
  have hb : μ.real B ≤ μ.real A / (p : ℝ)^F.card := by
    apply (le_div_iff₀ (pow_pos (show (0 : ℝ) < p from hp₀) _)).mpr
    rw [mul_comm]; exact fill_open_le F p hp (measurable_highEncounter G D r a o)
  apply (hcommon.trans (measureReal_mono (μ := μ) hsub (measure_ne_top _ _))).trans
  apply (measureReal_union_le _ _).trans (add_le_add _ hb)
  apply (measureReal_union_le _ _).trans (add_le_add _ le_rfl)
  exact measureReal_union_le _ _

end MathlibExt.Probability.PercolationLocality
