/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.IncidentCharges

/-! # Identifying the transported incident sums with real root charges -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open StatMech MeasureTheory ProductBondPercolation Filter
open scoped NNReal ENNReal

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

private noncomputable abbrev hitW (h : ℝ) (K : Finset V) :=
  ENNReal.ofReal (hitFactor h (touching G K).card)
private def bitW (b : Bool → Bool) (i : Bool) : ℝ≥0∞ := if b i then 1 else 0

private theorem outgoing {h : ℝ} (hh : 0 ≤ h) (b : Bool → Bool) (ω : Sym2 V → Bool) (o : V) :
    ∑' y, incidentMass G (hitW G h) (bitW b) ω o y =
      ENNReal.ofReal (∑ z ∈ G.neighborFinset o, edgeCharge G h b o z ω) := by
  classical
  have hz : hitW G h ∅ = 0 := by simp [hitW, hitFactor, touching]
  rw [incidentMass_row G _ hz, ENNReal.ofReal_sum_of_nonneg
    (fun z _ => (edgeCharge_range G hh b o z ω).1)]
  apply Finset.sum_congr rfl
  intro z _
  dsimp only [bitW, hitW, edgeCharge, pairHit]
  cases b (ω s(o, z)) with
  | false => simp
  | true =>
    by_cases hc : z ∈ gcluster G ω o
    · simp [hc]
    · simp only [hc, ite_false, ite_true, one_mul,
        ENNReal.ofReal_add (hitFactor_unit hh _).1 (hitFactor_unit hh _).1]

private theorem incoming (h : ℝ) (b : Bool → Bool) (ω : Sym2 V → Bool) (o : V) :
    ∑' x, incidentMass G (hitW G h) (bitW b) ω x o = ENNReal.ofReal (rootCharge G h b o ω) := by
  classical
  let K := finiteCarrier G o ω
  let T := touching G K
  have hn : (∑ e ∈ T, bitW b (ω e)) = (selectedCount T b ω : ℝ≥0∞) := by
    simp only [selectedCount, Finset.card_filter, Nat.cast_sum, bitW, apply_ite Nat.cast,
      Nat.cast_one, Nat.cast_zero]
  rw [incidentMass_col]
  change (2 * ∑ e ∈ T, bitW b (ω e)) * (hitW G h K / K.card) =
    ENNReal.ofReal ((2 * (selectedCount T b ω : ℝ)) * (hitFactor h T.card / K.card))
  rw [hn]
  by_cases hK : K = ∅
  · simp [T, hK, touching, selectedCount]
  · have hpos : 0 < (K.card : ℝ) := Nat.cast_pos.mpr
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hK))
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_div_of_pos hpos]
    simp only [hitW, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]; rfl

/-- **Incident charges reroot at the cluster.** In countable connected locally finite
unimodular transitive bond percolation, the expected sum of selected endpoint hit weights at
$o$ equals the expected root charge, counting both orientations of every selected incident bond.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem incident_charge_balance {A : Type*} [Countable V] (m : V → V → A) (hc : G.Connected)
    (ht : MarkTransitive G m) (hu : ∀ x y : V, modularRatio (markedAut G m) x y = 1)
    (p : ℝ≥0) (hp : p ≤ 1) (o : V) {h : ℝ} (hh : 0 ≤ h) (b : Bool → Bool) :
    let μ := bernoulliProductMeasure (E := Sym2 V) p hp
    (∑ z ∈ G.neighborFinset o, ∫ ω, edgeCharge G h b o z ω ∂μ) = ∫ ω, rootCharge G h b o ω ∂μ := by
  classical
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  have hinv (e : G ≃g G) (K : Finset V) : hitW G h (K.map e.toEquiv.toEmbedding) = hitW G h K := by
    simp only [hitW, ← mapped_touching e, Finset.card_map]
  have H := incidentMass_balance G m hc ht hu p hp o (hitW G h) hinv (bitW b)
  dsimp only at H
  simp_rw [outgoing G hh, incoming G h] at H
  have he (z : V) : Integrable (edgeCharge G h b o z) μ :=
    (integrable_const (2 : ℝ)).mono' (measurable_edgeCharge G h b o z).aestronglyMeasurable
      (.of_forall fun ω => (abs_of_nonneg (edgeCharge_range G hh b o z ω).1).trans_le
        (edgeCharge_range G hh b o z ω).2)
  dsimp only
  rw [← integral_finsetSum (μ := μ) _ (fun z _ => he z)]
  have hr {ω : Sym2 V → Bool} : 0 ≤ rootCharge G h b o ω :=
    mul_nonneg (by positivity) (div_nonneg (hitFactor_unit hh _).1 (Nat.cast_nonneg _))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all μ (fun ω => Finset.sum_nonneg
    fun z _ => (edgeCharge_range G hh b o z ω).1)) (Finset.measurable_fun_sum _
      (fun z _ => measurable_edgeCharge G h b o z)).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all μ (fun _ => hr))
      (measurable_rootCharge G h b o).aestronglyMeasurable]
  exact congrArg ENNReal.toReal H

end MathlibExt.Probability.PercolationLocality
