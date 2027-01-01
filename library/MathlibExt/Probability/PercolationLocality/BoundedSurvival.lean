/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.PeakExponent
public import MathlibExt.Probability.PercolationLocality.AntennaHeight
public import MathlibExt.Probability.PercolationLocality.AntennaSurgery
public import MathlibExt.Probability.PercolationLocality.FinitePatterns
public import MathlibExt.Probability.PercolationLocality.LightLayerDecay

/-! # A surviving cluster below a height ceiling yields an upper exponent bound -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech ProductBondPercolation
open scoped NNReal ENNReal

private theorem deep_of_light {V : Type*} (G : SimpleGraph V) (D : V → V → ℝ) {o : V}
    {ω : Sym2 V → Bool} (hi : (gcluster G ω o).Infinite) (hl : ω ∉ heavyEvent G D o) (t : ℝ) :
    ω ∈ deepDescent G D o t := by
  classical
  let C := gcluster G ω o
  let f := C.indicator (fun z => ENNReal.ofReal (D o z))
  have hsum : ∑' z, f z ≠ ∞ := hl
  let a := Real.exp (-t)
  have ha : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hf := ENNReal.finite_const_le_of_tsum_ne_top hsum ha
  by_contra hn
  apply hi (hf.subset ?_)
  intro z hz
  change ENNReal.ofReal a ≤ f z
  rw [show f z = ENNReal.ofReal (D o z) from Set.indicator_of_mem hz _]
  apply ENNReal.ofReal_le_ofReal (le_of_not_ge ?_)
  exact fun h => hn ⟨z,hz,h⟩

private theorem exponent_eq_roots {V A : Type*} (G : SimpleGraph V) (m : V → V → A)
    (ht : MarkTransitive G m) (o u : V) (p : {q : ℝ≥0 // 0 < q ∧ q ≤ 1}) :
    let D := modularRatio (markedAut G m)
    halfSpaceExponent G D u p = halfSpaceExponent G D o p := by
  let D := modularRatio (markedAut G m) (V := V)
  obtain ⟨g,hg⟩ := exists_markedAut_smul G m ht u o
  have hh (t : ℝ) : halfSpaceProb G D u p.val p.property.2 t =
      halfSpaceProb G D o p.val p.property.2 t :=
    hg ▸ halfSpaceProb_iso (markedAutIso G m g) D D u (modularRatio_smul (markedAut G m) g u)
      p.val p.property.2 t
  change halfSpaceExponent G D u p = halfSpaceExponent G D o p
  unfold halfSpaceExponent; simp_rw [hh]

/-- **Survival below a ceiling.** On a nonunimodular transitive marked graph at an interior
density, suppose the probability of a connection above a fixed modular weight $H$ is strictly
smaller than the survival probability. Then the half-space exponent is at most one.

Source: Local proof for the distinction between heavy and light clusters; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem exponent_le_of_bounded_survival {V A : Type*} [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (m : V → V → A) (hc : G.Connected) (ht : MarkTransitive G m) (o : V)
    (hn : ∃ x y : V, modularRatio (markedAut G m) x y ≠ 1) (p : {q : ℝ≥0 // 0 < q ∧ q ≤ 1})
    (hp : p.val < 1) {H : ℝ} (hH : 0 < H) : let D := modularRatio (markedAut G m)
    let μ := bernoulliProductMeasure (E := Sym2 V) p.val p.property.2
    μ.real (unrestrictedHit G D o H) < rootSurvival G p.val p.property.2 o →
      halfSpaceExponent G D o p ≤ 1 := by
  classical
  let Γ := markedAut G m
  let D := modularRatio Γ (V := V)
  let μ := bernoulliProductMeasure (E := Sym2 V) p.val p.property.2
  change μ.real (unrestrictedHit G D o H) < rootSurvival G p.val p.property.2 o → _
  intro hgap
  obtain ⟨u,w,hu,hw⟩ := exists_high_tip G m hc ht hn o H
  let F := touching G w.support.toFinset
  let A := strictPeak G D u ∩ ⋂ n : ℕ, deepDescent G D u n
  have hpeak : 0 < μ.real A := by
    by_contra! hzero
    have hnull : μ A = 0 := ((ENNReal.toReal_eq_zero_iff _).mp
      (le_antisymm hzero (show 0 ≤ μ.real A from measureReal_nonneg))).resolve_right
        (measure_ne_top μ _)
    have hbad : μ (strictPeak G D u ∩ heavyEvent G D u) = 0 := by
      have hh : ∀ᵐ ω ∂μ, ω ∉ strictPeak G D u ∩ heavyEvent G D u :=
        (ae_not_heavy_peak G m hc ht p.val p.property.2).mono (fun ω h hω => h u hω.1 hω.2)
      have hz := ae_iff.mp hh; simp only [not_not] at hz; exact hz
    have safe := ae_avoid_finite_changes p.val p.property.1 hp F
      ((measurable_strictPeak G D u).inter
        (MeasurableSet.iInter fun n : ℕ => measurable_deepDescent G D u n)) hnull
    have light := ae_avoid_finite_changes p.val p.property.1 hp F
      ((measurable_strictPeak G D u).inter (measurable_heavy G D u)) hbad
    apply hgap.not_ge
    apply ENNReal.toReal_mono (measure_ne_top μ _)
    apply measure_mono_ae
    filter_upwards [safe,light] with ω hsafe hlight hInf
    by_contra hno
    have hbound (z : V) (hz : z ∈ gcluster G ω o) : D o z < H :=
      lt_of_not_ge (fun h => hno ⟨z,h,hz⟩)
    obtain ⟨η,he,hK⟩ := attach_isolated_walk G w ω
    have htip : u ∈ gcluster G η o := by
      rw [hK]; exact Or.inr (List.mem_toFinset.mpr w.end_mem_support)
    have hs : gcluster G ω o ⊆ gcluster G η u := by
      intro z hz; apply htip.symm.trans
      change z ∈ gcluster G η o; rw [hK]; exact Or.inl hz
    have hp' : η ∈ strictPeak G D u := by
      intro z hz hn'
      have hmem : z ∈ gcluster G η o := htip.trans hz
      rw [hK] at hmem
      have hlt : D o z < D o u := hmem.elim (fun h => (hbound _ h).trans hu)
        (fun h => hw _ (List.mem_toFinset.mp h) hn')
      apply lt_of_mul_lt_mul_left (a := D o u) _ (hH.trans hu).le
      rw [mul_one]; exact (modularRatio_mul Γ (finite_markedAut_suborbit G m hc) o u z).trans_lt hlt
    have hinf := (show (gcluster G ω o).Infinite from hInf).mono hs
    exact hsafe η he ⟨hp',Set.mem_iInter.mpr (fun n => deep_of_light G D hinf
      (fun h => hlight η he ⟨hp',h⟩) n)⟩
  have hd (z : V) : G.degree z ≤ G.degree o := by
    obtain ⟨e,he,_⟩ := ht z o; exact (he ▸ e.degree_eq z).symm.le
  exact (exponent_eq_roots G m ht o u p).symm.trans_le
    (exponent_le_of_deep_peaks G m hc ht u hd p hn hpeak)

end MathlibExt.Probability.PercolationLocality
