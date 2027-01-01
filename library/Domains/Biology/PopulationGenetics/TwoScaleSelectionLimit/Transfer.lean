/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Dyadic

/-!
# Transfer from dyadic samples

Test an open event by finite sample neighborhoods. Whenever the oscillation on a small
cell is controlled, membership forces the original output into the event. Every continuous
limit path in the event passes these tests eventually. This also works for an output space
with no chosen metric, such as the finite-horizon path space.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → ProbabilityMeasure (Ω k)}
    {X : (k : ℕ) → ℝ → Ω k → State} {Q : ProbabilityMeasure Samples}
    {R : Samples → CPath} {L : ℕ}

private lemma finite_net (L : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ J : Finset (ℕ × ℕ), ∀ t ∈ Icc (0 : ℝ) L,
      ∃ i ∈ J, sampleTime i ≤ L ∧ dist t (sampleTime i) < δ := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨k, hk⟩ := (ht.eventually (eventually_gt_atTop δ⁻¹)).exists
  have hpos : 0 < (2 : ℝ) ^ k := by positivity
  have hsmall : 1 < δ * (2 : ℝ) ^ k := by
    rw [mul_comm]
    exact (inv_lt_iff_one_lt_mul₀ hδ).mp hk
  refine ⟨(Finset.range (L * 2 ^ k + 1)).image (fun i => (i, k)), ?_⟩
  intro t ht
  have h := mul_nonneg ht.1 hpos.le
  let i := ⌊t * 2 ^ k⌋₊
  have hi : (i : ℝ) / 2 ^ k ≤ t := (div_le_iff₀ hpos).mpr (Nat.floor_le h)
  have hi' : i ≤ L * 2 ^ k := by
    have hi' : (i : ℝ) ≤ (L : ℝ) * 2 ^ k :=
      (Nat.floor_le h).trans (mul_le_mul_of_nonneg_right ht.2 hpos.le)
    exact_mod_cast hi'
  refine ⟨(i, k), Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩,
    hi.trans ht.2, ?_⟩
  change dist t ((i : ℝ) / 2 ^ k) < δ
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hi), sub_lt_comm, lt_div_iff₀ hpos]
  have hlt : t * 2 ^ k < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

private lemma open_lower (h : GridLimit P X Q) {O : Set Samples} (ho : IsOpen O)
    {b : ℝ} (hb : 0 < b) (hl : b < (Q : Measure Samples).real O) :
    ∀ᶠ k in atTop, b < (P k : Measure (Ω k)).real (sample (X k) ⁻¹' O) := by
  have hlt : ENNReal.ofReal b < (Q : Measure Samples) O := by
    rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.toReal_ofReal hb.le]
    exact hl
  have hp := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto ho
  filter_upwards [(le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)).mp hp _ hlt] with k hk
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (h.measurable_sample k) ho.measurableSet,
    ← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _),
    ENNReal.toReal_ofReal hb.le] at hk
  exact hk

private lemma cover_lower {U : Set Samples} {O : ℕ → Set Samples} {b : ℝ}
    (hb : b < (Q : Measure Samples).real U)
    (hc : ∀ᵐ x ∂(Q : Measure Samples), x ∈ U → ∀ᶠ j in atTop, x ∈ O j) :
    ∃ j, b < (Q : Measure Samples).real (O j) := by
  let V := fun i : ℕ => ⋂ j ≥ i, O j
  have hm : Monotone V := fun i j hij _ hx => mem_iInter₂.mpr fun k hk =>
    mem_iInter₂.mp hx k (hij.trans hk)
  have hs : (Q : Measure Samples) U ≤ (Q : Measure Samples) (⋃ i, V i) := by
    apply measure_mono_ae
    filter_upwards [hc] with x hx hU
    obtain ⟨i, hi⟩ := eventually_atTop.mp (hx hU)
    exact mem_iUnion.mpr ⟨i, mem_iInter₂.mpr hi⟩
  have ht := (ENNReal.tendsto_toReal (measure_ne_top (Q : Measure Samples) (⋃ i, V i))).comp
    (tendsto_measure_iUnion_atTop hm)
  obtain ⟨j, hj⟩ := (ht.eventually_const_lt
    (hb.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) hs))).exists
  exact ⟨j, hj.trans_le (measureReal_mono (show V j ⊆ O j from fun _ h =>
    mem_iInter₂.mp h j le_rfl) (measure_ne_top (Q : Measure Samples) _))⟩

private def window (X : (k : ℕ) → ℝ → Ω k → State) (F : (k : ℕ) → Set (Ω k))
    (L : ℕ) (a : ℝ) (J : Finset (ℕ × ℕ)) : Set Samples :=
  interior {x | ∀ k ω, (∀ t ∈ Icc (0 : ℝ) L, ∃ i ∈ J, sampleTime i ≤ L ∧
    dist t (sampleTime i) < a ∧ dist (X k t ω) (x i) ≤ a) → ω ∈ F k}

omit [∀ k, MeasurableSpace (Ω k)] in
private lemma window_sub (F : (k : ℕ) → Set (Ω k)) {a δ : ℝ} {J : Finset (ℕ × ℕ)}
    (hJ : ∀ t ∈ Icc (0 : ℝ) L, ∃ i ∈ J, sampleTime i ≤ L ∧ dist t (sampleTime i) < min a δ)
    (k : ℕ) : sample (X k) ⁻¹' window X F L a J ⊆ F k ∪ oscillation (X k) L δ a := by
  intro ω hω
  refine or_iff_not_imp_right.mpr fun hn => interior_subset hω k ω ?_
  intro t ht
  obtain ⟨i, hi, hiL, hdist⟩ := hJ t ht
  refine ⟨i, hi, hiL, (lt_min_iff.mp hdist).1, le_of_not_gt fun hd => hn ?_⟩
  exact ⟨t, ht, sampleTime i, ⟨sampleTime_nonneg i, hiL⟩, (lt_min_iff.mp hdist).2, hd⟩

omit [∀ k, MeasurableSpace (Ω k)] in
private lemma window_eventually (F : (k : ℕ) → Set (Ω k)) (J : ℕ → Finset (ℕ × ℕ))
    (x : Samples) (p : CPath) (hp : ∀ i, p (sampleTime i).toNNReal = x i)
    (hu : ∃ r > 0, ∀ k ω, (∀ t ∈ Icc (0 : ℝ) L, dist (X k t ω) (p t.toNNReal) < r) → ω ∈ F k) :
    ∀ᶠ j : ℕ in atTop, x ∈ window X F L (1 / (j + 1 : ℝ)) (J j) := by
  obtain ⟨r, hr, hgood⟩ := hu
  have hc := p.continuous.comp continuous_real_toNNReal
  have hunif := (isCompact_Icc (a := (0 : ℝ)) (b := L)).uniformContinuousOn_of_continuous
    hc.continuousOn
  obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (r / 3) (by positivity)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
    (lt_min hd (by positivity : 0 < r / 3))] with j hj
  rw [window, mem_interior_iff_mem_nhds]
  have hnear : ∀ᶠ y in 𝓝 x, ∀ i ∈ J j, dist (y i) (x i) < r / 3 := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    exact Metric.tendsto_nhds.mp ((continuous_apply i).tendsto x) _ (by positivity)
  filter_upwards [hnear] with y hy k ω hω
  refine hgood k ω fun t ht => ?_
  obtain ⟨i, hi, hiL, hdist, he⟩ := hω t ht
  have h₁ := hδ t ht _ ⟨sampleTime_nonneg i, hiL⟩ (hdist.trans (lt_min_iff.mp hj).1)
  simp only [Function.comp_apply, hp] at h₁
  refine (dist_triangle _ (y i) _).trans_lt ?_
  have h₂ := dist_triangle (y i) (x i) (p t.toNNReal)
  rw [dist_comm (p t.toNNReal)] at h₁
  linarith [hy i hi, (lt_min_iff.mp hj).2]

private lemma transfer_event (h : GridLimit P X Q)
    (hr : ∀ᵐ x ∂(Q : Measure Samples), ∀ i, R x (sampleTime i).toNNReal = x i)
    (F : (k : ℕ) → Set (Ω k)) (G : Set CPath)
    (hu : ∀ p ∈ G, ∃ r > 0, ∀ k ω,
      (∀ t ∈ Icc (0 : ℝ) L, dist (X k t ω) (p t.toNNReal) < r) → ω ∈ F k)
    {b : ℝ} (hb : 0 ≤ b) (hl : b < (Q : Measure Samples).real (R ⁻¹' G)) :
    ∀ᶠ k in atTop, b < (P k : Measure (Ω k)).real (F k) := by
  obtain ⟨c, hbc, hc⟩ := exists_between hl
  let a := fun j : ℕ => 1 / (j + 1 : ℝ)
  have ha (j) : 0 < a j := by unfold a; positivity
  choose δ hd hm using fun j => h.modulus L (a j) (c - b) (ha j) (sub_pos.mpr hbc)
  choose J hJ using fun j => finite_net L (lt_min (ha j) (hd j))
  have he : ∀ᵐ x ∂(Q : Measure Samples), x ∈ R ⁻¹' G → ∀ᶠ j in atTop,
      x ∈ window X F L (a j) (J j) := by
    filter_upwards [hr] with x hx hg
    exact window_eventually F J x (R x) hx (hu _ hg)
  obtain ⟨j, hj⟩ := cover_lower hc he
  filter_upwards [hm j, open_lower h isOpen_interior (hb.trans_lt hbc) hj] with k hk hk'
  have hle := (measureReal_mono (window_sub (X := X) F (hJ j) k)
    (measure_ne_top (P k : Measure (Ω k)) _)).trans (measureReal_union_le _ _)
  linarith only [hk'.trans_le hle, hk]

/-- Let `X` have a grid limit `Q` with a measurable realization `R` agreeing simultaneously
at all sampled times almost surely. Suppose each open neighborhood of the output `Z p` at a
continuous path contains the outputs `Y k ω` of all trajectories uniformly close enough
to `p` on `[0,L]`. For a measurable output `Z` and
almost everywhere measurable `Y k`, the output laws converge weakly to the law of `Z` under
`Q.map R`. -/
public theorem GridLimit.transfer (h : GridLimit P X Q) (hR : Measurable R)
    (hr : ∀ᵐ x ∂(Q : Measure Samples), ∀ i, R x (sampleTime i).toNNReal = x i)
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {Y : (k : ℕ) → Ω k → S} {Z : CPath → S}
    (hy : ∀ k, AEMeasurable (Y k) (P k : Measure (Ω k))) (hz : Measurable Z)
    (L : ℕ) (hu : ∀ G : Set S, IsOpen G → ∀ p, Z p ∈ G → ∃ r > 0, ∀ k ω,
      (∀ t ∈ Icc (0 : ℝ) L, dist (X k t ω) (p t.toNNReal) < r) → Y k ω ∈ G) :
    Tendsto (fun k => (P k).map (Y k)) atTop (𝓝 ((Q.map R).map Z)) := by
  refine tendsto_of_forall_isOpen_le_liminf_nat' fun G hG => ?_
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply_of_aemeasurable (hy _)
    hG.measurableSet, Measure.map_apply hz hG.measurableSet,
    Measure.map_apply hR (hz hG.measurableSet)]
  refine (le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)).mpr fun b hb => ?_
  have hb' := hb.trans (measure_lt_top _ _)
  have hl := (ENNReal.toReal_lt_toReal hb'.ne (measure_ne_top _ _)).mpr hb
  filter_upwards [transfer_event (L := L) h hr (fun k => Y k ⁻¹' G) (Z ⁻¹' G)
    (hu G hG) ENNReal.toReal_nonneg hl] with k hk
  exact (ENNReal.toReal_lt_toReal hb'.ne (measure_ne_top _ _)).mp hk

end Domains.Biology.PopulationGenetics.TwoScaleSelection
