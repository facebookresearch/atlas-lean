/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.WiredErgodicity

/-!
# Tests for `PhyslibExt.StatisticalMechanics.RandomCluster.CrossBoxGeneralKeystone`

* the headline `cbk_wiredIV_isErgodic` (ergodicity of the wired `q = 2` infinite-volume
  random-cluster measure) on `ℤ²` at `p = 1/2` and on `ℤ` at `p = 1/4`;
* its consequence: every measurable translation-invariant event has wired probability `0` or `1`;
* for `d ≥ 1` the wired box measures satisfy the conditions of the conditional routes to the same
  theorem: `ftb_FiniteBoxDisjointProductDom`, `ftb_FarBoxProductDom`, `dgf_DisjointBoxAnalyticCap`
  and `fdb_BoxConditionalProductCap`.
-/

@[expose] public section

namespace PhyslibExtTest.StatisticalMechanics.RandomCluster.CrossBoxGeneralKeystone

open MeasureTheory _root_.StatMech _root_.StatMech.FK _root_.StatMech.Lattice
  _root_.StatMech.ConfigSpace

-- The headline on `ℤ²` at `p = 1/2`.
example : IsErgodic (G := Multiplicative (Site 2))
    (wiredInfiniteVolume 2 (p := 1 / 2) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2)
      : Measure (ConfigSpace (Sym2 (Site 2)))) :=
  cbk_wiredIV_isErgodic (by norm_num) (by norm_num) (by norm_num)

-- The headline on `ℤ` at `p = 1/4`.
example : IsErgodic (G := Multiplicative (Site 1))
    (wiredInfiniteVolume 1 (p := 1 / 4) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2)
      : Measure (ConfigSpace (Sym2 (Site 1)))) :=
  cbk_wiredIV_isErgodic le_rfl (by norm_num) (by norm_num)

-- Consequence (zero–one law): a measurable invariant event has wired probability `0` or `1`.
example (s : Set (ConfigSpace (Sym2 (Site 2)))) (hs : MeasurableSet s)
    (hinv : ∀ g : Multiplicative (Site 2), (shift g : ConfigSpace _ → ConfigSpace _) ⁻¹' s = s) :
    (wiredInfiniteVolume 2 (p := 1 / 2) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2)
      : Measure (ConfigSpace (Sym2 (Site 2)))) s = 0 ∨
    (wiredInfiniteVolume 2 (p := 1 / 2) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2)
      : Measure (ConfigSpace (Sym2 (Site 2)))) s = 1 := by
  have h := (cbk_wiredIV_isErgodic (d := 2) (p := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)).2 s hs hinv
  rwa [measure_univ] at h

/-! ### The conditions of the conditional routes hold for the wired box measures -/

variable {d : ℕ}

/-- For `d ≥ 1` the wired box measures satisfy the finite-box product domination. -/
lemma finiteBoxDisjointProductDom_wired (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ftb_FiniteBoxDisjointProductDom hp hp1
      (fun m => (wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d))))) :=
  fwm_finiteBoxDisjointProductDom_conclusion_of_factorise hp hp1
    (cbk_wiredDisjointBoxFactorise_ge1 hd hp hp1)

-- Hence they satisfy the far-box product domination.
example (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ftb_FarBoxProductDom hp hp1
      (fun m => (wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))))
      (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))) :=
  ftb_farBoxProductDom_of_finiteBox_wired hp hp1 (finiteBoxDisjointProductDom_wired hd hp hp1)

/-- The data that both caps ask for, for one pair of edge sets realized in `Λ_K`, `K ≥ 1`, in every
box `Λ_m` that contains `Λ_K` and its translate by `(2K + 1) e_{i₀}` in its interior: `F` is the set
of edges of `Λ_K`. -/
lemma wired_pair_data (i₀ : Fin d) {K m : ℕ} (hK : 1 ≤ K)
    (hm : K + (flc_vrad (cbk_shiftVec i₀ K) + 1) ≤ m) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (t t' : Finset (Sym2 (boxVerts d K))) :
    ∃ F tT tT' : Finset (Sym2 (boxVerts d m)),
      t.image (edgeIncl d K) = tT.image (edgeIncl d m) ∧
      (t'.image (edgeIncl d K)).image
          (fun e => (Multiplicative.ofAdd (-cbk_shiftVec i₀ K))⁻¹ • e) = tT'.image (edgeIncl d m) ∧
      (∀ e ∈ tT', e ∉ F) ∧
      (∀ ψ ∈ fibreReps F,
        (∑ ρ, (cdc_boxMultiOpenEvent m tT).indicator (fun _ => (1 : ℝ)) ρ
          * condBcProb (boxGraph d m) (boundaryCliqueGraph (boxBoundary d m)) p 2 F ψ ρ)
          ≤ (wiredFiniteMeasure d K hp hp1 (by norm_num : (0 : ℝ) < 2)
              : Measure (ConfigSpace (Sym2 (Site d)))).real
                (fmu_multiOpen (t.image (edgeIncl d K)))) ∧
      (wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d)))).real
            (boxRestrict d m ⁻¹' (cdc_boxMultiOpenEvent m tT'))
        ≤ (wiredFiniteMeasure d K hp hp1 (by norm_num : (0 : ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real
              (fmu_multiOpen (t'.image (edgeIncl d K))) := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, m = K + r := ⟨m - K, by omega⟩
  have hvr : flc_vrad (cbk_shiftVec i₀ K) ≤ r := by omega
  have hKr : K < K + r := by omega
  refine ⟨ocd_innerEdgeFinset (boxVertInclLE d hKr.le), t.image (innerEdgeLE d hKr.le),
    t'.image (cbk_shiftEdge (cbk_shiftVec i₀ K) hvr), fwm_realised_box_mono hKr.le rfl, ?_, ?_, ?_,
    ?_⟩
  · rw [← ofAdd_neg, neg_neg]
    exact cbk_shifted_realised _ hvr t'
  · intro e he hmem
    obtain ⟨eb, _, rfl⟩ := Finset.mem_image.mp he
    rw [ocd_mem_innerEdgeFinset] at hmem
    exact cbk_shiftEdge_not_range (hv := hvr) i₀ eb hmem
  · intro ψ _
    rw [← cbk_innerRestrict_preimage hKr.le t]
    refine (cbk_condBcProb_innerRestrict_le hK hKr hp hp1 (by norm_num : (1 : ℝ) ≤ 2) ψ
      (cdc_boxMultiOpenEvent_isIncreasing K t)).trans (le_of_eq ?_)
    rw [← cbk_nearMass_eq_sum K t hp hp1]
  · rw [← cdc_multiOpenEvent_image_eq_boxRestrict (K + r), ← cbk_shifted_realised _ hvr t',
      ← ftb_fmu_eq_cdc_multiOpen]
    refine (fwm_wired_domain_monotone_of_realised
      (N := K + (flc_vrad (cbk_shiftVec i₀ K) + 1)) (m := K + r) (by omega) _
      (cbk_shifted_realised (r := flc_vrad (cbk_shiftVec i₀ K) + 1) _ (Nat.le_succ _) t')
      hp hp1).trans ?_
    have hsq := flc_squeeze_lower (cbk_shiftVec i₀ K) K t' hp hp1 K le_rfl hK
    rw [lmc_transBoxMass_eq_centred _ K t' hp hp1 K le_rfl] at hsq
    exact hsq

-- For `d ≥ 1` the analytic cap of `DisjointBoxFactorization` holds.
example (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    dgf_DisjointBoxAnalyticCap (d := d) hp hp1 := by
  classical
  intro P N hreal
  have hNK : N ≤ max N 1 := le_max_left _ _
  have hK : 1 ≤ max N 1 := le_max_right _ _
  generalize max N 1 = K at hNK hK
  refine ⟨Multiplicative.ofAdd (-cbk_shiftVec ⟨0, hd⟩ K),
    K + (flc_vrad (cbk_shiftVec (⟨0, hd⟩ : Fin d) K) + 1) - N, fun T hT T' hT' => ?_⟩
  rw [show N + (K + (flc_vrad (cbk_shiftVec (⟨0, hd⟩ : Fin d) K) + 1) - N)
    = K + (flc_vrad (cbk_shiftVec (⟨0, hd⟩ : Fin d) K) + 1) by omega]
  obtain ⟨t₀, ht₀⟩ := hreal T hT
  obtain ⟨t₀', ht₀'⟩ := hreal T' hT'
  obtain ⟨F, tT, tT', h1, h2, h3, h4, h5⟩ := wired_pair_data ⟨0, hd⟩ hK le_rfl hp hp1
    (t₀.image (innerEdgeLE d hNK)) (t₀'.image (innerEdgeLE d hNK))
  rw [← fwm_realised_box_mono hNK ht₀] at h1 h4
  rw [← fwm_realised_box_mono hNK ht₀'] at h2 h5
  exact ⟨F, tT, tT', boundaryCliqueGraph (boxBoundary d _), inferInstance, h1, h2, h3, le_rfl,
    fun ψ hψ => (h4 ψ hψ).trans (fwm_wired_domain_monotone_of_realised hNK t₀ ht₀ hp hp1),
    h5.trans (fwm_wired_domain_monotone_of_realised hNK t₀' ht₀' hp hp1)⟩

-- For `d ≥ 1` the conditional product cap of `FKDisjointBoxReduce` holds.
example (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    fdb_BoxConditionalProductCap (d := d) hp hp1 := by
  classical
  intro P N hreal
  have hNK : N ≤ max N 1 := le_max_left _ _
  have hK : 1 ≤ max N 1 := le_max_right _ _
  generalize max N 1 = K at hNK hK
  refine ⟨Multiplicative.ofAdd (-cbk_shiftVec ⟨0, hd⟩ K), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop
    (K + (flc_vrad (cbk_shiftVec (⟨0, hd⟩ : Fin d) K) + 1))] with m hm T hT T' hT'
  obtain ⟨t₀, ht₀⟩ := hreal T hT
  obtain ⟨t₀', ht₀'⟩ := hreal T' hT'
  obtain ⟨F, tT, tT', h1, h2, h3, h4, h5⟩ := wired_pair_data ⟨0, hd⟩ hK hm hp hp1
    (t₀.image (innerEdgeLE d hNK)) (t₀'.image (innerEdgeLE d hNK))
  rw [← fwm_realised_box_mono hNK ht₀] at h1 h4
  rw [← fwm_realised_box_mono hNK ht₀'] at h2 h5
  exact ⟨F, cdc_boxMultiOpenEvent m tT, cdc_boxMultiOpenEvent m tT',
    boundaryCliqueGraph (boxBoundary d m), inferInstance,
    dgf_cross_eq_boxRestrict_inter m _ T T' tT tT' h1 h2,
    (continuous_boxRestrict d m).measurable MeasurableSet.of_discrete,
    (continuous_boxRestrict d m).measurable MeasurableSet.of_discrete,
    cdc_boxMultiOpenEvent_isIncreasing m tT, dgf_boxMultiOpen_dependsOnOutside m F tT' h3, le_rfl,
    measureReal_nonneg,
    fun ψ hψ => (h4 ψ hψ).trans (fwm_wired_domain_monotone_of_realised hNK t₀ ht₀ hp hp1),
    h5.trans (fwm_wired_domain_monotone_of_realised hNK t₀' ht₀' hp hp1)⟩

end PhyslibExtTest.StatisticalMechanics.RandomCluster.CrossBoxGeneralKeystone
