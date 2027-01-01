/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.StatisticalMechanics.RandomCluster.ErgodicOfUpperDecay
public import PhyslibExt.StatisticalMechanics.RandomCluster.TranslationInvarianceFromHomogeneity
public import PhyslibExt.StatisticalMechanics.RandomCluster.MonotoneVolumeLimit
public import PhyslibExt.StatisticalMechanics.RandomCluster.MonotoneWeakLimit

/-!
# Ergodicity of the `q = 2` infinite-volume measures from far-box product domination

If for every large box the infinite-volume mass of `O_T ∩ g⁻¹O_{T'}` is, up to `δ`, at most the
product of the box masses of `O_T` and `O_{T'}` for a suitable translation `g`, the infinite-volume
measure has upper decay of multi-open correlations and is ergodic.

## i. Overview

Masses and products of masses of multi-open events under the box measures converge to the
infinite-volume values, uniformly over a finite family (`ftb_exists_common_box_wired`). The wired
infinite-volume measure lies below the wired box measures on increasing events. Hence a far-box
product domination (`ftb_FarBoxProductDom`, or its finite-box form
`ftb_FiniteBoxDisjointProductDom`) gives `fmu_UpperDecay`, and with FKG ergodicity.

The finite-box form compares with the masses in `Λ_N` only for edge sets realized in `Λ_N`, since
the box measure on `Λ_N` closes every edge outside `Λ_N`. The far-box form asks for its bound in all
large boxes, not in every box. Both are **hypotheses** here; the `..._dirac` lemmas only show that
the point mass on the all-open configuration satisfies them. For `d ≥ 1` the wired `q = 2` measures
satisfy both forms, by `cbk_wiredDisjointBoxFactorise_ge1`, and the free ones satisfy the far-box
form, by `freeInfiniteVolume_pairMixing_q2`. For `d = 0` the only translation is the identity, and
all three statements fail.

## ii. Key results

- `ftb_fmu_eq_cdc_multiOpen` : the two definitions of multi-open events agree.
- `ftb_upperDecay_of_farBoxProductDom_wired`, `ftb_upperDecay_of_farBoxProductDom_free` : upper
  decay from far-box product domination.
- `ftb_wiredIV_isErgodic_of_farBoxProductDom`, `ftb_freeIV_isErgodic_of_farBoxProductDom` :
  ergodicity.

## iii. Table of contents

- A. Multi-open events in boxes
- B. Uniform approximation by one box
- C. Far-box product domination
- D. Ergodicity

## iv. References

- G. Grimmett, *The Random-Cluster Model*, Springer (2006), Theorem 4.19.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open StatMech.ConfigSpace StatMech.Lattice
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace StatMech

namespace FK

open ConfigSpace

variable {d : ℕ}

/-! ## A. Multi-open events in boxes -/

lemma ftb_fmu_eq_cdc_multiOpen (T : Finset (Sym2 (Site d))) :
    fmu_multiOpen T = cdc_multiOpenEvent T := rfl

lemma ftb_boxMass_multiOpen_tendsto_wired (T : Finset (Sym2 (Site d)))
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    Tendsto (fun m => (wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T)) atTop
      (𝓝 ((wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T))) := by
  obtain ⟨N, t, hTt⟩ := cdc_finset_in_box T
  rw [ftb_fmu_eq_cdc_multiOpen, hTt]
  exact cdc_wired_multiOpenEvent_tendsto N t hp hp1

lemma ftb_boxMass_multiOpen_tendsto_free (T : Finset (Sym2 (Site d)))
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    Tendsto (fun m => (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T)) atTop
      (𝓝 ((freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T))) := by
  obtain ⟨N, t, hTt⟩ := cdc_finset_in_box T
  rw [ftb_fmu_eq_cdc_multiOpen, hTt]
  exact cdc_free_multiOpenEvent_tendsto N t hp hp1

lemma ftb_boxProd_multiOpen_tendsto_wired (T T' : Finset (Sym2 (Site d)))
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    Tendsto (fun m => (wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T)
        * (wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T')) atTop
      (𝓝 ((wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T)
        * (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T'))) :=
  (ftb_boxMass_multiOpen_tendsto_wired T hp hp1).mul (ftb_boxMass_multiOpen_tendsto_wired T' hp hp1)

lemma ftb_boxProd_multiOpen_tendsto_free (T T' : Finset (Sym2 (Site d)))
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    Tendsto (fun m => (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T)
        * (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T')) atTop
      (𝓝 ((freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T)
        * (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T'))) :=
  (ftb_boxMass_multiOpen_tendsto_free T hp hp1).mul (ftb_boxMass_multiOpen_tendsto_free T' hp hp1)

lemma ftb_iv_le_box_multiOpen_wired {N m : ℕ} (hNm : N ≤ m)
    (t : Finset (Sym2 (boxVerts d N))) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))).real
          (fmu_multiOpen (t.image (edgeIncl d N)))
      ≤ (wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d)))).real
            (fmu_multiOpen (t.image (edgeIncl d N))) := by
  rw [ftb_fmu_eq_cdc_multiOpen, cdc_multiOpenEvent_image_eq_boxRestrict,
    fkWiredLimit_wiredInfiniteVolume_eq N hp hp1 (cdc_boxMultiOpenEvent_isIncreasing N t)]
  exact fk_wired_limit_le N m hNm hp hp1 (cdc_boxMultiOpenEvent N t)

lemma ftb_multiOpen_inter (s₁ s₂ : Finset (Sym2 (Site d))) :
    fmu_multiOpen s₁ ∩ fmu_multiOpen s₂ = fmu_multiOpen (s₁ ∪ s₂) := by
  ext ω
  simp only [fmu_multiOpen, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
  constructor
  · rintro ⟨h1, h2⟩ e (he | he)
    · exact h1 e he
    · exact h2 e he
  · intro h; exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩

lemma ftb_cross_eq_multiOpen (g : Multiplicative (Site d)) (T T' : Finset (Sym2 (Site d))) :
    fmu_multiOpen T ∩
        (shift g : ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d)))
          ⁻¹' fmu_multiOpen T'
      = fmu_multiOpen (T ∪ T'.image (fun e => g⁻¹ • e)) := by
  rw [fmu_shift_multiOpen g T', ftb_multiOpen_inter]

lemma ftb_iv_le_box_multiOpen_wired_eventually (s : Finset (Sym2 (Site d)))
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∀ᶠ m in atTop,
      (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen s)
        ≤ (wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen s) := by
  obtain ⟨N, t, hst⟩ := cdc_finset_in_box s
  rw [Filter.eventually_atTop]
  refine ⟨N, fun m hm => ?_⟩
  rw [hst]
  exact ftb_iv_le_box_multiOpen_wired hm t hp hp1

/-! ## B. Uniform approximation by one box -/

/-- Let `O_T = fmu_multiOpen T`, and use real-valued masses (`Measure.real`). If the box products
`(μbox m).real O_T * (μbox m).real O_{T'}` converge to `μ.real O_T * μ.real O_{T'}` as `m → ∞`
for all finite edge sets `T, T'`, then for every finite family `P` and every `δ > 0` these products
are `δ`-close for all `T, T' ∈ P` at once, for all large `m`. -/
private lemma ftb_eventually_common_box_of_tendsto
    {μbox : ℕ → Measure (ConfigSpace (Sym2 (Site d)))} {μ : Measure (ConfigSpace (Sym2 (Site d)))}
    (htend : ∀ T T' : Finset (Sym2 (Site d)),
      Tendsto (fun m => (μbox m).real (fmu_multiOpen T) * (μbox m).real (fmu_multiOpen T')) atTop
        (𝓝 (μ.real (fmu_multiOpen T) * μ.real (fmu_multiOpen T'))))
    (P : Finset (Finset (Sym2 (Site d)))) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in atTop, ∀ T ∈ P, ∀ T' ∈ P,
      |(μbox m).real (fmu_multiOpen T) * (μbox m).real (fmu_multiOpen T')
        - μ.real (fmu_multiOpen T) * μ.real (fmu_multiOpen T')| < δ := by
  rw [Filter.eventually_all_finset P]
  intro T _
  rw [Filter.eventually_all_finset P]
  intro T' _
  simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (htend T T') δ hδ

lemma ftb_exists_common_box_wired (P : Finset (Finset (Sym2 (Site d))))
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ T ∈ P, ∀ T' ∈ P,
      |(wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T)
        * (wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T')
        - (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
              : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T)
          * (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
              : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T')| < δ := by
  exact (ftb_eventually_common_box_of_tendsto
    (fun T T' => ftb_boxProd_multiOpen_tendsto_wired T T' hp hp1) P hδ).exists

lemma ftb_exists_common_box_free (P : Finset (Finset (Sym2 (Site d))))
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ T ∈ P, ∀ T' ∈ P,
      |(freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T)
        * (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T')
        - (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
              : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T)
          * (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
              : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T')| < δ := by
  exact (ftb_eventually_common_box_of_tendsto
    (fun T T' => ftb_boxProd_multiOpen_tendsto_free T T' hp hp1) P hδ).exists

/-! ## C. Far-box product domination -/

/-- For every finite family of finite edge sets and every `δ > 0`, for all large `m`, some
translation `g`, which may depend on `m`, satisfies
`μ(O_T ∩ g⁻¹O_{T'}) ≤ μ_m(O_T) μ_m(O_{T'}) + δ` for all `T, T'` in the family. -/
def ftb_FarBoxProductDom {p : ℝ} (_hp : 0 < p) (_hp1 : p < 1)
    (μbox : ℕ → Measure (ConfigSpace (Sym2 (Site d))))
    (μ : Measure (ConfigSpace (Sym2 (Site d)))) : Prop :=
  ∀ (P : Finset (Finset (Sym2 (Site d)))) (δ : ℝ), 0 < δ →
    ∀ᶠ m in atTop, ∃ g : Multiplicative (Site d), ∀ T ∈ P, ∀ T' ∈ P,
      μ.real (fmu_multiOpen T ∩
          (shift g : ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d)))
            ⁻¹' fmu_multiOpen T')
        ≤ (μbox m).real (fmu_multiOpen T) * (μbox m).real (fmu_multiOpen T') + δ

/-- For every finite family of finite edge sets realized in `Λ_N`, some translation `g` satisfies,
for all large `m`, `μ_m(O_T ∩ g⁻¹O_{T'}) ≤ μ_N(O_T) μ_N(O_{T'})` for all `T, T'` in the family. -/
def ftb_FiniteBoxDisjointProductDom {p : ℝ} (_hp : 0 < p) (_hp1 : p < 1)
    (μbox : ℕ → Measure (ConfigSpace (Sym2 (Site d)))) : Prop :=
  ∀ (P : Finset (Finset (Sym2 (Site d)))) (N : ℕ),
    (∀ T ∈ P, ∃ t : Finset (Sym2 (boxVerts d N)), T = t.image (edgeIncl d N)) →
    ∃ g : Multiplicative (Site d), ∀ᶠ m in atTop, ∀ T ∈ P, ∀ T' ∈ P,
      (μbox m).real (fmu_multiOpen T ∩
          (shift g : ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d)))
            ⁻¹' fmu_multiOpen T')
        ≤ (μbox N).real (fmu_multiOpen T) * (μbox N).real (fmu_multiOpen T')

lemma ftb_farBoxProductDom_of_finiteBox_wired {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hfin : ftb_FiniteBoxDisjointProductDom hp hp1
      (fun m => (wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))))) :
    ftb_FarBoxProductDom hp hp1
      (fun m => (wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))))
      (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))) := by
  classical
  intro P δ hδ
  have hreal : ∀ᶠ N in atTop, ∀ T ∈ P,
      ∃ t : Finset (Sym2 (boxVerts d N)), T = t.image (edgeIncl d N) := by
    rw [Filter.eventually_all_finset P]
    intro T _
    obtain ⟨N₀, t, ht⟩ := cdc_finset_in_box T
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    refine ⟨t.image (innerEdgeLE d hN), ?_⟩
    rw [ht, Finset.image_image]
    exact Finset.image_congr fun e _ => (edgeIncl_innerEdgeLE d hN e).symm
  filter_upwards [hreal] with N hN
  obtain ⟨g, hg⟩ := hfin P N hN
  refine ⟨g, ?_⟩
  intro T hT T' hT'
  have hivle : ∀ᶠ m in atTop,
      (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d)))).real
          (fmu_multiOpen T ∩
            (shift g : ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d)))
              ⁻¹' fmu_multiOpen T')
        ≤ (wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real
            (fmu_multiOpen T ∩
              (shift g : ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d)))
                ⁻¹' fmu_multiOpen T') := by
    have := ftb_iv_le_box_multiOpen_wired_eventually (T ∪ T'.image (fun e => g⁻¹ • e)) hp hp1
    rw [← ftb_cross_eq_multiOpen g T T'] at this
    exact this
  obtain ⟨m, hivlem, hgm⟩ := (hivle.and hg).exists
  calc (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d)))).real
          (fmu_multiOpen T ∩
            (shift g : ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d)))
              ⁻¹' fmu_multiOpen T')
      ≤ (wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real
            (fmu_multiOpen T ∩
              (shift g : ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d)))
                ⁻¹' fmu_multiOpen T') := hivlem
    _ ≤ (wiredFiniteMeasure d N hp hp1 (by norm_num : (0 : ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T)
          * (wiredFiniteMeasure d N hp hp1 (by norm_num : (0 : ℝ) < 2)
              : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T') := hgm T hT T' hT'
    _ ≤ (wiredFiniteMeasure d N hp hp1 (by norm_num : (0 : ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T)
          * (wiredFiniteMeasure d N hp hp1 (by norm_num : (0 : ℝ) < 2)
              : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T') + δ := by linarith

/-- Let `0 < p < 1`, let `O_T = fmu_multiOpen T`, and use real-valued masses (`Measure.real`).
If the box products `(μbox m).real O_T * (μbox m).real O_{T'}` converge to
`μ.real O_T * μ.real O_{T'}` as `m → ∞` for all finite edge sets `T, T'`, and
`ftb_FarBoxProductDom hp hp1 μbox μ` holds, then `μ` has upper decay of multi-open correlations
(`fmu_UpperDecay`). -/
private lemma ftb_upperDecay_of_tendsto_of_farBoxProductDom {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {μbox : ℕ → Measure (ConfigSpace (Sym2 (Site d)))} {μ : Measure (ConfigSpace (Sym2 (Site d)))}
    (hdom : ftb_FarBoxProductDom hp hp1 μbox μ)
    (htend : ∀ T T' : Finset (Sym2 (Site d)),
      Tendsto (fun m => (μbox m).real (fmu_multiOpen T) * (μbox m).real (fmu_multiOpen T')) atTop
        (𝓝 (μ.real (fmu_multiOpen T) * μ.real (fmu_multiOpen T')))) :
    fmu_UpperDecay (G := Multiplicative (Site d)) μ := by
  intro P δ hδ
  obtain ⟨m, hm, g, hg⟩ := ((ftb_eventually_common_box_of_tendsto htend P (half_pos hδ)).and
    (hdom P (δ / 2) (half_pos hδ))).exists
  refine ⟨g, ?_⟩
  intro T hT T' hT'
  have hgTT' := hg T hT T' hT'
  have hboxle := (abs_lt.mp (hm T hT T' hT')).2
  linarith

lemma ftb_upperDecay_of_farBoxProductDom_wired {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hdom : ftb_FarBoxProductDom hp hp1
      (fun m => (wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))))
      (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d))))) :
    fmu_UpperDecay (G := Multiplicative (Site d))
      (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))) := by
  exact ftb_upperDecay_of_tendsto_of_farBoxProductDom hp hp1 hdom
    (fun T T' => ftb_boxProd_multiOpen_tendsto_wired T T' hp hp1)

lemma ftb_upperDecay_of_farBoxProductDom_free {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hdom : ftb_FarBoxProductDom hp hp1
      (fun m => (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))))
      (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d))))) :
    fmu_UpperDecay (G := Multiplicative (Site d))
      (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))) := by
  exact ftb_upperDecay_of_tendsto_of_farBoxProductDom hp hp1 hdom
    (fun T T' => ftb_boxProd_multiOpen_tendsto_free T T' hp hp1)

/-! ## D. Ergodicity -/

lemma ftb_wiredIV_isErgodic_of_farBoxProductDom {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hdom : ftb_FarBoxProductDom hp hp1
      (fun m => (wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))))
      (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d))))) :
    IsErgodic (G := Multiplicative (Site d))
      (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))) :=
  fmu_wiredIV_isErgodic_of_upperDecay hp hp1
    (ftb_upperDecay_of_farBoxProductDom_wired hp hp1 hdom)

lemma ftb_wiredIV_isErgodic_of_finiteBoxDisjointProductDom {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hfin : ftb_FiniteBoxDisjointProductDom hp hp1
      (fun m => (wiredFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))))) :
    IsErgodic (G := Multiplicative (Site d))
      (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))) :=
  ftb_wiredIV_isErgodic_of_farBoxProductDom hp hp1
    (ftb_farBoxProductDom_of_finiteBox_wired hp hp1 hfin)

lemma ftb_freeIV_fkg_multiOpen {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (s₁ s₂ : Finset (Sym2 (Site d))) :
    (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen s₁)
      * (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen s₂)
      ≤ (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d)))).real
            (fmu_multiOpen s₁ ∩ fmu_multiOpen s₂) := by
  classical
  obtain ⟨N, t, ht⟩ := cdc_finset_in_box (s₁ ∪ s₂)
  set t₁ := t.filter (fun eb => edgeIncl d N eb ∈ s₁) with ht1
  set t₂ := t.filter (fun eb => edgeIncl d N eb ∈ s₂) with ht2
  have hsplit : ∀ (sᵢ : Finset (Sym2 (Site d))) (tᵢ : Finset (Sym2 (boxVerts d N))),
      tᵢ = t.filter (fun eb => edgeIncl d N eb ∈ sᵢ) →
      (sᵢ ⊆ s₁ ∪ s₂) → sᵢ = tᵢ.image (edgeIncl d N) := by
    intro sᵢ tᵢ htᵢ hsub
    ext e
    simp only [htᵢ, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro he
      have : e ∈ s₁ ∪ s₂ := hsub he
      rw [ht, Finset.mem_image] at this
      obtain ⟨eb, heb, rfl⟩ := this
      exact ⟨eb, ⟨heb, he⟩, rfl⟩
    · rintro ⟨eb, ⟨_, hin⟩, rfl⟩; exact hin
  have h1 : s₁ = t₁.image (edgeIncl d N) := hsplit s₁ t₁ ht1 Finset.subset_union_left
  have h2 : s₂ = t₂.image (edgeIncl d N) := hsplit s₂ t₂ ht2 Finset.subset_union_right
  have e1 : fmu_multiOpen s₁ = boxRestrict d N ⁻¹' (cdc_boxMultiOpenEvent N t₁) := by
    rw [ftb_fmu_eq_cdc_multiOpen, h1, cdc_multiOpenEvent_image_eq_boxRestrict]
  have e2 : fmu_multiOpen s₂ = boxRestrict d N ⁻¹' (cdc_boxMultiOpenEvent N t₂) := by
    rw [ftb_fmu_eq_cdc_multiOpen, h2, cdc_multiOpenEvent_image_eq_boxRestrict]
  rw [e1, e2]
  exact ivp_iv_fkg N hp hp1 (cdc_boxMultiOpenEvent_isIncreasing N t₁)
    (cdc_boxMultiOpenEvent_isIncreasing N t₂)

lemma ftb_freeIV_isErgodic_of_farBoxProductDom {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hdom : ftb_FarBoxProductDom hp hp1
      (fun m => (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))))
      (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d))))) :
    IsErgodic (G := Multiplicative (Site d))
      (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))) := by
  set μ := (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
    : Measure (ConfigSpace (Sym2 (Site d)))) with hμdef
  have hμ : IsTranslationInvariant (G := Multiplicative (Site d)) μ :=
    bdp_freeIV_isTranslationInvariant hp hp1
  have hup := ftb_upperDecay_of_farBoxProductDom_free hp hp1 hdom
  refine fmu_freeIV_isErgodic_of_pairMixing hp hp1 ?_
  intro P δ hδ
  obtain ⟨g, hg⟩ := hup P (δ / 2) (by linarith)
  refine ⟨g, ?_⟩
  intro T hT T' hT'
  have hlow : μ.real (fmu_multiOpen T) * μ.real (fmu_multiOpen T')
      ≤ μ.real (fmu_multiOpen T ∩
          (shift g : ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d)))
            ⁻¹' fmu_multiOpen T') := by
    rw [fmu_shift_multiOpen g T']
    have hfkg := ftb_freeIV_fkg_multiOpen hp hp1 T (T'.image (fun e => g⁻¹ • e))
    have htrans : μ.real (fmu_multiOpen (T'.image (fun e => g⁻¹ • e)))
        = μ.real (fmu_multiOpen T') := by
      rw [← fmu_shift_multiOpen g T']
      exact fmc_real_preimage_shift hμ g (fmu_multiOpen_measurable T')
    rw [htrans] at hfkg
    exact hfkg
  have hup' := hg T hT T' hT'
  rw [abs_of_nonneg (by linarith)]
  linarith

lemma ftb_farBoxProductDom_dirac {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ftb_FarBoxProductDom hp hp1
      (fun _ => (Measure.dirac (fun _ : Sym2 (Site d) => true)))
      (Measure.dirac (fun _ : Sym2 (Site d) => true)) := by
  intro P δ hδ
  refine Filter.Eventually.of_forall fun m => ⟨1, ?_⟩
  intro T hT T' hT'
  simp [Measure.real, fmu_multiOpen, hδ.le]

lemma ftb_finiteBoxDisjointProductDom_dirac {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ftb_FiniteBoxDisjointProductDom hp hp1
      (fun _ => (Measure.dirac (fun _ : Sym2 (Site d) => true))) := by
  intro P N _
  refine ⟨1, Filter.Eventually.of_forall (fun m => ?_)⟩
  intro T hT T' hT'
  simp [Measure.real, fmu_multiOpen]

end FK

end StatMech
