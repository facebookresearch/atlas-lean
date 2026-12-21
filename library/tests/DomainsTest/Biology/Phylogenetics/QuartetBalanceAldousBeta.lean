/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.QuartetBalanceAldousBeta
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Tests for the quartet balance limit law
-/

namespace DomainsTest.Biology.Phylogenetics.QuartetBalanceAldousBeta

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
open WantedExt.Biology.QuartetBalanceAldousBetaWanted
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein (wasserstein)

private lemma beta_one_one :
    betaMeasure 1 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  have h : betaPDF 1 1 = (Set.Ioo (0 : ℝ) 1).indicator 1 := by
    funext t
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
    · norm_num [betaPDF, betaPDFReal, beta, ht.1, ht.2, Set.indicator_of_mem ht]
    · have ht' : ¬(0 < t ∧ t < 1) := ht
      norm_num [betaPDF, betaPDFReal, ht', Set.indicator_of_notMem ht]
  rw [betaMeasure, h, withDensity_indicator_one measurableSet_Ioo]

private lemma dirac_zero_not_fixed : ¬ IsQuartetFixedPoint (diracProba (0 : ℝ)) 0 := by
  intro h
  let : IsProbabilityMeasure (betaMeasure 1 1) :=
    isProbabilityMeasureBeta (by norm_num) (by norm_num)
  let g (t : ℝ) := quartetFixedMap 0 (t, 0, 0)
  have hg : Continuous g := by unfold g quartetFixedMap; fun_prop
  have hF : Measurable (quartetFixedMap 0) := by unfold quartetFixedMap; fun_prop
  have he := h.1
  simp only [zero_add] at he
  change Measure.map (quartetFixedMap 0)
    ((betaMeasure 1 1).prod ((Measure.dirac (0 : ℝ)).prod (Measure.dirac (0 : ℝ)))) =
      Measure.dirac 0 at he
  rw [Measure.dirac_prod_dirac, Measure.prod_dirac,
    Measure.map_map hF measurable_prodMk_right] at he
  have hmap : Measure.map g (betaMeasure 1 1) = Measure.dirac 0 := he
  have hz : ∀ᵐ t ∂betaMeasure 1 1, g t ∈ ({0} : Set ℝ) := by
    refine (ae_map_iff hg.measurable.aemeasurable (measurableSet_singleton 0)).1 ?_
    rw [hmap, ae_dirac_eq, Filter.eventually_pure]
  let U := {t | g t ≠ 0} ∩ Set.Ioo (0 : ℝ) 1
  have hU : IsOpen U :=
    (isClosed_singleton.isOpen_compl.preimage hg).inter isOpen_Ioo
  have ht : (1 / 2 : ℝ) ∈ U := by
    refine ⟨?_, by norm_num⟩
    change quartetFixedMap 0 ((1 : ℝ) / 2, 0, 0) ≠ 0
    norm_num [quartetFixedMap, quartetFixedConst]
  have hzero : (betaMeasure 1 1) U = 0 :=
    measure_mono_null Set.inter_subset_left (by simpa only [ae_iff, Set.mem_singleton_iff] using hz)
  rw [beta_one_one, Measure.restrict_apply hU.measurableSet,
    Set.inter_eq_left.2 Set.inter_subset_right] at hzero
  exact (hU.measure_pos volume ⟨_, ht⟩).ne' hzero

/-- For the Yule model the two parity subsequences have a common limit, characterized by the
fixed-point equation with uniform split proportion and the two moment conditions. -/
example (Q : ℕ → ℝ → ℕ) (hQ : ∀ n, Measurable (Q n))
    (hbase : ∀ n, n ≤ 3 → ∀ᵐ x ∂betaMeasure 1 1, Q n x = 0)
    (hrec : ∀ n, 4 ≤ n →
      Measure.map (fun x => (Q n x : ℝ)) (betaMeasure 1 1) =
        Measure.sum fun i : ℕ =>
          aldousSplitMass 0 n i •
            Measure.map (fun p : ℝ × ℝ => p.1 + p.2 + quartetToll n i)
              ((Measure.map (fun x => (Q i x : ℝ)) (betaMeasure 1 1)).prod
                (Measure.map (fun x => (Q (n - i) x : ℝ)) (betaMeasure 1 1)))) :
    let _ : IsProbabilityMeasure (betaMeasure 1 1) :=
      isProbabilityMeasureBeta (by norm_num) (by norm_num)
    ∃ μ : ProbabilityMeasure ℝ,
      Tendsto (fun n : ℕ => wasserstein 2 (quartetLaw (betaMeasure 1 1) 0 Q (2 * n)) μ)
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => quartetLaw (betaMeasure 1 1) 0 Q (2 * n + 1)) atTop (𝓝 μ) ∧
      Measure.map (quartetFixedMap 0)
        ((betaMeasure 1 1).prod ((μ : Measure ℝ).prod (μ : Measure ℝ))) = (μ : Measure ℝ) ∧
      (∫ x, x ∂(μ : Measure ℝ)) = 0 ∧ Integrable (fun x => x ^ 2) (μ : Measure ℝ) ∧
      (∀ ν : ProbabilityMeasure ℝ, IsQuartetFixedPoint ν 0 → ν = μ) ∧
      μ ≠ diracProba 0 := by
  dsimp only
  let : IsProbabilityMeasure (betaMeasure 1 1) :=
    isProbabilityMeasureBeta (by norm_num) (by norm_num)
  obtain ⟨μ, hW, hweak, hfix, huniq⟩ :=
    tendsto_centeredQuartet_aldousBeta (betaMeasure 1 1) 0 le_rfl Q hQ hbase hrec
  have heven : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop.2 fun k => eventually_atTop.2 ⟨k, fun n hn => by omega⟩
  have hodd : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp heven
  refine ⟨μ, hW.comp heven, hweak.comp hodd, by simpa using hfix.1, hfix.2.1, hfix.2.2, huniq, ?_⟩
  rintro rfl
  exact dirac_zero_not_fixed hfix

end DomainsTest.Biology.Phylogenetics.QuartetBalanceAldousBeta
