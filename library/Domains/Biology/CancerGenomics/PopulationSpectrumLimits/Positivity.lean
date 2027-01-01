/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Survival

/-!
# Positive limiting weight on survival

For square integrable offspring, a fixed point in `[0,1)` of the offspring
generating function gives expected geometric sum one, with one term per child.
Two distinct such points would force at most one child almost surely, which
is impossible for an offspring mean above one.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.PopulationSpectrumLimits

noncomputable section

variable {u : PMF ℕ} {a r : ℝ}

private def seriesAt (x : ℝ) (k : ℕ) := ∑ i ∈ Finset.range k, x ^ i

private theorem seriesAt_mean (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (he : (∫ k, x ^ k ∂u.toMeasure) = x) :
    Integrable (seriesAt x) u.toMeasure ∧ (∫ k, seriesAt x k ∂u.toMeasure) = 1 := by
  have hi : Integrable (seriesAt x) u.toMeasure := by
    apply (hk.integrable (by norm_num)).mono_nonneg measurable_from_nat.aestronglyMeasurable
    · exact ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg hx _
    · filter_upwards with k
      exact (Finset.sum_le_sum (s := Finset.range k) (fun i _ ↦ pow_le_one₀ hx hx'.le
        (n := i))).trans_eq (by simp)
  have hp : Integrable (fun k : ℕ ↦ x ^ k) u.toMeasure :=
    (integrable_const (1 : ℝ)).mono_nonneg measurable_from_nat.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ pow_nonneg hx _) (ae_of_all _ fun _ ↦ pow_le_one₀ hx hx'.le)
  refine ⟨hi, mul_left_cancel₀ (sub_pos.mpr hx').ne' ?_⟩
  rw [← integral_const_mul]
  unfold seriesAt
  simp_rw [mul_neg_geom_sum]
  rw [integral_sub (integrable_const _) hp, he]
  simp

/-- For square integrable offspring with mean above one, two ordered fixed
points in `[0,1)` of the offspring generating function coincide. -/
public theorem fixed_unique (hm : 1 < offspringMean u)
    (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y < 1) (fx : (∫ k, x ^ k ∂u.toMeasure) = x)
    (fy : (∫ k, y ^ k ∂u.toMeasure) = y) : x = y := by
  obtain ⟨hi, he⟩ := seriesAt_mean hk hx (hxy.trans_lt hy) fx
  obtain ⟨hj, hf⟩ := seriesAt_mean hk (hx.trans hxy) hy fy
  have hs (k : ℕ) (i : ℕ) (_ : i ∈ Finset.range k) : x ^ i ≤ y ^ i :=
    pow_le_pow_left₀ hx hxy _
  have hz : (∫ k, seriesAt y k - seriesAt x k ∂u.toMeasure) = 0 := by
    rw [integral_sub hj hi, hf, he, sub_self]
  have ha := (integral_eq_zero_iff_of_nonneg
    (f := fun k ↦ seriesAt y k - seriesAt x k)
    (fun k ↦ sub_nonneg.mpr (Finset.sum_le_sum (hs k))) (hj.sub hi)).mp hz
  by_contra hne
  have hb : ∀ᵐ k : ℕ ∂u.toMeasure, (k : ℝ) ≤ 1 := by
    filter_upwards [ha] with k hk'
    have hle : k ≤ 1 := by
      by_contra! hl
      have hlt : seriesAt x k < seriesAt y k :=
        Finset.sum_lt_sum (hs k) ⟨1, Finset.mem_range.mpr hl, by simpa using lt_of_le_of_ne hxy hne⟩
      exact hlt.ne' (sub_eq_zero.mp hk')
    exact_mod_cast hle
  have hb' := integral_mono_ae (hk.integrable (by norm_num)) (integrable_const _) hb
  rw [offspring_integral hk, integral_const, probReal_univ, one_smul] at hb'
  exact hm.not_ge hb'

/-- Under positive lifetime rate, offspring mean above one and square integrable
offspring, the generation limit at the growth rate is almost surely strictly
positive on the event that at every positive time at least one individual is alive. -/
public theorem positive_on_survival (ha : 0 < a) (hm : 1 < offspringMean u)
    (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure) :
    ∀ᵐ ω ∂noiseLaw u, Survives a ω → 0 < generationLimit a (growthRate a u) ω := by
  let r := growthRate a u
  have hr : 0 < r := mul_pos ha (sub_pos.mpr hm)
  have he : offspringMean u * a = a + r := by unfold r growthRate; ring
  obtain ⟨hw, _, hmean⟩ := generation_limit ha hr he hk
  let E := dies a r
  let Z := {ω | generationLimit a r ω = 0}
  have hmZ : MeasurableSet Z :=
    measurableSet_eq_fun (measurable_generationLimit a r) measurable_const
  have hlt : (noiseLaw u).real Z < 1 := by
    refine lt_of_le_of_ne measureReal_le_one ?_
    intro hz
    have hc : (noiseLaw u) Zᶜ = 0 := by
      rw [← measureReal_eq_zero_iff, probReal_compl_eq_one_sub hmZ, hz, sub_self]
    have hzero : generationLimit a r =ᵐ[noiseLaw u] 0 := ae_iff.mpr hc
    simp only [integral_congr_ae hzero, Pi.zero_apply, integral_zero] at hmean
    exact zero_ne_one hmean
  have hsub : E ≤ᵐ[noiseLaw u] Z := by
    filter_upwards [hw] with w h
    intro hd
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr' (show
      ∀ᶠ n in atTop, (0 : ℝ) = weight a r n w from hd.mono fun _ hn ↦ hn.symm))
  have hle : (noiseLaw u).real E ≤ (noiseLaw u).real Z :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have heq := fixed_unique hm hk measureReal_nonneg hle hlt (dies_fixed u a r) (zero_fixed hw)
  have heq' : noiseLaw u E = noiseLaw u Z :=
    (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp heq
  have hsame := ae_eq_of_ae_subset_of_measure_ge hsub heq'.ge
    (measurable_dies a r).nullMeasurableSet (measure_ne_top _ _)
  filter_upwards [hsame, zero_children hw] with w h hw' hs
  exact lt_of_le_of_ne hw'.1 (fun hz ↦ not_survives_of_dies
    (show w ∈ E from (show w ∈ E ↔ w ∈ Z from h).mpr hz.symm) hs)

end

end Domains.Biology.CancerGenomics.PopulationSpectrumLimits
