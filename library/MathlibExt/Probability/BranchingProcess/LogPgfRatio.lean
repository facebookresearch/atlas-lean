/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.GaltonWatson
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import all MathlibExt.Probability.BranchingProcess.GaltonWatson
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The logarithmic slope of an offspring generating function

The secant slope at $1$ is the expectation of a finite geometric sum bounded by the
number of offspring. Finite mean therefore permits taking its limit inside the expectation.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace MathlibExt.Probability.GaltonWatson

private theorem tendsto_pgf_secant (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hfin : mean ν < ∞) :
    Tendsto (fun s => (pgf id ν s - 1) / (s - 1)) (𝓝[<] 1) (𝓝 (mean ν).toReal) := by
  have hmeas : AEMeasurable (fun k : ℕ => (k : ℝ≥0∞)) ν := measurable_from_nat.aemeasurable
  have hint := integrable_toReal_of_lintegral_ne_top hmeas hfin.ne
  have hmean := integral_toReal hmeas (ae_of_all ν fun k => (ENNReal.natCast_ne_top k).lt_top)
  simp only [ENNReal.toReal_natCast] at hint hmean
  change (∫ k : ℕ, (k : ℝ) ∂ν) = (mean ν).toReal at hmean
  rw [← hmean]
  have hlim : Tendsto (fun s => ∫ k, geom s k ∂ν) (𝓝[<] 1) (𝓝 (∫ k : ℕ, (k : ℝ) ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun k : ℕ => (k : ℝ))
      (.of_forall fun _ => measurable_from_nat.aestronglyMeasurable) _ hint
    · apply ae_of_all
      intro k
      have hc : Continuous (fun s : ℝ => ∑ j ∈ Finset.range k, s ^ j) := by fun_prop
      delta geom
      simpa using (hc.continuousWithinAt (x := 1) (s := Iio 1)).tendsto
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with s hs
      exact ae_of_all ν fun k => by
        rw [Real.norm_of_nonneg (geom_nonneg hs.1.le k)]
        exact geom_le ⟨hs.1.le, hs.2.le⟩ k
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with s hs
  rw [integral_geom ν ⟨hs.1.le, hs.2⟩, ← neg_sub (pgf id ν s) 1, ← neg_sub s 1, neg_div_neg_eq]

/-- **Logarithmic ratio of the offspring generating function near 1.**
For a probability law on $\mathbb{N}$ with generating function $f$ and finite mean $m>1$,
$\log f(s)/\log s$ tends to $m$ as $s$ approaches $1$ from below.

Source: [R. Lyons and Y. Peres, *Probability on Trees and Networks*
(§5.1, proof of the Seneta–Heyde theorem, p. 138)][lyonsPeres2026trees]. -/
public theorem tendsto_log_pgf_div_log (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hsuper : 1 < mean ν) (hfin : mean ν < ∞) :
    Tendsto (fun s : ℝ => Real.log (pgf id ν s) / Real.log s) (𝓝[<] 1) (𝓝 (mean ν).toReal) := by
  have hsec := tendsto_pgf_secant ν hfin
  have hder : HasDerivWithinAt (pgf id ν) (mean ν).toReal (Iio 1) 1 := by
    apply (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).2
    simpa only [funext (slope_def_field (pgf id ν) 1), pgf_one] using hsec
  have hpos := hsec.eventually_const_lt (ENNReal.toReal_pos (zero_lt_one.trans hsuper).ne' hfin.ne)
  have hlt : ∀ᶠ s in 𝓝[<] (1 : ℝ), pgf id ν s < 1 := by
    filter_upwards [self_mem_nhdsWithin, hpos] with s hs hp
    exact sub_neg.mp (by simpa using (lt_div_iff_of_neg (sub_neg.mpr (mem_Iio.mp hs))).mp hp)
  have hf : Tendsto (pgf id ν) (𝓝[<] 1) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hder.continuousWithinAt.tendsto, hlt⟩
  have hlog : Tendsto (fun s : ℝ => Real.log s / (s - 1)) (𝓝[<] 1) (𝓝 1) := by
    simpa [funext (slope_def_field Real.log 1)] using
      ((Real.hasDerivAt_log one_ne_zero).tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1))
  have hratio := ((hlog.comp hf).mul hsec).div hlog one_ne_zero
  rw [one_mul, div_one] at hratio
  refine hratio.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hlt] with s hs hfs
  exact (congrArg (· / _) (div_mul_div_cancel₀ (sub_ne_zero.mpr hfs.ne))).trans
    (div_div_div_cancel_right₀ (sub_ne_zero.mpr (mem_Iio.mp hs).ne) _ _)

end MathlibExt.Probability.GaltonWatson
