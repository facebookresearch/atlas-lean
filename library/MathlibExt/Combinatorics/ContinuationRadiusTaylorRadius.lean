/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.OfScalars
public import MathlibExt.Analysis.TaylorCoeffAtZero

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Continuation radius and Taylor convergence radius at the origin

Proves that for a function holomorphic on an open neighbourhood of `0 : ℂ`, its disc
continuation radius equals the convergence radius of its Taylor series at `0`, and is strictly
positive.
-/

open scoped ENNReal NNReal Topology
open MathlibExt.Analysis.PolyaSchoenbergConvolutionAMR22Problem6009Wanted (taylorCoeff)

namespace Complex

/-- **Disc continuation and Taylor convergence at zero.** Let $F$ be holomorphic on an open
set $U \subseteq \mathbb C$ containing $0$. Take $d$ to be the supremum of the positive real
numbers $s$ for which some holomorphic function on $|z| < s$ agrees with $F$ on a neighbourhood
of $0$. Then $d$ is positive and equals the radius of the Taylor series with coefficients
$a_n = F^{(n)}(0)/n!$, namely the supremum of the $r \ge 0$ for which $(|a_n|r^n)_{n \ge 0}$
is bounded. Both suprema are taken in $[0,\infty]$ and may be infinite.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (proof of Theorem IV.7,
p. 244; §IV.2.1, Note IV.4, pp. 230–231 and Theorem IV.1 with the discussion on pp. 232–233;
§IV.3.1, continuation on p. 239, Theorem IV.5 on p. 240 and entire functions on
p. 243)][flajolet2009analytic]. -/
public theorem continuation_radius_pos_and_eq_taylor_radius :
    ∀ (U : Set ℂ) (F : ℂ → ℂ), IsOpen U → 0 ∈ U → DifferentiableOn ℂ F U →
      let S := {s : ℝ≥0 | 0 < s ∧ ∃ f : ℂ → ℂ,
        DifferentiableOn ℂ f (Metric.ball 0 (s : ℝ)) ∧ f =ᶠ[𝓝 0] F}
      let d := sSup ((fun s : ℝ≥0 => (s : ℝ≥0∞)) '' S)
      0 < d ∧ d = (FormalMultilinearSeries.ofScalars ℂ (taylorCoeff F)).radius
  := by
  intro U F hU hU0 hF S d
  set p := FormalMultilinearSeries.ofScalars ℂ (taylorCoeff F)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU 0 hU0
  have hS_pos : 0 < d := by
    let r' : ℝ≥0 := ⟨r₀, hr₀_pos.le⟩
    have hr'_pos : 0 < r' := hr₀_pos
    have hr'_mem : r' ∈ S := ⟨hr'_pos, F, hF.mono hr₀_sub, Filter.EventuallyEq.rfl⟩
    exact lt_of_lt_of_le (ENNReal.coe_pos.mpr hr'_pos) (le_sSup ⟨r', hr'_mem, rfl⟩)
  refine ⟨hS_pos, le_antisymm ?_ ?_⟩
  · refine sSup_le ?_
    rintro _ ⟨s, ⟨-, f, hf, heq⟩, rfl⟩
    by_contra! hlt
    obtain ⟨t, hrad_lt, ht_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have hts : (t : ℝ) < (s : ℝ) := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp ht_lt)
    have hmem : ((t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (s : ℝ) := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg t.coe_nonneg] using hts
    have hsum : HasSum (fun n : ℕ ↦
        (n.factorial : ℂ)⁻¹ • (((t : ℝ) : ℂ) - 0) ^ n • iteratedDeriv n f 0)
        (f (t : ℝ)) :=
      Complex.hasSum_taylorSeries_on_ball hf hmem
    have hsum' :
        HasSum (fun n : ℕ ↦ taylorCoeff F n * ((t : ℝ) : ℂ) ^ n) (f (t : ℝ)) := by
      refine hsum.congr_fun fun n ↦ ?_
      simp only [sub_zero, smul_eq_mul, taylorCoeff, ← heq.iteratedDeriv_eq n]
      ring
    have htend : Filter.Tendsto (fun n : ℕ ↦ ‖p n‖ * (t : ℝ) ^ n)
        Filter.atTop (𝓝 (0 : ℝ)) := by
      have h0 := hsum'.summable.tendsto_atTop_zero.norm
      simpa only [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg t.coe_nonneg, norm_zero] using h0
    exact not_le_of_gt hrad_lt (p.le_radius_of_tendsto htend)
  · refine ENNReal.le_of_forall_nnreal_lt fun s hs ↦ ?_
    by_cases hs0 : s = 0
    · simp [hs0]
    have hs_pos : 0 < s := pos_iff_ne_zero.mpr hs0
    have heq_p : p.sum =ᶠ[𝓝 (0 : ℂ)] F := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball (0 : ℂ) r₀, Metric.ball_mem_nhds 0 hr₀_pos, fun z hz ↦ ?_⟩
      have htz := Complex.taylorSeries_eq_on_ball' hz (hF.mono hr₀_sub)
      rw [← htz]
      change ∑' n : ℕ, p n (fun _ ↦ z) = _
      refine tsum_congr fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, taylorCoeff, sub_zero,
        div_eq_inv_mul, mul_assoc]
    have hsub : Metric.ball (0 : ℂ) (s : ℝ) ⊆ Metric.eball (0 : ℂ) p.radius :=
      Metric.eball_coe.symm.trans_subset (Metric.eball_subset_eball hs.le)
    have hdiff : DifferentiableOn ℂ p.sum (Metric.ball (0 : ℂ) (s : ℝ)) :=
      p.analyticOnNhd.differentiableOn.mono hsub
    exact le_sSup ⟨s, ⟨hs_pos, p.sum, hdiff, heq_p⟩, rfl⟩

end Complex
