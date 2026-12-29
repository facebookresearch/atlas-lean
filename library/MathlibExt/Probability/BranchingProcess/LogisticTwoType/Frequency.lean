/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Tube

/-!
# Uniform approximation of the frequency generator

In a scaling regime, along tubes around unit total density with radii at most one half tending
to zero, the accelerated two-type generator acting on a C² test of frequency converges
uniformly to the one-dimensional generator at the same frequency. Clamp the ratio outside a
neighborhood of the physical range to use the bounded-test expansion. This leaves both the test
on all counts and its derivatives at positive total density in the nonnegative quadrant
unchanged.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching

noncomputable section

/-- Fraction of the second type given the two counts, zero if both counts are zero. -/
def fraction (a : ℕ × ℕ) : ℝ := frequency (a.1, a.2)

private lemma frequency_mem {x : ℝ × ℝ} (h : 0 ≤ x) : frequency x ∈ Set.Icc (0 : ℝ) 1 := by
  have hp : 0 ≤ x.1 := h.1
  have hn : 0 ≤ x.2 := h.2
  exact ⟨div_nonneg hn (by positivity), div_le_one_of_le₀ (by linarith) (by positivity)⟩

/-- For any pair of natural counts, the fraction of the second type lies in `[0, 1]`. -/
lemma fraction_mem (a : ℕ × ℕ) : fraction a ∈ Set.Icc (0 : ℝ) 1 :=
  frequency_mem (x := ((a.1 : ℝ), (a.2 : ℝ))) ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩

/-- For positive carrying capacity `K`, the frequency computed from the densities of any pair of
natural counts equals the fraction computed from the counts. -/
lemma frequency_densities {K : ℕ} (hK : 0 < K) (a : ℕ × ℕ) :
    frequency (densities K a) = fraction a := by
  have h : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  simp only [fraction, densities, frequency, ← add_div]
  exact div_div_div_cancel_right₀ h _ _

variable {φ : ℝ → ℝ} {x : ℝ × ℝ}

private def extension (φ : ℝ → ℝ) (x : ℝ × ℝ) : ℝ := φ (max (-1) (min 2 (frequency x)))

private lemma extension_eq (φ : ℝ → ℝ) (hx : 0 ≤ x) :
    extension φ x = φ (frequency x) := by
  obtain ⟨hl, hr⟩ := frequency_mem hx
  rw [extension, min_eq_right (by linarith : frequency x ≤ 2),
    max_eq_right (by linarith : -1 ≤ frequency x)]

private lemma extension_bound (hf : Continuous φ) : ∃ B, ∀ z, |extension φ z| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨B, fun z => ?_⟩
  rw [← Real.norm_eq_abs]
  exact hB _ ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma extension_local (φ : ℝ → ℝ) (hx : 0 ≤ x) (ht : 0 < x.1 + x.2) :
    extension φ =ᶠ[𝓝 x] fun z => φ (frequency z) := by
  have hc : ContinuousAt frequency x := continuousAt_snd.div
    (continuousAt_fst.add continuousAt_snd) ht.ne'
  obtain ⟨hl, hr⟩ := frequency_mem hx
  filter_upwards [hc.eventually (Ioo_mem_nhds (show -1 < frequency x by linarith)
    (show frequency x < 2 by linarith))] with z hz
  exact congrArg φ ((congrArg (max (-1)) (min_eq_right hz.2.le)).trans (max_eq_right hz.1.le))

private lemma extension_fast (m : ℝ) (hf : ContDiff ℝ 2 φ) (hx : 0 ≤ x)
    (ht : 0 < x.1 + x.2) : fastDrift m (extension φ) x = 0 := by
  have he := extension_local φ hx ht
  rw [← fastDrift_frequency m (hf.differentiable (by norm_num)) ht.ne']
  simp only [fastDrift, he.lineDeriv_eq]

namespace Regime

variable (R : Regime)

/-- Accelerated generator of a test of the fraction of the second type. -/
def discreteGenerator (K : ℕ) (φ : ℝ → ℝ) :=
  jumpGenerator (R.rates K) K (φ ∘ fraction)

/-- For every regime `R` and every twice continuously differentiable real function `φ`, the
function `R.generator φ` is continuous on `ℝ`. -/
lemma continuous_generator (hf : ContDiff ℝ 2 φ) : Continuous (R.generator φ) := by
  have h₁ : ContDiff ℝ 1 (deriv φ) :=
    ContDiff.deriv' (by simpa only [one_add_one_eq_two] using hf)
  have h₂ : Continuous (deriv (deriv φ)) :=
    (show ContDiff ℝ 0 (deriv (deriv φ)) from ContDiff.deriv' (by simpa using h₁)).continuous
  have h₃ := h₁.continuous
  unfold generator gillespieWrightFisherGenerator
  fun_prop

private lemma extension_slow (hf : ContDiff ℝ 2 φ) (hx : 0 ≤ x) (ht : x.1 + x.2 = 1) :
    slowGenerator R.m R.sp R.sm R.vp R.vm R.θp R.θm (extension φ) x =
      R.generator φ (frequency x) := by
  have he := extension_local φ hx (by linarith)
  have h₂ (v : ℝ × ℝ) : (fun z => lineDeriv ℝ (extension φ) z v) =ᶠ[𝓝 x]
      fun z => lineDeriv ℝ (fun z => φ (frequency z)) z v := by
    filter_upwards [eventually_eventually_nhds.mpr he] with z hz
    exact EventuallyEq.lineDeriv_eq hz
  have hs := slowGenerator_comp_frequency R.m R.sp R.sm R.vp R.vm R.θp R.θm hf x.2
  rw [show (1 - x.2, x.2) = x by ext <;> simp; linarith] at hs
  have hfreq : frequency x = x.2 := by simp [frequency, ht]
  rw [hfreq, generator, ← hs]
  simp only [slowGenerator, he.lineDeriv_eq, (h₂ _).lineDeriv_eq]

private lemma tendsto_discrete {k : ℕ → ℕ} {a : ℕ → ℕ × ℕ} (hk : Tendsto k atTop atTop)
    (hy : Tendsto (fun n => densities (k n) (a n)) atTop (𝓝 x)) (ht : x.1 + x.2 = 1)
    (hf : ContDiff ℝ 2 φ) :
    Tendsto (fun n => R.discreteGenerator (k n) φ (a n)) atTop
      (𝓝 (R.generator φ (frequency x))) := by
  have hx : 0 ≤ x := ge_of_tendsto hy (.of_forall fun n => densities_nonneg _ _)
  have ht' : 0 < x.1 + x.2 := by linarith
  have he : ContDiffAt ℝ 2 (extension φ) x :=
    (hf.contDiffAt.comp x (show ContDiffAt ℝ 2 frequency x from
      contDiffAt_snd.div (contDiffAt_fst.add contDiffAt_snd) ht'.ne')).congr_of_eventuallyEq
        (extension_local φ hx ht')
  obtain ⟨B, hb⟩ := extension_bound hf.continuous
  rw [← R.extension_slow hf hx ht]
  refine (tendsto_reducedGenerator R.hp R.hn R.θp R.θm hk hy hb he).congr' ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 0),
    (hy.fst_nhds.add hy.snd_nhds).eventually (lt_mem_nhds ht')] with n hn hn'
  have heq : extension φ ∘ densities (k n) = φ ∘ fraction := by
    funext z
    rw [Function.comp_apply, extension_eq φ (densities_nonneg _ _), frequency_densities hn]
    rfl
  rw [extension_fast _ hf (densities_nonneg _ _) hn', heq, mul_zero, sub_zero]
  rfl

/-- In a scaling regime, for each C² test and positive tolerance the frequency generators
differ by at most that tolerance throughout any sequence of tubes with radii at most one half
tending to zero, for all sufficiently large capacities. -/
theorem eventually_discreteGenerator (hf : ContDiff ℝ 2 φ) {r : ℕ → ℝ}
    (hr : ∀ K, r K ≤ 1 / 2) (hr0 : Tendsto r atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K in atTop, ∀ a ∈ tube K (r K),
      |R.discreteGenerator K φ a - R.generator φ (fraction a)| ≤ ε := by
  refine eventually_tube hr fun k a x hk ha hy => ?_
  have hz := ((hy.fst_nhds.add hy.snd_nhds).sub_const 1).abs
  have hz' : |x.1 + x.2 - 1| ≤ 0 :=
    le_of_tendsto_of_tendsto hz (hr0.comp hk) (.of_forall fun n => le_of_lt (ha n))
  have ht := sub_eq_zero.mp (abs_nonpos_iff.mp hz')
  have hc : ContinuousAt frequency x := continuousAt_snd.div
    (continuousAt_fst.add continuousAt_snd) (by rw [ht]; exact one_ne_zero)
  have hw : Tendsto (fun n => fraction (a n)) atTop (𝓝 (frequency x)) := by
    refine (hc.tendsto.comp hy).congr' ?_
    filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hn
    exact frequency_densities hn _
  have h := ((R.tendsto_discrete hk hy ht hf).sub
    ((R.continuous_generator hf).continuousAt.tendsto.comp hw)).abs
  rw [sub_self, abs_zero] at h
  exact (h.eventually (gt_mem_nhds hε)).mono fun _ hn => le_of_lt hn

end Regime

end

end MathlibExt.Probability.LogisticBranching
