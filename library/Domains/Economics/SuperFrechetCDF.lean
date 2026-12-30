/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.SuperFrechet
public import Mathlib.Data.Set.Function
import Mathlib.Analysis.Convex.Continuous

/-!
# Distribution functions of super-Fréchet laws

For a probability law obtained from a Fréchet law by a transformation that is strictly
increasing, convex, and nonnegative on `[0, ∞)` and vanishes at zero, the logarithmic
transform of its CDF is, on positive arguments, the inverse of the transformation's restriction
to `[0, ∞)`. Private lemmas establish positive preimages and transfer the CDF through the
almost everywhere measurable transformation. These are
`ProbabilityTheory.positive_preimage`, `ProbabilityTheory.cdf_preimage`, and
`ProbabilityTheory.representation_cdf`.

## Main results

* `ProbabilityTheory.superFrechetClass_cdf`: the CDF lies strictly between zero and one on
  positive arguments, its logarithmic transform `g x = 1 / (-Real.log (cdf μ x))` equals
  `Function.invFunOn f (Set.Ici 0)` at positive arguments for every defining representation,
  and `g` is strictly increasing and concave on `(0, ∞)` and tends to zero as its argument
  tends to zero from the right.

Source: Y. Chen and S. Shneer, "Risk aggregation and stochastic dominance for a class of
heavy-tailed distributions", ASTIN Bulletin (2026), Section 4, the characterization after
Definition 4 used in the proof of Theorem 2, https://doi.org/10.1017/asb.2025.10053.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace ProbabilityTheory

private lemma positive_preimage {f : ℝ → ℝ}
    (hs : StrictMonoOn f (Set.Ici 0)) (hc : ConvexOn ℝ (Set.Ici 0) f)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t) (h0 : f 0 = 0)
    {x : ℝ} (hx : 0 < x) : ∃ u : ℝ, 0 < u ∧ f u = x := by
  have h1 : 0 < f 1 := by simpa only [h0] using hs (by simp) (by simp) zero_lt_one
  have hbound : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → f t ≤ t * f 1 := by
    intro t ht ht1
    rcases ht.eq_or_lt with rfl | ht
    · simp [h0]
    · have h := hc.secant_mono (by simp) ht.le (by simp) ht.ne' one_ne_zero ht1
      simp only [h0, sub_zero, div_one] at h
      simpa only [mul_comm] using (div_le_iff₀ ht).mp h
  have hcont0 : ContinuousWithinAt f (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, h0]
    have hlim : Tendsto (fun t : ℝ => t * f 1) (𝓝[≥] 0) (𝓝 0) := by
      simpa only [zero_mul, id_eq] using
        ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).mono_left
          nhdsWithin_le_nhds).mul_const (f 1)
    apply tendsto_const_nhds.squeeze' hlim
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hn t ht
    · filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht ht1
      exact hbound t ht ht1.le
  have hcont := hc.continuousOn_Ici hcont0
  let t : ℝ := max 1 (x / f 1)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht : 0 < t := zero_lt_one.trans_le ht1
  have hlarge : x ≤ f t := by
    have h := hc.secant_mono (by simp) (by simp) ht.le one_ne_zero ht.ne' ht1
    simp only [h0, sub_zero, div_one] at h
    have hxf : x ≤ t * f 1 := (div_le_iff₀ h1).mp (le_max_right _ _)
    exact hxf.trans (by simpa only [mul_comm] using (le_div_iff₀ ht).mp h)
  obtain ⟨u, hu, hfu⟩ := hcont.surjOn_Icc (by simp : (0 : ℝ) ∈ Set.Ici 0)
    ht.le (by simpa only [h0, Set.mem_Icc] using And.intro hx.le hlarge)
  refine ⟨u, ?_, hfu⟩
  exact lt_of_le_of_ne hu (by intro he; subst u; rw [h0] at hfu; exact hx.ne' hfu.symm)

private lemma cdf_preimage {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hp : ∀ t : ℝ, 0 < t → cdf ν t = Real.exp (-1 / t))
    (hz : ∀ t : ℝ, t ≤ 0 → cdf ν t = 0)
    (hs : StrictMonoOn f (Set.Ici 0)) (hl : HasLaw f μ ν)
    {x u : ℝ} (hu : 0 < u) (hfu : f u = x) : cdf μ x = Real.exp (-1 / u) := by
  have hzero : ν (Set.Iic 0) = 0 := by
    rw [← ofReal_cdf, hz 0 le_rfl, ENNReal.ofReal_zero]
  have hsupport : ∀ᵐ t ∂ν, 0 < t := by
    rw [ae_iff]
    simpa only [not_lt, Set.Iic_def] using hzero
  calc
    cdf μ x = μ.real (Set.Iic x) := cdf_eq_real μ x
    _ = ν.real {t | f t ≤ x} := (hl.measureReal_eq measurableSet_Iic).symm
    _ = ν.real (Set.Iic u) := measureReal_congr (by
      filter_upwards [hsupport] with t ht
      change f t ≤ x ↔ t ≤ u
      rw [← hfu]
      exact hs.le_iff_le ht.le hu.le)
    _ = cdf ν u := (cdf_eq_real ν u).symm
    _ = Real.exp (-1 / u) := hp u hu

private lemma representation_cdf {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hp : ∀ t : ℝ, 0 < t → cdf ν t = Real.exp (-1 / t))
    (hz : ∀ t : ℝ, t ≤ 0 → cdf ν t = 0)
    (hs : StrictMonoOn f (Set.Ici 0)) (hc : ConvexOn ℝ (Set.Ici 0) f)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t) (h0 : f 0 = 0) (hl : HasLaw f μ ν)
    {x : ℝ} (hx : 0 < x) :
    (0 < cdf μ x ∧ cdf μ x < 1) ∧
      1 / (-Real.log (cdf μ x)) = Function.invFunOn f (Set.Ici 0) x ∧
      0 < 1 / (-Real.log (cdf μ x)) ∧ f (1 / (-Real.log (cdf μ x))) = x := by
  obtain ⟨u, hu, hfu⟩ := positive_preimage hs hc hn h0 hx
  have hex : ∃ t ∈ Set.Ici 0, f t = x := ⟨u, hu.le, hfu⟩
  have hinv : Function.invFunOn f (Set.Ici 0) x = u :=
    hs.injOn (Function.invFunOn_mem hex) hu.le ((Function.invFunOn_eq hex).trans hfu.symm)
  have hcdf := cdf_preimage hp hz hs hl hu hfu
  have hg : 1 / (-Real.log (cdf μ x)) = u := by
    simp only [hcdf, Real.log_exp, neg_div, neg_neg, one_div_one_div]
  refine ⟨⟨?_, ?_⟩, hg.trans hinv.symm, hg ▸ hu, ?_⟩
  · rw [hcdf]
    exact Real.exp_pos _
  · rw [hcdf]
    exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos neg_one_lt_zero hu)
  · rw [hg]
    exact hfu

/-- **Distribution functions of super-Fréchet laws.** Let `μ ∈ superFrechetClass` and
`F = cdf μ`. Then `0 < F x < 1` for every `x > 0`. The function
`g x = 1 / (-Real.log (F x))` is strictly increasing and concave on `(0, ∞)` and tends to
zero as `x` tends to zero through positive values. For every defining representation of
`μ` as the law of `f(Y)`, where `Y` has the Fréchet law and `f` satisfies the conditions in
`superFrechetClass`, `g x` equals the inverse of the restriction of `f` to `[0, ∞)` for
all `x > 0`; this inverse is expressed by `Function.invFunOn f (Set.Ici 0)`.

Source: Y. Chen and S. Shneer, "Risk aggregation and stochastic dominance for a class of
heavy-tailed distributions", ASTIN Bulletin (2026), Section 4, the characterization after
Definition 4 used in the proof of Theorem 2, https://doi.org/10.1017/asb.2025.10053. -/
public theorem superFrechetClass_cdf {μ : Measure ℝ} (hμ : μ ∈ superFrechetClass) :
    let g : ℝ → ℝ := fun x => 1 / (-Real.log (cdf μ x))
    (∀ x : ℝ, 0 < x → 0 < cdf μ x ∧ cdf μ x < 1) ∧
      (∀ (ν : Measure ℝ) (f : ℝ → ℝ),
        IsProbabilityMeasure ν →
        (∀ x : ℝ, 0 < x → cdf ν x = Real.exp (-1 / x)) →
        (∀ x : ℝ, x ≤ 0 → cdf ν x = 0) →
        StrictMonoOn f (Set.Ici 0) →
        ConvexOn ℝ (Set.Ici 0) f →
        (∀ x : ℝ, 0 ≤ x → 0 ≤ f x) →
        f 0 = 0 →
        HasLaw f μ ν →
        ∀ x : ℝ, 0 < x → g x = Function.invFunOn f (Set.Ici 0) x) ∧
      StrictMonoOn g (Set.Ioi 0) ∧
      ConcaveOn ℝ (Set.Ioi 0) g ∧
      Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0)
    := by
  rcases hμ with ⟨hμp, ν, f, hνp, hp, hz, hs, hc, hn, h0, hl⟩
  let := hμp
  let := hνp
  dsimp only
  let g : ℝ → ℝ := fun x => 1 / (-Real.log (cdf μ x))
  have hr : ∀ x : ℝ, 0 < x → (0 < cdf μ x ∧ cdf μ x < 1) ∧
      g x = Function.invFunOn f (Set.Ici 0) x ∧ 0 < g x ∧ f (g x) = x :=
    fun _ hx => representation_cdf hp hz hs hc hn h0 hl hx
  refine ⟨fun x hx => (hr x hx).1, ?_, ?_, ?_, ?_⟩
  · intro ν' f' hν' hp' hz' hs' hc' hn' h0' hl' x hx
    let := hν'
    exact (representation_cdf hp' hz' hs' hc' hn' h0' hl' hx).2.1
  · intro x hx y hy hxy
    have px := (hr x hx).2.2
    have py := (hr y hy).2.2
    apply (hs.lt_iff_lt px.1.le py.1.le).mp
    simpa only [px.2, py.2] using hxy
  · refine ⟨convex_Ioi (0 : ℝ), ?_⟩
    intro x hx y hy a b ha hb hab
    have px := (hr x hx).2.2
    have py := (hr y hy).2.2
    have hzxy : 0 < a * x + b * y := by
      simpa only [smul_eq_mul, Set.mem_Ioi] using
        (convex_Ioi (𝕜 := ℝ) (0 : ℝ)) hx hy ha hb hab
    have pxy := (hr (a * x + b * y) hzxy).2.2
    have hnonneg : 0 ≤ a * g x + b * g y :=
      add_nonneg (mul_nonneg ha px.1.le) (mul_nonneg hb py.1.le)
    simp only [smul_eq_mul]
    apply (hs.le_iff_le hnonneg pxy.1.le).mp
    simpa only [smul_eq_mul, px.2, py.2, pxy.2] using hc.2 px.1.le py.1.le ha hb hab
  · apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact ha.trans (hr x hx).2.2.1
    · intro b hb
      have hfb : 0 < f b := by simpa only [h0] using hs (by simp) hb.le hb
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds hfb).filter_mono nhdsWithin_le_nhds] with x hx hxf
      have px := (hr x hx).2.2
      apply (hs.lt_iff_lt px.1.le hb.le).mp
      simpa only [px.2] using hxf

end ProbabilityTheory
