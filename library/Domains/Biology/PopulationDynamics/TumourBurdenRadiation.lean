/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Tumour burden under exponentially decaying radiation kill

A tumour of size `x(t) > 0` grows exponentially at net rate `p₁ > 0` and is
killed by a permanently implanted radioactive source whose dose rate decays
exponentially with decay constant `lam > 0`, with kill coefficient `s₁ ≥ 0`
and no immune response. For iodine-125 (half-life `59.4` days),
`lam = ln 2 / 59.4` per day; the implanted seeds are sealed and do not leave
the tumour, so the dose rate follows the isotope decay law. The tumour obeys
`dx/dt = (p₁ - s₁ e^{-lam t}) x` with `x(0) = x₀ > 0` for `t ≥ 0`, whose
unique solution on `[0, ∞)` is
`x(t) = x₀ exp(p₁ t - s₁/lam (1 - e^{-lam t}))`. Hence `log x` is convex on
`[0, ∞)` (strictly when `s₁ > 0`); the tumour never shrinks if `s₁ ≤ p₁` and
otherwise falls then rises about `t* = log(s₁/p₁)/lam` with no interior local
maximum; the total log-kill `∫₀^∞ s₁ e^{-lam t} = s₁/lam` is finite with
`x(t) e^{-p₁ t} → x₀ e^{-s₁/lam}`; and with `p₁ > 0` the tumour eventually
regrows without another mechanism of control.

Source: Y. Yamamoto et al., "Tumour and immune cell dynamics explain the PSA
bounce after prostate cancer brachytherapy", British Journal of Cancer (2016),
https://doi.org/10.1038/bjc.2016.171, Materials and methods, "Mathematical
modelling", Equation (1a).
-/
module

public import Domains.Biology.PopulationDynamics.TumourBurdenRadiationDefs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

public section

namespace WantedExt.Biology.TumourBurdenRadiationWanted

open MeasureTheory Filter Topology Set

/-- **Tumour burden under exponentially decaying radiation kill.** Let `p₁ > 0`,
`lam > 0`, `s₁ ≥ 0` and `x₀ > 0`. Suppose `x : ℝ → ℝ` satisfies `x(0) = x₀` and
`dx/dt = (p₁ - s₁ e^{-lam t}) x` within `[0, ∞)`, with a right derivative at zero.
The explicit burden `x₀ exp(p₁ t - s₁/lam (1 - e^{-lam t}))` solves this same initial
value problem. On `[0, ∞)`, `x` equals that burden and `x(t) > 0`.

The derivative of `log x` within `[0, ∞)` is the net rate `p₁ - s₁ e^{-lam t}`.
On all of `ℝ` the rate has derivative `s₁ lam e^{-lam t} ≥ 0`; for `t > 0` this is
the ordinary second derivative of `log x`. On `[0, ∞)`, `log x` is convex, strictly
so when `s₁ > 0`.

If `s₁ ≤ p₁`, `x` is nondecreasing on `[0, ∞)`. If `p₁ < s₁`, then
`t* = log(s₁/p₁)/lam > 0`, `x` strictly decreases on `[0, t*]` and strictly increases
on `[t*, ∞)`, and `x(t*) = x₀ exp(p₁ t* - (s₁ - p₁)/lam)`. There is no local maximum
at any `t > 0`. The kill rate `s₁ e^{-lam t}` is integrable on `(0, ∞)` with integral `s₁/lam`.
As `t → ∞`, `x(t) e^{-p₁ t} → x₀ e^{-s₁/lam}` and `x(t) → ∞`.

The credit below is for the radiation term in the model. The conclusions are derived
here; uniqueness follows by dividing `x` by the positive exponential factor and
showing that the quotient has zero derivative within `[0, ∞)`.

Source: Y. Yamamoto et al., British Journal of Cancer (2016),
https://doi.org/10.1038/bjc.2016.171, Equation (1a). -/
theorem tumour_burden_exponential_kill
    (p1 s1 lam x0 : ℝ) (hp1 : 0 < p1) (hlam : 0 < lam) (hs1 : 0 ≤ s1)
    (hx0 : 0 < x0) (x : ℝ → ℝ) (hx0_eq : x 0 = x0)
    (hODE : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x (rate p1 s1 lam t * x t) (Ici 0) t) :
    (burden p1 s1 lam x0 0 = x0 ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (burden p1 s1 lam x0)
        (rate p1 s1 lam t * burden p1 s1 lam x0 t) (Ici 0) t) ∧
    (∀ t ∈ Ici (0 : ℝ), x t = burden p1 s1 lam x0 t) ∧
    (∀ t ∈ Ici (0 : ℝ), 0 < x t) ∧
    (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun u => Real.log (x u))
      (rate p1 s1 lam t) (Ici 0) t) ∧
    (∀ t : ℝ, HasDerivAt (rate p1 s1 lam)
      (s1 * lam * Real.exp (-lam * t)) t) ∧
    ConvexOn ℝ (Ici (0 : ℝ)) (fun t => Real.log (x t)) ∧
    (0 < s1 → StrictConvexOn ℝ (Ici (0 : ℝ)) (fun t => Real.log (x t))) ∧
    (s1 ≤ p1 → MonotoneOn x (Ici (0 : ℝ))) ∧
    (p1 < s1 →
      0 < tStar p1 s1 lam ∧
      StrictAntiOn x (Icc 0 (tStar p1 s1 lam)) ∧
      StrictMonoOn x (Ici (tStar p1 s1 lam)) ∧
      x (tStar p1 s1 lam) =
        x0 * Real.exp (p1 * tStar p1 s1 lam - (s1 - p1) / lam)) ∧
    (∀ t : ℝ, 0 < t → ¬ IsLocalMax x t) ∧
    IntegrableOn (fun t => s1 * Real.exp (-lam * t)) (Ioi (0 : ℝ)) ∧
    ((∫ t in Ioi (0 : ℝ), s1 * Real.exp (-lam * t)) = s1 / lam) ∧
    Tendsto (fun t => x t * Real.exp (-p1 * t)) atTop
      (𝓝 (x0 * Real.exp (-s1 / lam))) ∧
    Tendsto x atTop atTop := by
  have hdecay (t : ℝ) : HasDerivAt (fun u => Real.exp (-lam * u))
      (Real.exp (-lam * t) * -lam) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-lam)).exp
  have hprim (t : ℝ) : HasDerivAt (logBurden p1 s1 lam) (rate p1 s1 lam t) t := by
    convert! ((hasDerivAt_id' t).const_mul p1).fun_sub
      (((hdecay t).const_sub 1).const_mul (s1 / lam)) using 1
    unfold rate
    field_simp
  have hburden (t : ℝ) : HasDerivAt (burden p1 s1 lam x0)
      (rate p1 s1 lam t * burden p1 s1 lam x0 t) t := by
    convert! (hprim t).exp.const_mul x0 using 1
    unfold burden
    ring
  -- Divide out the exponential: the quotient has zero derivative even at the left endpoint.
  have heq (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : x t = burden p1 s1 lam x0 t := by
    let q (u : ℝ) := x u / Real.exp (logBurden p1 s1 lam u)
    have hq (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt q 0 (Ici 0) u := by
      convert! (hODE u hu).fun_div (hprim u).exp.hasDerivWithinAt (Real.exp_ne_zero _) using 1
      ring
    have hc : ContinuousOn q (Ici 0) := fun u hu => (hq u hu).continuousWithinAt
    have hqt := constant_of_has_deriv_right_zero (b := t) (hc.mono Icc_subset_Ici_self)
      (fun u hu => (hq u hu.1).mono (Ici_subset_Ici.mpr hu.1)) t ⟨ht, le_rfl⟩
    have hq0 : q 0 = x0 := by simp [q, logBurden, hx0_eq]
    exact (div_eq_iff (Real.exp_ne_zero _)).mp (hqt.trans hq0)
  have hpos (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : 0 < x t := by
    rw [heq t ht]
    exact mul_pos hx0 (Real.exp_pos _)
  have hlog (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt (fun u => Real.log (x u)) (rate p1 s1 lam t) (Ici 0) t := by
    simpa only [mul_div_cancel_right₀ _ (hpos t ht).ne'] using (hODE t ht).log (hpos t ht).ne'
  have hr (t : ℝ) : HasDerivAt (rate p1 s1 lam) (s1 * lam * Real.exp (-lam * t)) t := by
    convert! ((hdecay t).const_mul s1).const_sub p1 using 1
    ring
  have hstrict (hs : 0 < s1) : StrictMono (rate p1 s1 lam) :=
    strictMono_of_hasDerivAt_pos hr (fun _ => mul_pos (mul_pos hs hlam) (Real.exp_pos _))
  have hlog' : EqOn (rate p1 s1 lam) (deriv fun u => Real.log (x u)) (interior (Ici 0)) :=
    fun t ht =>
      ((hlog t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv.symm
  have hcont : ContinuousOn x (Ici 0) := fun t ht => (hODE t ht).continuousWithinAt
  -- Once the rate reaches zero it is positive at every later time.
  have hrise (a : ℝ) (ha : 0 ≤ a) (hra : 0 ≤ rate p1 s1 lam a) : StrictMonoOn x (Ici a) := by
    have hsub : interior (Ici a) ⊆ Ici 0 := interior_subset.trans (Ici_subset_Ici.mpr ha)
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici a) (hcont.mono (Ici_subset_Ici.mpr ha))
      (f' := fun t => rate p1 s1 lam t * x t) (fun t ht => (hODE t (hsub ht)).mono hsub) ?_
    intro t ht
    refine mul_pos ?_ (hpos t (hsub ht))
    rcases hs1.eq_or_lt with hs | hs
    · simpa [rate, ← hs] using hp1
    · rw [interior_Ici] at ht
      exact hra.trans_lt (hstrict hs ht)
  have hlim : Tendsto (fun t => x t * Real.exp (-p1 * t)) atTop
      (𝓝 (x0 * Real.exp (-s1 / lam))) := by
    have hzero : Tendsto (fun t : ℝ => Real.exp (-lam * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hzero).const_mul (-s1 / lam)).rexp
    rw [sub_zero, mul_one] at h
    refine (h.const_mul x0).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [heq t ht, burden, mul_assoc, ← Real.exp_add, logBurden]
    congr 2
    ring
  refine ⟨⟨by simp [burden, logBurden], fun t _ => (hburden t).hasDerivWithinAt⟩,
    heq, hpos, hlog, hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlim, ?_⟩
  · have hm : Monotone (rate p1 s1 lam) :=
      monotone_of_hasDerivAt_nonneg hr (fun _ => mul_nonneg (mul_nonneg hs1 hlam.le)
        (Real.exp_pos _).le)
    exact MonotoneOn.convexOn_of_deriv (convex_Ici _)
      (fun t ht => (hlog t ht).continuousWithinAt)
      (fun t ht => ((hlog t (interior_subset ht)).mono interior_subset).differentiableWithinAt)
      ((hm.monotoneOn _).congr hlog')
  · intro hs
    exact StrictMonoOn.strictConvexOn_of_deriv (convex_Ici _)
      (fun t ht => (hlog t ht).continuousWithinAt) (((hstrict hs).strictMonoOn _).congr hlog')
  · intro hle
    exact (hrise 0 le_rfl (by simpa [rate] using sub_nonneg.mpr hle)).monotoneOn
  · intro hlt
    have hs := hp1.trans hlt
    have ht : 0 < tStar p1 s1 lam := div_pos (Real.log_pos ((one_lt_div hp1).mpr hlt)) hlam
    have hexp : Real.exp (-lam * tStar p1 s1 lam) = p1 / s1 := by
      rw [tStar, neg_mul, mul_div_cancel₀ _ hlam.ne', Real.exp_neg,
        Real.exp_log (div_pos hs hp1), inv_div]
    have hz : rate p1 s1 lam (tStar p1 s1 lam) = 0 := by
      rw [rate, hexp, mul_div_cancel₀ _ hs.ne', sub_self]
    refine ⟨ht, ?_, hrise _ ht.le hz.ge, ?_⟩
    · have hsub : interior (Icc 0 (tStar p1 s1 lam)) ⊆ Ici 0 :=
        interior_subset.trans Icc_subset_Ici_self
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc ..) (hcont.mono Icc_subset_Ici_self)
        (f' := fun t => rate p1 s1 lam t * x t) (fun t hu => (hODE t (hsub hu)).mono hsub) ?_
      intro t hu
      refine mul_neg_of_neg_of_pos ?_ (hpos t (hsub hu))
      rw [interior_Icc] at hu
      exact (hstrict hs hu.2).trans_eq hz
    · rw [heq _ ht.le, burden, logBurden, hexp]
      congr 3
      field_simp
  · intro t ht hmax
    have hz := hmax.hasDerivAt_eq_zero ((hODE t ht.le).hasDerivAt (Ici_mem_nhds ht))
    have hr0 := (mul_eq_zero.mp hz).resolve_right (hpos t ht.le).ne'
    have hle : ∀ᶠ u in 𝓝[>] t, x u ≤ x t := Eventually.filter_mono nhdsWithin_le_nhds hmax
    obtain ⟨u, hu, hux⟩ := (eventually_mem_nhdsWithin.and hle).exists
    exact (hrise t ht.le hr0.ge le_rfl (le_of_lt hu) hu).not_ge hux
  · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul s1
  · rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam)]
    simp [div_eq_mul_inv]
  · have htop : Tendsto (fun t : ℝ => Real.exp (p1 * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hp1)
    simpa only [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] using
      hlim.pos_mul_atTop (mul_pos hx0 (Real.exp_pos _)) htop

end WantedExt.Biology.TumourBurdenRadiationWanted
