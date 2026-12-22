/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Survival function of a lifetime with a given hazard rate

A real random variable `τ`, such as a lifetime or the time of a first event, has the hazard rate
`hazard` on `[b, T]` when it puts no mass at or before `b` and has the density
`hazard u * P(τ > u)` on `(b, T]`: `P(τ ≤ t) = ∫ u in b..t, hazard u * P(τ > u)` for every
`t ∈ [b, T]`. The hazard rate need only be integrable, not continuous.

## Main results

* `eq_exp_of_volterra`: a solution of `S t = 1 - ∫ u in b..t, hazard u * S u` on `[b, T]` is
  `exp (-∫ u in b..t, hazard u)` there.
* `measureReal_lt_eq_exp_of_hazard`: the survival function of such a `τ` is
  `P(τ > t) = exp (-∫ u in b..t, hazard u)` on `[b, T]`.
* `exists_measurable_hazard`: every hazard rate that is nonnegative and integrable on `[b, T]` is
  the hazard rate on `[b, T]` of a measurable function of an exponential random variable of
  mean `1`.
* `measureReal_lt_eq_exp_of_constant_hazard`, `hasDerivAt_measureReal_le_of_constant_hazard`: a
  lifetime with the constant hazard rate `κ` from `T` survives to `t ≥ T` with probability
  `exp (-κ (t - T))`, and its distribution function has derivative `κ P(τ > t)` at every `t > T`.

The survival function is found with the fundamental theorem of calculus for absolutely continuous
functions: `t ↦ P(τ > t) * exp (∫ u in b..t, hazard u)` is absolutely continuous on `[b, T]`, with
derivative zero almost everywhere.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {hazard : ℝ → ℝ}

/-- **The linear Volterra equation `S = 1 - ∫ hazard * S`.** Let `b ≤ T` and let `hazard` and
`fun u => hazard u * S u` be integrable on `[b, T]`. If `S t = 1 - ∫ u in b..t, hazard u * S u`
for every `t ∈ [b, T]`, then `S t = exp (-∫ u in b..t, hazard u)` for every `t ∈ [b, T]`. -/
theorem eq_exp_of_volterra {S : ℝ → ℝ} {b T : ℝ} (hbT : b ≤ T)
    (hHi : IntervalIntegrable hazard volume b T)
    (hg : IntervalIntegrable (fun u => hazard u * S u) volume b T)
    (hS : ∀ t ∈ Icc b T, S t = 1 - ∫ u in b..t, hazard u * S u) :
    ∀ t ∈ Icc b T, S t = Real.exp (-∫ u in b..t, hazard u) := by
  have hb : b ∈ uIcc b T := left_mem_uIcc
  have hGac := hg.absolutelyContinuousOnInterval_intervalIntegral hb
  have hHac := hHi.absolutelyContinuousOnInterval_intervalIntegral hb
  -- `exp ∘ H` is absolutely continuous, as `exp` is Lipschitz on the bounded range of `H`.
  obtain ⟨C, hC⟩ := hHac.exists_bound
  obtain ⟨K, hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-C) C) isCompact_Icc
  have hEac : AbsolutelyContinuousOnInterval
      (Real.exp ∘ fun t => ∫ u in b..t, hazard u) b T :=
    hK.comp_absolutelyContinuousOnInterval (fun x hx => abs_le.1 (hC x hx)) hHac
  have h1ac : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1 : ℝ)) b T :=
    (contDiffOn_const (c := (1 : ℝ))).absolutelyContinuousOnInterval
  have hΦac := (h1ac.sub hGac).mul hEac
  -- Its derivative `-hazard * S * e^H + S * e^H * hazard` vanishes almost everywhere.
  have hderiv : ∀ᵐ x, x ∈ uIcc b T → HasDerivAt
      (((fun _ : ℝ => (1 : ℝ)) - fun t => ∫ u in b..t, hazard u * S u) *
        (Real.exp ∘ fun t => ∫ u in b..t, hazard u)) 0 x := by
    filter_upwards [hg.ae_hasDerivAt_integral, hHi.ae_hasDerivAt_integral] with x hx1 hx2 hx
    have h := ((hasDerivAt_const x (1 : ℝ)).sub (hx1 hx b hb)).mul (hx2 hx b hb).exp
    have hSx : S x = 1 - ∫ u in b..x, hazard u * S u := hS x (by rwa [uIcc_of_le hbT] at hx)
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply]
    rw [hSx]
    ring
  obtain ⟨c, hc⟩ := hΦac.const_of_ae_hasDerivAt_zero hderiv
  have hcb : c = 1 := by
    have := hc b hb
    simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, intervalIntegral.integral_same,
      sub_zero, Real.exp_zero, mul_one] at this
    exact this.symm
  intro t ht
  have h := hc t (by rwa [uIcc_of_le hbT])
  simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, hcb] at h
  rw [hS t ht, Real.exp_neg]
  exact eq_inv_of_mul_eq_one_left h

/-- **Survival function of a lifetime with a given hazard rate.** Let `τ` be a measurable real
random variable under a probability measure `μ`, let `b ≤ T`, and let `hazard` be integrable on
`[b, T]`. Suppose that `τ` has the hazard rate `hazard` on `[b, T]`: for every `t ∈ [b, T]`,
`μ(τ ≤ t) = ∫ u in b..t, hazard u * μ(τ > u)`, that is, `τ` puts no mass at or before `b` and
has the density `hazard u * μ(τ > u)` on `(b, T]`. Then its survival function is
`μ(τ > t) = exp (-∫ u in b..t, hazard u)` for every `t ∈ [b, T]`. -/
theorem measureReal_lt_eq_exp_of_hazard {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {τ : Ω → ℝ} (hτ : Measurable τ) {b T : ℝ} (hbT : b ≤ T)
    (hint : IntervalIntegrable hazard volume b T)
    (hhaz : ∀ t ∈ Icc b T,
      μ.real {ω | τ ω ≤ t} = ∫ u in b..t, hazard u * μ.real {ω | u < τ ω}) :
    ∀ t ∈ Icc b T, μ.real {ω | t < τ ω} = Real.exp (-∫ u in b..t, hazard u) := by
  set S : ℝ → ℝ := fun u => μ.real {ω | u < τ ω} with hSdef
  have hanti : Antitone S := fun u u' huu' =>
    measureReal_mono fun ω (hω : u' < τ ω) => (show u < τ ω from huu'.trans_lt hω)
  have hcompl : ∀ t, S t = 1 - μ.real {ω | τ ω ≤ t} := by
    intro t
    have hset : {ω | t < τ ω} = {ω | τ ω ≤ t}ᶜ := by
      ext ω
      simp
    simp only [hSdef, hset]
    exact probReal_compl_eq_one_sub (hτ measurableSet_Iic)
  have hg : IntervalIntegrable (fun u => hazard u * S u) volume b T := by
    refine intervalIntegrable_iff.2 (Integrable.mul_bdd (intervalIntegrable_iff.1 hint)
      hanti.measurable.aestronglyMeasurable (c := 1) (ae_of_all _ fun u => ?_))
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  exact eq_exp_of_volterra (S := S) hbT hint hg fun t ht => by rw [hcompl t, hhaz t ht]

/-- For any real `hazard` interval-integrable between `b` and `t`, the oriented integral
of `hazard u * exp (-∫ v in b..u, hazard v)` from `b` to `t` equals
`1 - exp (-∫ v in b..t, hazard v)`. This calculus identity needs neither a sign assumption
nor an ordering of the endpoints. -/
theorem integral_mul_exp_neg_integral {b t : ℝ}
    (hHi : IntervalIntegrable hazard volume b t) :
    ∫ u in b..t, hazard u * Real.exp (-∫ v in b..u, hazard v) =
      1 - Real.exp (-∫ v in b..t, hazard v) := by
  have hb : b ∈ uIcc b t := left_mem_uIcc
  have hHac := (hHi.absolutelyContinuousOnInterval_intervalIntegral hb).neg
  obtain ⟨C, hC⟩ := hHac.exists_bound
  obtain ⟨K, hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-C) C) isCompact_Icc
  have hFac : AbsolutelyContinuousOnInterval
      (fun u => -Real.exp (-∫ v in b..u, hazard v)) b t :=
    (hK.comp_absolutelyContinuousOnInterval (fun x hx => abs_le.1 (hC x hx)) hHac).neg
  have h := hFac.integral_deriv_eq_sub
  have hderiv : ∀ᵐ x, x ∈ uIoc b t → hazard x * Real.exp (-∫ v in b..x, hazard v) =
      deriv (fun u => -Real.exp (-∫ v in b..u, hazard v)) x := by
    filter_upwards [hHi.ae_hasDerivAt_integral] with x hx hxI
    have h' : HasDerivAt (fun u => -Real.exp (-∫ v in b..u, hazard v))
        (-(Real.exp (-∫ v in b..x, hazard v) * -hazard x)) x :=
      (((hx (uIoc_subset_uIcc hxI) b hb).neg).exp).neg
    rw [h'.deriv]
    ring
  rw [intervalIntegral.integral_congr_ae hderiv, h, intervalIntegral.integral_same, neg_zero,
    Real.exp_zero]
  ring

/-- **A lifetime with any nonnegative hazard rate.** Let `b ≤ T`, and let `hazard` be nonnegative
on `[b, T]` and integrable on `[b, T]`. Then there is a measurable `τ : ℝ → ℝ` that, as a random
variable under the exponential law `expMeasure 1` of mean `1`, has the hazard rate `hazard` on
`[b, T]`: for every `t ∈ [b, T]`, `P(τ ≤ t) = ∫ u in b..t, hazard u * P(τ > u)`, where `P` is
`expMeasure 1`. The proof takes for `τ E` the first time in `[b, T]` at which
`∫ u in b..t, hazard u` reaches `E`, and `T + 1` when it does not reach `E`. -/
theorem exists_measurable_hazard {b T : ℝ} (hbT : b ≤ T) (hnonneg : ∀ u ∈ Icc b T, 0 ≤ hazard u)
    (hint : IntervalIntegrable hazard volume b T) :
    ∃ τ : ℝ → ℝ, Measurable τ ∧ ∀ t ∈ Icc b T,
      (expMeasure 1).real {E | τ E ≤ t} =
        ∫ u in b..t, hazard u * (expMeasure 1).real {E | u < τ E} := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  set H : ℝ → ℝ := fun t => ∫ v in b..t, hazard v with hHdef
  have hHc : ContinuousOn H (Icc b T) := by
    have := intervalIntegral.continuousOn_primitive_interval
      ((intervalIntegrable_iff' (μ := volume)).1 hint)
    rwa [uIcc_of_le hbT] at this
  have hsub : ∀ {t}, t ∈ Icc b T → IntervalIntegrable hazard volume b t := fun ht =>
    hint.mono_set (by rw [uIcc_of_le hbT, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
  have hHmono : MonotoneOn H (Icc b T) := by
    intro t ht t' ht' htt'
    have h := intervalIntegral.integral_interval_sub_left (hsub ht') (hsub ht)
    have h0 : 0 ≤ ∫ v in t..t', hazard v :=
      intervalIntegral.integral_nonneg htt' fun v hv =>
        hnonneg v ⟨ht.1.trans hv.1, hv.2.trans ht'.2⟩
    simp only [hHdef]
    linarith
  have hbmem : b ∈ Icc b T := ⟨le_rfl, hbT⟩
  have hTmem : T ∈ Icc b T := ⟨hbT, le_rfl⟩
  have hH0 : ∀ t ∈ Icc b T, 0 ≤ H t := fun t ht => by
    simpa [hHdef] using hHmono hbmem ht ht.1
  -- the first time at which the cumulative hazard reaches the exponential clock `E`
  let A : ℝ → Set ℝ := fun E => Icc b T ∩ H ⁻¹' Ici E
  let τ : ℝ → ℝ := fun E => if E ≤ H T then sInf (A E) else T + 1
  have hAne : ∀ E, E ≤ H T → (A E).Nonempty := fun E hE => ⟨T, hTmem, hE⟩
  have hAbdd : ∀ E, BddBelow (A E) := fun E => ⟨b, fun s hs => hs.1.1⟩
  have hAclosed : ∀ E, IsClosed (A E) := fun E =>
    hHc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hτle : ∀ E, ∀ t ∈ Icc b T, τ E ≤ t ↔ E ≤ H t := by
    intro E t ht
    by_cases hE : E ≤ H T
    · have hmem := (hAclosed E).csInf_mem (hAne E hE) (hAbdd E)
      simp only [τ, hE, ↓reduceIte]
      constructor
      · intro hle
        exact hmem.2.trans (hHmono hmem.1 ht hle)
      · intro hEt
        exact csInf_le (hAbdd E) ⟨ht, hEt⟩
    · simp only [τ, hE, ↓reduceIte]
      replace hE := not_le.1 hE
      constructor
      · intro hle
        linarith [ht.2]
      · intro hEt
        linarith [hHmono ht hTmem ht.2]
  have hτmono : Monotone τ := by
    intro E E' hEE'
    by_cases hE' : E' ≤ H T
    · have hE : E ≤ H T := hEE'.trans hE'
      simp only [τ, hE, hE', ↓reduceIte]
      exact csInf_le_csInf (hAbdd E) (hAne E' hE') fun s hs => ⟨hs.1, hEE'.trans hs.2⟩
    · simp only [τ, hE', ↓reduceIte]
      split_ifs with hE
      · exact (csInf_le (hAbdd E) ⟨hTmem, hE⟩).trans (by linarith)
      · exact le_rfl
  have hcdf : ∀ t ∈ Icc b T, (expMeasure 1).real {E | τ E ≤ t} = 1 - Real.exp (-H t) := by
    intro t ht
    have hset : {E | τ E ≤ t} = Iic (H t) := by
      ext E
      exact hτle E t ht
    rw [hset, ← cdf_eq_real, cdf_expMeasure_eq one_pos]
    simp [hH0 t ht]
  have hsurv : ∀ u ∈ Icc b T, (expMeasure 1).real {E | u < τ E} = Real.exp (-H u) := by
    intro u hu
    have hset : {E | u < τ E} = {E | τ E ≤ u}ᶜ := by
      ext E
      simp
    rw [hset, probReal_compl_eq_one_sub (measurableSet_le hτmono.measurable measurable_const),
      hcdf u hu]
    ring
  refine ⟨τ, hτmono.measurable, fun t ht => ?_⟩
  rw [hcdf t ht, ← integral_mul_exp_neg_integral (hsub ht)]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le ht.1] at hu
  simp only [hsurv u ⟨hu.1, hu.2.trans ht.2⟩, hHdef]

/-- **Survival function of a lifetime with a constant hazard rate.** Let `τ` be a measurable real
random variable under a probability measure `μ`, and let `T` and `κ` be real. Suppose that `τ` has
the constant hazard rate `κ` from `T`: for every `t ≥ T`, `μ(τ ≤ t) = ∫ u in T..t, κ * μ(τ > u)`.
Then `μ(τ > t) = exp (-κ (t - T))` for every `t ≥ T`.

Source: derived here, from `measureReal_lt_eq_exp_of_hazard`. -/
theorem measureReal_lt_eq_exp_of_constant_hazard {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {τ : Ω → ℝ} (hτ : Measurable τ) {T κ : ℝ}
    (hhaz : ∀ t, T ≤ t → μ.real {ω | τ ω ≤ t} = ∫ u in T..t, κ * μ.real {ω | u < τ ω}) :
    ∀ t, T ≤ t → μ.real {ω | t < τ ω} = Real.exp (-(κ * (t - T))) := by
  intro t ht
  rw [measureReal_lt_eq_exp_of_hazard (hazard := fun _ => κ) hτ ht intervalIntegrable_const
    (fun s hs => hhaz s hs.1) t ⟨ht, le_rfl⟩, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm]

/-- **Density of a lifetime with a constant hazard rate.** Let `τ` be a measurable real random
variable under a probability measure `μ`, and let `T` and `κ` be real. Suppose that `τ` has the
constant hazard rate `κ` from `T`: for every `t ≥ T`, `μ(τ ≤ t) = ∫ u in T..t, κ * μ(τ > u)`.
Then at every `t > T` the distribution function `s ↦ μ(τ ≤ s)` has derivative `κ μ(τ > t)`.

Source: derived here, from `measureReal_lt_eq_exp_of_constant_hazard`. -/
theorem hasDerivAt_measureReal_le_of_constant_hazard {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {τ : Ω → ℝ} (hτ : Measurable τ) {T κ : ℝ}
    (hhaz : ∀ t, T ≤ t → μ.real {ω | τ ω ≤ t} = ∫ u in T..t, κ * μ.real {ω | u < τ ω}) :
    ∀ t, T < t → HasDerivAt (fun s => μ.real {ω | τ ω ≤ s}) (κ * μ.real {ω | t < τ ω}) t := by
  intro t ht
  have hS := measureReal_lt_eq_exp_of_constant_hazard hτ hhaz
  have hcompl : ∀ s, μ.real {ω | τ ω ≤ s} = 1 - μ.real {ω | s < τ ω} := by
    intro s
    have hset : {ω | s < τ ω} = {ω | τ ω ≤ s}ᶜ := by
      ext ω
      simp
    rw [hset, probReal_compl_eq_one_sub (s := {ω | τ ω ≤ s}) (hτ measurableSet_Iic)]
    ring
  have heq : (fun s => μ.real {ω | τ ω ≤ s}) =ᶠ[nhds t]
      fun s => 1 - Real.exp (-(κ * (s - T))) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [hcompl, hS s hs.le]
  have hd : HasDerivAt (fun s => 1 - Real.exp (-(κ * (s - T))))
      (κ * Real.exp (-(κ * (t - T)))) t := by
    have h1 : HasDerivAt (fun s : ℝ => -(κ * (s - T))) (-(κ * 1)) t :=
      (((hasDerivAt_id' t).sub_const T).const_mul κ).neg
    convert h1.exp.const_sub 1 using 1
    ring
  rw [hS t ht.le]
  exact hd.congr_of_eventuallyEq heq

end ProbabilityTheory
