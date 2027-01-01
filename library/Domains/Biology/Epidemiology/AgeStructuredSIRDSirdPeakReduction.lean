/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.AgeStructuredSIRD
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import all Domains.Biology.Epidemiology.AgeStructuredSIRD
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import MathlibExt.Analysis.ODE.IntegralEquationComparison

/-!
# Vaccination lowers the epidemic peak in the one-class SIRD model

This module proves one theorem about the age-structured SIRD model with a single class. Two
trajectories start at the same state of the population box, with at least one infection and
enough susceptibles for the infected count to grow. One has a nonnegative vaccination rate that
is positive on some `[0, δ]` with `δ > 0` and integrable on every `[0, T]`; the other has no
vaccination. Both infected counts have a maximum on `[0, ∞)`, and the vaccinated maximum is
strictly smaller.

## Main results

* `WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.sird_peak_reduction`

## Proof

Write `β = λ M / N`, `γ` for the removal rate and `w` for the efficacy times the vaccination
rate, so that `S' = -(β I + w) S` and `I' = (β S - γ) I` in integral form. Both counts stay
nonnegative by `MathlibExt.Analysis.ODE.nonneg_of_integral_eq`, so `S` is nonincreasing. If `S`
stayed above `γ / β`, then `I` would be nondecreasing and `S` would fall at least at the rate
`γ I(0)`, which is impossible for a nonnegative count. Hence `S(τ) = γ / β` at some time `τ`,
and `I` is nondecreasing before `τ` and nonincreasing after it, so its maximum is `I(τ)`.

On `[0, τ]` the count `S` is at least `γ / β`, so `log S` is absolutely continuous there, and
`S + I - (γ / β) log S` decreases by exactly `∫ w (S - γ / β)` over `[0, τ]`. At their respective
threshold times both trajectories have `S = γ / β`, so the two maxima differ by this integral. It is
zero without vaccination, and positive when the rate is positive on some `[0, δ]`, because
`S(0) > γ / β`.

## References

* The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
  locates peak reduction in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
  arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer].
-/

public section

namespace WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted

open Domains.Biology.Epidemiology.AgeStructuredSIRD
open MeasureTheory Set

/-! ### Scalar integral equations -/

private lemma continuousOn_Ici_of_integral_eq {y f : ℝ → ℝ}
    (hf : ∀ t ≥ 0, IntervalIntegrable f volume 0 t)
    (hy : ∀ t ≥ 0, y t = y 0 + ∫ r in (0 : ℝ)..t, f r) : ContinuousOn y (Ici 0) := by
  intro t ht
  have ht' : (0 : ℝ) ≤ t + 1 := add_nonneg ht zero_le_one
  have h := (intervalIntegral.continuousOn_primitive_interval' (hf (t + 1) ht')
    left_mem_uIcc).const_add (y 0)
  rw [uIcc_of_le ht'] at h
  exact ((h.congr fun s hs => hy s hs.1) t ⟨ht, (lt_add_one t).le⟩).mono_of_mem_nhdsWithin <|
    mem_nhdsWithin.2 ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun s hs => ⟨hs.2, hs.1.le⟩⟩

private lemma sub_eq_integral {y f : ℝ → ℝ}
    (hf : ∀ t ≥ 0, IntervalIntegrable f volume 0 t)
    (hy : ∀ t ≥ 0, y t = y 0 + ∫ r in (0 : ℝ)..t, f r) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    y b - y a = ∫ r in a..b, f r := by
  rw [← intervalIntegral.integral_interval_sub_left (hf b hb) (hf a ha), hy b hb, hy a ha]
  exact add_sub_add_left_eq_sub _ _ _

/-- A solution of `y' = g y` stays nonnegative if `0 ≤ y 0` and `g` has a continuous upper
bound. -/
private lemma nonneg_of_linear {y g φ : ℝ → ℝ} (hy₀ : 0 ≤ y 0)
    (hgy : ∀ t ≥ 0, IntervalIntegrable (fun r => g r * y r) volume 0 t)
    (hy : ∀ t ≥ 0, y t = y 0 + ∫ r in (0 : ℝ)..t, g r * y r)
    (hφ : ContinuousOn φ (Ici 0)) (hg : ∀ t ≥ 0, g t ≤ φ t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ y t := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0))
  refine MathlibExt.Analysis.ODE.nonneg_of_integral_eq (ι := Unit) (y := fun _ => y)
    (f := fun _ r => g r * y r) (T := t) (K := K) ((norm_nonneg _).trans (hK 0 ⟨le_rfl, ht⟩))
    (fun _ => (continuousOn_Ici_of_integral_eq hgy hy).mono Icc_subset_Ici_self) (fun _ => hy₀)
    (fun _ => (intervalIntegrable_iff_integrableOn_Icc_of_le ht).1 (hgy t ht))
    (fun _ s hs => hy s hs.1) (fun _ r hr hneg => ?_) () ⟨ht, le_rfl⟩
  have h : g r ≤ K := (hg r hr.1).trans ((Real.le_norm_self _).trans (hK r hr))
  rw [Finset.univ_unique, Finset.sum_singleton, max_eq_left (neg_nonneg.2 hneg.le), mul_neg,
    neg_neg]
  exact mul_le_mul_of_nonpos_right h hneg.le

/-- Along a solution of `y' = g y` in integral form that stays above a positive constant, the
integral of `g` is the increment of `log y`. -/
private lemma integral_eq_log_sub_log {y g : ℝ → ℝ} {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T)
    (hgy : ∀ t ≥ 0, IntervalIntegrable (fun r => g r * y r) volume 0 t)
    (hy : ∀ t ≥ 0, y t = y 0 + ∫ r in (0 : ℝ)..t, g r * y r) (hcy : ∀ t ∈ Icc 0 T, c ≤ y t) :
    ∫ r in (0 : ℝ)..T, g r = Real.log (y T) - Real.log (y 0) := by
  have h₀ : (0 : ℝ) ∈ uIcc 0 T := left_mem_uIcc
  have huIcc : uIcc 0 T = Icc 0 T := uIcc_of_le hT
  have hac : AbsolutelyContinuousOnInterval y 0 T :=
    ((contDiffOn_const (c := y 0)).absolutelyContinuousOnInterval.add
      ((hgy T hT).absolutelyContinuousOnInterval_intervalIntegral h₀)).congr
      fun t ht => (hy t (huIcc ▸ ht).1).symm
  obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn hac.continuousOn
  obtain ⟨K, hK⟩ := (Real.contDiffOn_log.mono (t := Icc c B) fun r hr =>
    (hc.trans_le hr.1).ne').exists_lipschitzOnWith one_ne_zero (convex_Icc c B) isCompact_Icc
  have hlog : AbsolutelyContinuousOnInterval (Real.log ∘ y) 0 T :=
    hK.comp_absolutelyContinuousOnInterval
      (fun t ht => ⟨hcy t (huIcc ▸ ht), (Real.le_norm_self _).trans (hB t ht)⟩) hac
  refine Eq.trans (intervalIntegral.integral_congr_ae ?_) hlog.integral_deriv_eq_sub
  filter_upwards [(hgy T hT).ae_hasDerivAt_integral, Measure.ae_ne volume 0,
    Measure.ae_ne volume T] with t ht ht₀ htT htmem
  have ht' : t ∈ uIcc 0 T := uIoc_subset_uIcc htmem
  have htI : t ∈ Icc 0 T := huIcc ▸ ht'
  have hpos : 0 < y t := hc.trans_le (hcy t htI)
  have hd : HasDerivAt y (g t * y t) t := by
    refine ((ht ht' 0 h₀).const_add (y 0)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (htI.1.lt_of_ne' ht₀)] with s hs
    exact hy s (le_of_lt hs)
  change g t = deriv (fun s => Real.log (y s)) t
  rw [(hd.log hpos.ne').deriv, mul_div_cancel_right₀ _ hpos.ne']

/-! ### The one-class epidemic with a removal of susceptibles -/

/-- The integral form of `S' = -(β I + w) S`, `I' = (β S - γ) I` on `[0, ∞)`, for a nonnegative
removal rate `w` of susceptibles that is integrable on each `[0, t]`. -/
private structure Epidemic (β γ : ℝ) (w S I : ℝ → ℝ) : Prop where
  rate_nonneg : ∀ t ≥ 0, 0 ≤ w t
  rate_int : ∀ t ≥ 0, IntervalIntegrable w volume 0 t
  susceptible_int : ∀ t ≥ 0, IntervalIntegrable (fun r => -(β * I r + w r) * S r) volume 0 t
  infected_int : ∀ t ≥ 0, IntervalIntegrable (fun r => (β * S r - γ) * I r) volume 0 t
  susceptible_eq : ∀ t ≥ 0, S t = S 0 + ∫ r in (0 : ℝ)..t, -(β * I r + w r) * S r
  infected_eq : ∀ t ≥ 0, I t = I 0 + ∫ r in (0 : ℝ)..t, (β * S r - γ) * I r

namespace Epidemic

variable {β γ : ℝ} {w S I : ℝ → ℝ}

private lemma continuousOn_susceptible (h : Epidemic β γ w S I) : ContinuousOn S (Ici 0) :=
  continuousOn_Ici_of_integral_eq h.susceptible_int h.susceptible_eq

private lemma continuousOn_infected (h : Epidemic β γ w S I) : ContinuousOn I (Ici 0) :=
  continuousOn_Ici_of_integral_eq h.infected_int h.infected_eq

private lemma susceptible_nonneg (h : Epidemic β γ w S I) (hS₀ : 0 ≤ S 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ S t :=
  nonneg_of_linear hS₀ h.susceptible_int h.susceptible_eq
    (h.continuousOn_infected.const_mul β).neg
    (fun r hr => neg_le_neg (le_add_of_nonneg_right (h.rate_nonneg r hr))) ht

private lemma infected_nonneg (h : Epidemic β γ w S I) (hI₀ : 0 ≤ I 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ I t :=
  nonneg_of_linear hI₀ h.infected_int h.infected_eq
    ((h.continuousOn_susceptible.const_mul β).sub continuousOn_const) (fun _ _ => le_rfl) ht

private lemma antitoneOn_susceptible (h : Epidemic β γ w S I) (hβ : 0 < β) (hS₀ : 0 ≤ S 0)
    (hI₀ : 0 ≤ I 0) : AntitoneOn S (Ici 0) := by
  intro a ha b hb hab
  have hinc := sub_eq_integral h.susceptible_int h.susceptible_eq ha hb
  have hle : 0 ≤ ∫ r in a..b, -(-(β * I r + w r) * S r) :=
    intervalIntegral.integral_nonneg hab fun r hr => by
      have hr₀ : 0 ≤ r := le_trans ha hr.1
      rw [neg_mul, neg_neg]
      exact mul_nonneg (add_nonneg (mul_nonneg hβ.le (h.infected_nonneg hI₀ hr₀))
        (h.rate_nonneg r hr₀)) (h.susceptible_nonneg hS₀ hr₀)
  rw [intervalIntegral.integral_neg] at hle
  linarith

/-- The susceptible count reaches the threshold `γ / β`. -/
private lemma exists_susceptible_eq (h : Epidemic β γ w S I) (hβ : 0 < β) (hγ : 0 < γ)
    (hS₀ : γ / β ≤ S 0) (hI₀ : 0 < I 0) : ∃ τ ≥ 0, S τ = γ / β := by
  have hc : 0 < γ / β := div_pos hγ hβ
  suffices hex : ∃ T ≥ 0, S T ≤ γ / β by
    obtain ⟨T, hT, hST⟩ := hex
    obtain ⟨τ, hτ, hSτ⟩ := intermediate_value_Icc' hT
      (h.continuousOn_susceptible.mono Icc_subset_Ici_self) ⟨hST, hS₀⟩
    exact ⟨τ, hτ.1, hSτ⟩
  by_contra! hgt
  have hI (t : ℝ) (ht : 0 ≤ t) : I 0 ≤ I t := by
    have hinc := sub_eq_integral h.infected_int h.infected_eq le_rfl ht
    have hle : 0 ≤ ∫ r in (0 : ℝ)..t, (β * S r - γ) * I r :=
      intervalIntegral.integral_nonneg ht fun r hr =>
        mul_nonneg (sub_nonneg.2 ((div_lt_iff₀' hβ).1 (hgt r hr.1)).le)
          (h.infected_nonneg hI₀.le hr.1)
    linarith
  have hT : 0 ≤ S 0 / (γ * I 0) := div_nonneg (hc.le.trans hS₀) (mul_pos hγ hI₀).le
  have hle : ∫ r in (0 : ℝ)..S 0 / (γ * I 0), -(β * I r + w r) * S r ≤
      ∫ _ in (0 : ℝ)..S 0 / (γ * I 0), -(γ * I 0) := by
    refine intervalIntegral.integral_mono_on hT (h.susceptible_int _ hT)
      intervalIntegrable_const fun r hr => ?_
    rw [neg_mul, neg_le_neg_iff]
    calc γ * I 0 = β * I 0 * (γ / β) := by field_simp
      _ ≤ (β * I r + w r) * S r :=
        mul_le_mul ((mul_le_mul_of_nonneg_left (hI r hr.1) hβ.le).trans
          (le_add_of_nonneg_right (h.rate_nonneg r hr.1))) (hgt r hr.1).le hc.le
          (add_nonneg (mul_nonneg hβ.le (h.infected_nonneg hI₀.le hr.1)) (h.rate_nonneg r hr.1))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_neg,
    div_mul_cancel₀ _ (mul_pos hγ hI₀).ne'] at hle
  linarith [h.susceptible_eq _ hT, hgt _ hT]

/-- The infected count is largest when the susceptible count is at the threshold. -/
private lemma infected_le (h : Epidemic β γ w S I) (hβ : 0 < β) (hS₀ : 0 ≤ S 0) (hI₀ : 0 ≤ I 0)
    {τ : ℝ} (hτ : 0 ≤ τ) (hSτ : S τ = γ / β) {t : ℝ} (ht : 0 ≤ t) : I t ≤ I τ := by
  have hanti := h.antitoneOn_susceptible hβ hS₀ hI₀
  rcases le_total t τ with htτ | htτ
  · have hinc := sub_eq_integral h.infected_int h.infected_eq ht hτ
    have hle : 0 ≤ ∫ r in t..τ, (β * S r - γ) * I r :=
      intervalIntegral.integral_nonneg htτ fun r hr => by
        have hr₀ : 0 ≤ r := ht.trans hr.1
        have hSr : γ / β ≤ S r := hSτ ▸ hanti hr₀ hτ hr.2
        exact mul_nonneg (sub_nonneg.2 ((div_le_iff₀' hβ).1 hSr)) (h.infected_nonneg hI₀ hr₀)
    linarith
  · have hinc := sub_eq_integral h.infected_int h.infected_eq hτ ht
    have hle : 0 ≤ ∫ r in τ..t, -((β * S r - γ) * I r) :=
      intervalIntegral.integral_nonneg htτ fun r hr => by
        have hr₀ : 0 ≤ r := hτ.trans hr.1
        have hSr : S r ≤ γ / β := hSτ ▸ hanti hτ hr₀ hr.1
        exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.2 ((le_div_iff₀' hβ).1 hSr)) (h.infected_nonneg hI₀ hr₀))
    rw [intervalIntegral.integral_neg] at hle
    linarith

private lemma intervalIntegrable_excess (h : Epidemic β γ w S I) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun r => w r * (S r - γ / β)) volume 0 t :=
  (h.rate_int t ht).mul_continuousOn <| (uIcc_of_le ht).symm ▸
    (h.continuousOn_susceptible.mono Icc_subset_Ici_self).sub continuousOn_const

/-- The infected count at the threshold time, in terms of the initial counts and of the removed
susceptibles in excess of the threshold. -/
private lemma infected_threshold_eq (h : Epidemic β γ w S I) (hβ : 0 < β) (hγ : 0 < γ)
    (hS₀ : 0 ≤ S 0) (hI₀ : 0 ≤ I 0) {τ : ℝ} (hτ : 0 ≤ τ) (hSτ : S τ = γ / β) :
    I τ = S 0 + I 0 - γ / β + γ / β * (Real.log (γ / β) - Real.log (S 0)) -
      ∫ r in (0 : ℝ)..τ, w r * (S r - γ / β) := by
  have hrate : IntervalIntegrable (fun r => -(β * I r + w r)) volume 0 τ :=
    (((h.continuousOn_infected.mono (uIcc_of_le hτ ▸ Icc_subset_Ici_self)).const_mul
      β).intervalIntegrable.add (h.rate_int τ hτ)).neg
  have hlog := integral_eq_log_sub_log (div_pos hγ hβ) hτ h.susceptible_int h.susceptible_eq
    fun t ht => hSτ ▸ h.antitoneOn_susceptible hβ hS₀ hI₀ ht.1 hτ ht.2
  have hsum : ∫ r in (0 : ℝ)..τ, w r * (S r - γ / β) =
      γ / β * (∫ r in (0 : ℝ)..τ, -(β * I r + w r)) -
        ((∫ r in (0 : ℝ)..τ, -(β * I r + w r) * S r) +
          ∫ r in (0 : ℝ)..τ, (β * S r - γ) * I r) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (h.susceptible_int τ hτ) (h.infected_int τ hτ),
      ← intervalIntegral.integral_sub (hrate.const_mul _)
        ((h.susceptible_int τ hτ).add (h.infected_int τ hτ))]
    refine intervalIntegral.integral_congr fun r _ => ?_
    field_simp
    ring
  have hS := h.susceptible_eq τ hτ
  have hI := h.infected_eq τ hτ
  rw [hlog, hSτ] at hsum
  linarith

/-- If the rate is positive on an initial interval and S starts above the threshold, the
correction integral up to the threshold time is strictly positive. -/
private lemma integral_excess_pos (h : Epidemic β γ w S I) (hβ : 0 < β) (hS₀ : γ / β < S 0)
    (hS₀' : 0 ≤ S 0) (hI₀ : 0 ≤ I 0) {δ : ℝ} (hδ : 0 < δ) (hw : ∀ t ∈ Icc 0 δ, 0 < w t) {τ : ℝ}
    (hτ : 0 ≤ τ) (hSτ : S τ = γ / β) : 0 < ∫ r in (0 : ℝ)..τ, w r * (S r - γ / β) := by
  have hanti := h.antitoneOn_susceptible hβ hS₀' hI₀
  have hτ₀ : 0 < τ := hτ.lt_of_ne fun h₀ => hS₀.ne' (h₀ ▸ hSτ)
  obtain ⟨η, hη, hηS⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
    ((h.continuousOn_susceptible 0 self_mem_Ici).eventually_const_lt hS₀)
  have hη' : 0 < min η (min δ τ) := lt_min hη (lt_min hδ hτ₀)
  have hητ : min η (min δ τ) ≤ τ := (min_le_right _ _).trans (min_le_right _ _)
  have hint := h.intervalIntegrable_excess hη'.le
  have hpos : 0 < ∫ r in (0 : ℝ)..min η (min δ τ), w r * (S r - γ / β) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hint (fun r hr => mul_pos
      (hw r ⟨hr.1.le, hr.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))⟩)
      (sub_pos.2 (hηS ⟨hr.1.le, hr.2.trans_le (min_le_left _ _)⟩))) hη'
  have hrest : 0 ≤ ∫ r in min η (min δ τ)..τ, w r * (S r - γ / β) :=
    intervalIntegral.integral_nonneg hητ fun r hr => by
      have hr₀ : 0 ≤ r := hη'.le.trans hr.1
      exact mul_nonneg (h.rate_nonneg r hr₀) (sub_nonneg.2 (hSτ ▸ hanti hr₀ hτ hr.2))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint
    (hint.symm.trans (h.intervalIntegrable_excess hτ))]
  exact add_pos_of_pos_of_nonneg hpos hrest

end Epidemic

/-! ### The peak comparison -/

/-- A coordinate of a solution satisfies the integral equation of the same coordinate of the
field. -/
private lemma coordinate_eq {p : Parameters 1} {u : ℝ → Fin 1 → ℝ} {x : ℝ → State 1}
    (hx : p.IsSolutionOn u x (Ici 0)) (L : State 1 →L[ℝ] ℝ) {f : ℝ → ℝ}
    (hf : ∀ r, L (p.field (x r) (u r)) = f r) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable f volume 0 t ∧ L (x t) = L (x 0) + ∫ r in (0 : ℝ)..t, f r := by
  obtain ⟨hint, heq⟩ := hx t ht
  obtain rfl : (fun r => L (p.field (x r) (u r))) = f := funext hf
  refine ⟨⟨L.integrable_comp hint.1, L.integrable_comp hint.2⟩, ?_⟩
  rw [L.intervalIntegral_comp_comm hint, ← map_add, ← heq]

/-- A one-class solution, in the scalar form `Epidemic`. -/
private lemma epidemic_of_isSolutionOn {p : Parameters 1} {u : ℝ → Fin 1 → ℝ} {x : ℝ → State 1}
    (hu : ∀ t ≥ 0, 0 ≤ u t 0) (hint : ∀ T ≥ 0, IntervalIntegrable u volume 0 T)
    (hx : p.IsSolutionOn u x (Ici 0)) :
    Epidemic (p.transmission * p.contact 0 0 / p.size 0) (p.removal 0)
      (fun t => p.efficacy 0 * u t 0) (fun t => (x t).1.1 0) (fun t => (x t).1.2 0) := by
  have hforce (i : Fin 1 → ℝ) :
      p.force i 0 = p.transmission * p.contact 0 0 / p.size 0 * i 0 := by
    rw [Parameters.force, Finset.univ_unique, Finset.sum_singleton]
    change p.transmission * (p.contact 0 0 * i 0 / p.size 0) = _
    ring
  let P : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let F := ContinuousLinearMap.fst ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ((Fin 1 → ℝ) × (Fin 1 → ℝ))
  have hS (t : ℝ) (ht : t ≥ 0) := coordinate_eq hx
    (P ∘L ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ) ∘L F)
    (f := fun r => -(p.transmission * p.contact 0 0 / p.size 0 * (x r).1.2 0 +
      p.efficacy 0 * u r 0) * (x r).1.1 0)
    (fun r => by
      change -((x r).1.1 0 * p.force (x r).1.2 0) - p.efficacy 0 * u r 0 * (x r).1.1 0 = _
      rw [hforce]
      ring) ht
  have hI (t : ℝ) (ht : t ≥ 0) := coordinate_eq hx
    (P ∘L ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ) ∘L F)
    (f := fun r => (p.transmission * p.contact 0 0 / p.size 0 * (x r).1.1 0 - p.removal 0) *
      (x r).1.2 0)
    (fun r => by
      change (x r).1.1 0 * p.force (x r).1.2 0 - p.removal 0 * (x r).1.2 0 = _
      rw [hforce]
      ring) ht
  exact
    { rate_nonneg := fun t ht => mul_nonneg (p.efficacy_mem 0).1.le (hu t ht)
      rate_int := fun t ht =>
        IntervalIntegrable.const_mul (f := fun r => u r 0)
          ⟨P.integrable_comp (hint t ht).1, P.integrable_comp (hint t ht).2⟩ _
      susceptible_int := fun t ht => (hS t ht).1
      infected_int := fun t ht => (hI t ht).1
      susceptible_eq := fun t ht => (hS t ht).2
      infected_eq := fun t ht => (hI t ht).2 }

/-- Sonveaux, Prieur, Besançon and Winkin state that vaccination strictly lowers the peak
infected count in one class under the following conditions. Start both trajectories at the
same admissible state with at least one infection and `λ M S(0) > N γ`, where `γ` is the
removal rate. Compare a locally integrable nonnegative input positive throughout some `[0,δ]`
with `δ > 0` to no vaccination. Both maxima on the half-line are attained.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates peak reduction in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem sird_peak_reduction (p : Parameters 1) (u : ℝ → Fin 1 → ℝ)
    (hu : ∀ t ≥ 0, 0 ≤ u t 0) (hint : ∀ T ≥ 0, IntervalIntegrable u volume 0 T)
    (hstart : ∃ δ > 0, ∀ t ∈ Icc 0 δ, 0 < u t 0)
    (x y : ℝ → State 1) (h₀ : x 0 ∈ p.box) (heq : y 0 = x 0) (hi : 1 ≤ (x 0).1.2 0)
    (hs : p.size 0 * p.removal 0 < p.transmission * p.contact 0 0 * (x 0).1.1 0)
    (hx : p.IsSolutionOn u x (Ici 0)) (hy : p.IsSolutionOn 0 y (Ici 0)) :
    ∃ a b : ℝ, IsGreatest ((fun t => (x t).1.2 0) '' Ici 0) a ∧
      IsGreatest ((fun t => (y t).1.2 0) '' Ici 0) b ∧ a < b := by
  have hN : 0 < p.size 0 := p.size_pos 0
  have hγ : 0 < p.removal 0 := p.removal_pos 0
  have hS₀ : 0 ≤ (x 0).1.1 0 := (h₀ 0).1
  have hI₀ : 0 < (x 0).1.2 0 := zero_lt_one.trans_le hi
  have hβ : 0 < p.transmission * p.contact 0 0 / p.size 0 :=
    div_pos (pos_of_mul_pos_left ((mul_pos hN hγ).trans hs) hS₀) hN
  have hc : p.removal 0 / (p.transmission * p.contact 0 0 / p.size 0) < (x 0).1.1 0 := by
    rw [div_lt_iff₀' hβ, div_mul_eq_mul_div, lt_div_iff₀' hN]
    exact hs
  have hX := epidemic_of_isSolutionOn hu hint hx
  have hY := epidemic_of_isSolutionOn (fun _ _ => le_rfl)
    (fun _ _ => intervalIntegrable_const (c := (0 : Fin 1 → ℝ))) hy
  obtain ⟨δ, hδ, hpos⟩ := hstart
  obtain ⟨τ, hτ, hSτ⟩ := hX.exists_susceptible_eq hβ hγ hc.le hI₀
  obtain ⟨σ, hσ, hSσ⟩ := hY.exists_susceptible_eq hβ hγ (heq ▸ hc.le) (heq ▸ hI₀)
  refine ⟨(x τ).1.2 0, (y σ).1.2 0, ⟨⟨τ, hτ, rfl⟩, ?_⟩, ⟨⟨σ, hσ, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hX.infected_le hβ hS₀ hI₀.le hτ hSτ ht
  · rintro _ ⟨t, ht, rfl⟩
    exact hY.infected_le hβ (heq ▸ hS₀) (heq ▸ hI₀.le) hσ hSσ ht
  · have hexcess := hX.integral_excess_pos hβ hc hS₀ hI₀.le hδ
      (fun t ht => mul_pos (p.efficacy_mem 0).1 (hpos t ht)) hτ hSτ
    have hxτ := hX.infected_threshold_eq hβ hγ hS₀ hI₀.le hτ hSτ
    have hyσ := hY.infected_threshold_eq hβ hγ (heq ▸ hS₀) (heq ▸ hI₀.le) hσ hSσ
    simp only [Pi.zero_apply, mul_zero, zero_mul, intervalIntegral.integral_zero, sub_zero, heq]
      at hyσ
    linarith

end WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted
