/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal quarantine from a crossing of the incubation density ratio

In Wang and Wang's model, `p x` is the uninfected feature density and `g x y` is the
infected joint density: the infected feature density times the conditional incubation
density at time `y`. Both feature densities use the same reference measure `μ`.
For positive durations `t x`, the cost is `∫ x, p x * t x ∂μ`, and detection is the
mass under the graph of `t` in the infected population. With normalized densities on
positive incubation times, its complement is the probability of escape.

We prove a sufficient version of the rule for decreasing and unimodal densities. If
the density superlevel interval starts after zero, its right endpoint must also beat
immediate release in the pointwise Lagrangian: the total density accumulated before
release must be at least the threshold times duration. The counterexample in the test
module shows why checking the right endpoint alone does not suffice.

Source: Ruoyu Wang and Qihua Wang, *Determination and estimation of optimal quarantine
duration for infectious diseases with application to data analysis of COVID-19*, §2,
problem (1) and Theorem 1, <https://doi.org/10.1111/biom.13444>. The sufficient condition
and the comparison against arbitrary feasible rules below are derived here.
-/

@[expose] public section

namespace Epidemiology.OptimalQuarantine

open MeasureTheory Set

/-- A supported right crossing of level `k` at time `s > 0` has `g(s) = k` and
`g < k` after `s`. For some `a ∈ [0,s]`, the density is below `k` on `(0,a)` and
above `k` on `(a,s)`. If `a > 0`, the total mass on `(0,s]` must also be at least
`k * s`. There is no condition on the density at the left endpoint `a`. -/
structure SupportedCrossing (g : ℝ → ℝ) (k s : ℝ) : Prop where
  pos : 0 < s
  level : g s = k
  after : ∀ y, s < y → g y < k
  leftEndpoint : ∃ a ∈ Icc 0 s, (∀ y ∈ Ioo 0 a, g y < k) ∧
    (∀ y ∈ Ioo a s, k < g y) ∧ (0 < a → k * s ≤ ∫ y in 0..s, g y)

/-- For a strictly decreasing density on positive times, each positive root of `g s = k`
is a supported right crossing of `k`, with left endpoint zero. -/
theorem SupportedCrossing.of_strictAntiOn {g : ℝ → ℝ} {k s : ℝ}
    (hg : StrictAntiOn g (Ioi 0)) (hs : 0 < s) (heq : g s = k) : SupportedCrossing g k s := by
  subst k
  refine ⟨hs, rfl, fun _ hy => hg hs (hs.trans hy) hy, 0, ⟨le_rfl, hs.le⟩, ?_,
    fun _ hy => hg hy.1 hs hy.2, ?_⟩
  · intro y hy
    exact (hy.1.asymm hy.2).elim
  · intro h
    exact (lt_irrefl _ h).elim

/-- Wang and Wang's release time is the supremum of positive `y` with `c ≤ g(x,y)/p(x)`,
where `g` is the infected joint density and `p` the uninfected feature density. Used with
positive `p(x)` and a nonempty bounded superlevel set. -/
noncomputable def densityRatioDuration {X : Type*} (p : X → ℝ) (g : X → ℝ → ℝ)
    (c : ℝ) (x : X) : ℝ := sSup {y : ℝ | 0 < y ∧ c ≤ g x y / p x}

/-- At a positive uninfected feature density, a supported crossing of `c * p(x)` is the
supremum defining the density-ratio release time. -/
theorem SupportedCrossing.duration_eq {X : Type*} {p : X → ℝ} {g : X → ℝ → ℝ}
    {c s : ℝ} {x : X} (h : SupportedCrossing (g x) (c * p x) s) (hp : 0 < p x) :
    densityRatioDuration p g c x = s := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨h.pos, (le_div_iff₀ hp).2 h.level.ge⟩, ?_⟩
  intro y hy
  exact le_of_not_gt fun hys => (h.after y hys).not_ge ((le_div_iff₀ hp).1 hy.2)

/-- The oriented integral of `g` from zero to `t`. When `0 ≤ t` and `g` is interval
integrable from zero to `t`, integrating the infected joint density at a fixed feature
gives the mass on `(0,t]` per unit of feature measure, not a probability by itself. -/
noncomputable def detectionWeight (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ y in 0..t, g y

/-- One minus the integral over features of the infected mass accumulated before release.
For a normalized infected joint density supported on positive times this is the escape
probability of Wang and Wang, §2. -/
noncomputable def escape {X : Type*} [MeasurableSpace X] (μ : Measure X) (g : X → ℝ → ℝ)
    (t : X → ℝ) : ℝ := 1 - ∫ x, detectionWeight (g x) (t x) ∂μ

/-- For `μ`-almost every feature `x`, the duration `t x` is positive and `g x` is interval
integrable from zero to `t x`. The weighted cost and detection weight are both `μ`-integrable.
No condition on the inner integral is imposed at exceptional features in a `μ`-null set. -/
structure Admissible {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : X → ℝ)
    (g : X → ℝ → ℝ) (t : X → ℝ) : Prop where
  positive : ∀ᵐ x ∂μ, 0 < t x
  intervalIntegrable : ∀ᵐ x ∂μ, IntervalIntegrable (g x) volume 0 (t x)
  cost : Integrable (fun x => p x * t x) μ
  detection : Integrable (fun x => detectionWeight (g x) (t x)) μ

private theorem SupportedCrossing.gap_pos {g : ℝ → ℝ} {k s t : ℝ} (h : SupportedCrossing g k s)
    (ht : 0 < t) (hsInt : IntervalIntegrable g volume 0 s)
    (htInt : IntervalIntegrable g volume 0 t) (hne : t ≠ s) :
    detectionWeight g t - k * t < detectionWeight g s - k * s := by
  unfold detectionWeight
  rcases lt_or_gt_of_ne hne with hts | hst
  · obtain ⟨a, _, hleft, hmid, harea⟩ := h.leftEndpoint
    by_cases hta : t ≤ a
    · have hconst : IntervalIntegrable (fun _ => k) volume 0 t := intervalIntegrable_const
      have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on (hconst.sub htInt)
        (fun y hy => sub_pos.mpr (hleft y ⟨hy.1, hy.2.trans_le hta⟩)) ht
      rw [intervalIntegral.integral_sub hconst htInt, intervalIntegral.integral_const,
        smul_eq_mul, sub_zero] at hpos
      linarith [harea (ht.trans_le hta)]
    have hi := htInt.symm.trans hsInt
    have hconst : IntervalIntegrable (fun _ => k) volume t s := intervalIntegrable_const
    have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on (hi.sub hconst)
      (fun y hy => sub_pos.mpr (hmid y ⟨(lt_of_not_ge hta).trans hy.1, hy.2⟩)) hts
    rw [intervalIntegral.integral_sub hi hconst, intervalIntegral.integral_const,
      smul_eq_mul] at hpos
    linarith [intervalIntegral.integral_add_adjacent_intervals htInt hi]
  · have hi := hsInt.symm.trans htInt
    have hconst : IntervalIntegrable (fun _ => k) volume s t := intervalIntegrable_const
    have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on (hconst.sub hi)
      (fun y hy => sub_pos.mpr (h.after y hy.1)) hst
    rw [intervalIntegral.integral_sub hconst hi, intervalIntegral.integral_const,
      smul_eq_mul] at hpos
    linarith [intervalIntegral.integral_add_adjacent_intervals hsInt hi]

/-- Given two admissible rules and a positive common level `c`, suppose `s(x)` is a supported
right crossing of the joint density level `c * p(x)` almost everywhere. Any `t` with escape at most
that of `s` costs at least as much; equality holds exactly for rules equal almost everywhere.
This comparison does not require the feature measure to be discrete or atomless. -/
theorem optimal_of_supportedCrossing {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : X → ℝ} {g : X → ℝ → ℝ} {s t : X → ℝ} {c : ℝ} (hc : 0 < c)
    (hs : Admissible μ p g s) (ht : Admissible μ p g t)
    (hcross : ∀ᵐ x ∂μ, SupportedCrossing (g x) (c * p x) (s x))
    (hfeas : escape μ g t ≤ escape μ g s) :
    (∫ x, p x * s x ∂μ) ≤ (∫ x, p x * t x ∂μ) ∧
      ((∫ x, p x * s x ∂μ) = (∫ x, p x * t x ∂μ) ↔ s =ᵐ[μ] t) := by
  let L (u : X → ℝ) (x : X) := detectionWeight (g x) (u x) - c * (p x * u x)
  have hint {u} (hu : Admissible μ p g u) : Integrable (L u) μ :=
    hu.detection.sub (hu.cost.const_mul c)
  have hL {u} (hu : Admissible μ p g u) :
      (∫ x, L u x ∂μ) = 1 - escape μ g u - c * (∫ x, p x * u x ∂μ) := by
    unfold L escape
    rw [integral_sub hu.detection (hu.cost.const_mul c), integral_const_mul]
    ring
  have hpoint : ∀ᵐ x ∂μ, L t x ≤ L s x ∧ (L t x = L s x → s x = t x) := by
    filter_upwards [hcross, ht.positive, hs.intervalIntegrable, ht.intervalIntegrable]
      with x hx hpos hi hj
    by_cases heq : s x = t x
    · simp [L, heq]
    · have hlt : L t x < L s x := by
        simpa only [L, mul_assoc] using hx.gap_pos hpos hi hj (Ne.symm heq)
      exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩
  have hle := hpoint.mono fun _ h => h.1
  have hbound := integral_mono_ae (hint ht) (hint hs) hle
  rw [hL ht, hL hs] at hbound
  constructor
  · by_contra! hlt
    linarith [mul_lt_mul_of_pos_left hlt hc]
  · constructor
    · intro heq
      rw [heq] at hbound
      have he : (∫ x, L t x ∂μ) = ∫ x, L s x ∂μ := by
        rw [hL ht, hL hs, heq]
        linarith
      filter_upwards [hpoint, (integral_eq_iff_of_ae_le (hint ht) (hint hs) hle).mp he]
        with x hx he' using hx.2 he'
    · intro he
      exact integral_congr_ae (he.mono fun x hx => congrArg (p x * ·) hx)

/-- **Unique calibrated density-ratio rule on a positive bracket.** Suppose the reference
measure is nonzero, `p > 0` almost everywhere, and every level on `[lo,hi]` has an almost
sure supported right crossing and an admissible density-ratio rule. If its escape is
continuous on the bracket and the endpoint escapes bracket `ε`, there is exactly one level
there with escape `ε`. Its rule minimizes the weighted quarantine cost `∫ x, p x * t x ∂μ`
among admissible rules with escape at most `ε`; equal-cost competitors agree almost everywhere.
When `p` is a normalized uninfected feature density, this cost is the mean quarantine time
of uninfected individuals. This sufficient version of Wang and Wang, §2, Theorem 1, uses
the additional boundary comparison in `SupportedCrossing`. -/
theorem exists_unique_optimal_densityRatioDuration {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [NeZero μ] {p : X → ℝ} {g : X → ℝ → ℝ} {lo hi ε : ℝ}
    (hlo : 0 < lo) (hb : lo ≤ hi) (hp : ∀ᵐ x ∂μ, 0 < p x)
    (hcross : ∀ c ∈ Icc lo hi, ∀ᵐ x ∂μ, ∃ s, SupportedCrossing (g x) (c * p x) s)
    (hadm : ∀ c ∈ Icc lo hi, Admissible μ p g (densityRatioDuration p g c))
    (hcont : ContinuousOn (fun c => escape μ g (densityRatioDuration p g c)) (Icc lo hi))
    (hε : ε ∈ Icc (escape μ g (densityRatioDuration p g lo))
      (escape μ g (densityRatioDuration p g hi))) :
    ∃ c ∈ Icc lo hi, escape μ g (densityRatioDuration p g c) = ε ∧
      (∀ d ∈ Icc lo hi, escape μ g (densityRatioDuration p g d) = ε → d = c) ∧
      ∀ t, Admissible μ p g t → escape μ g t ≤ ε →
        (∫ x, p x * densityRatioDuration p g c x ∂μ) ≤ (∫ x, p x * t x ∂μ) ∧
        ((∫ x, p x * densityRatioDuration p g c x ∂μ) = (∫ x, p x * t x ∂μ) ↔
          densityRatioDuration p g c =ᵐ[μ] t) := by
  obtain ⟨c, hc, he⟩ := intermediate_value_Icc hb hcont hε
  have cross {d} (hd : d ∈ Icc lo hi) :
      ∀ᵐ x ∂μ, SupportedCrossing (g x) (d * p x) (densityRatioDuration p g d x) := by
    filter_upwards [hcross d hd, hp] with x hex hx
    obtain ⟨s, hs⟩ := hex
    rwa [hs.duration_eq (p := p) (g := g) hx]
  refine ⟨c, hc, he, ?_, fun t ht htε => optimal_of_supportedCrossing (hlo.trans_le hc.1)
    (hadm c hc) ht (cross hc) (htε.trans_eq he.symm)⟩
  intro d hd hde
  have h₁ := optimal_of_supportedCrossing (hlo.trans_le hc.1) (hadm c hc) (hadm d hd)
    (cross hc) (hde.trans he.symm).le
  have h₂ := optimal_of_supportedCrossing (hlo.trans_le hd.1) (hadm d hd) (hadm c hc)
    (cross hd) (he.trans hde.symm).le
  have heq := h₁.2.mp (le_antisymm h₁.1 h₂.1)
  obtain ⟨x, hx, hcx, hdx, hpx⟩ := (heq.and ((cross hc).and ((cross hd).and hp))).exists
  apply mul_right_cancel₀ hpx.ne'
  rw [← hdx.level, ← hcx.level, hx]

end Epidemiology.OptimalQuarantine
