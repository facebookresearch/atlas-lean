/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# Global stability of the infection-free age profile with nonlinear recidivism

`Model.converges` gives the three limits at each fixed age. The transport operator is
interpreted along characteristics, advancing both time and age at unit speed.

## References

The ATLAS page *Global stability of the infection-free state* credits:

* Fabio Sanchez, Juan G. Calvo, Esteban Segura, Zhilan Feng, "A partial differential equation
  model with age-structure and nonlinear recidivism: Conditions for a backward bifurcation and a
  general numerical implementation", Computers & Mathematics with Applications 78 (2019),
  3916–3930, <https://doi.org/10.1016/j.camwa.2019.06.021>. Published version of
  arXiv:1712.09105, cited next; locators there refer to the arXiv version (not read; unverified).
* Fabio Sanchez, Juan G. Calvo, Esteban Segura, Zhilan Feng, "A Partial Differential Equation
  Model with Age-Structure and Nonlinear Recidivism: Conditions for a Backward Bifurcation and a
  General Numerical Implementation", arXiv 2017: Section 2 (model), Section 3, Theorem 3.2,
  Section 4.2 and Conclusions (not read; unverified). <https://doi.org/10.48550/arXiv.1712.09105>
-/

open MeasureTheory Filter Topology Set

@[expose] public noncomputable section

namespace Domains.Biology.Epidemiology.AgeProfile

/-- The five continuous nonnegative rates and the nonnegative contact activity, all by age.
Only values on the nonnegative half-line enter the model. -/
structure Model where
  /-- Transmission rate. -/
  β : ℝ → ℝ
  /-- Exit rate. -/
  μ : ℝ → ℝ
  /-- Treatment rate. -/
  ϕ : ℝ → ℝ
  /-- Recovery rate. -/
  γ : ℝ → ℝ
  /-- Contact-driven relapse coefficient. -/
  ρ : ℝ → ℝ
  /-- Activity in proportional mixing. -/
  c : ℝ → ℝ
  /-- The rates are continuous and nonnegative at nonnegative ages. -/
  coeff : ∀ f ∈ ({β, μ, ϕ, γ, ρ} : Set (ℝ → ℝ)),
    ContinuousOn f (Ici 0) ∧ ∀ a ≥ 0, 0 ≤ f a
  /-- Activity is nonnegative at nonnegative ages. -/
  activity : ∀ a ≥ 0, 0 ≤ c a

/-- A proportion as a function of time and then age. -/
abbrev Profile := ℝ → ℝ → ℝ

namespace Model

variable (m : Model)

/-- Activity weighted by survival to age `a` in the stationary population. -/
def raw (a : ℝ) := m.c a * Real.exp (-(∫ h in (0 : ℝ)..a, m.μ h))

/-- Mixing density obtained by normalizing the survival-weighted activity over all ages. -/
def density (a : ℝ) := m.raw a / (∫ z in Ici (0 : ℝ), m.raw z)

/-- Cumulative transmission rate from birth to age `a`. -/
def cum (a : ℝ) := ∫ h in (0 : ℝ)..a, m.β h

/-- Critical reproduction number, the density-weighted mean cumulative transmission rate. -/
def RC := ∫ a in Ici (0 : ℝ), m.density a * m.cum a

/-- Basic reproduction number, discounting transmission by treatment and recovery. -/
def R0 := ∫ a in Ici (0 : ℝ), m.density a * (∫ h in (0 : ℝ)..a,
  m.β h * Real.exp (-(∫ z in h..a, m.ϕ z + m.γ z)))

/-- Force of infection at time `t`, averaging the infectious proportion over the mixing density. -/
def force (i : Profile) (t : ℝ) := ∫ a in Ici (0 : ℝ), i t a * m.density a

/-- The right derivative of `f` along the characteristic from `(t,a)` is `v`. -/
def char (f : Profile) (t a v : ℝ) : Prop :=
  HasDerivWithinAt (fun h => f (t + h) (a + h)) v (Ici 0) 0

/-- A solution has susceptible newborns, an integrable mixing integrand at every nonnegative
time, and nonnegative susceptible, infectious and temporarily recovered proportions summing
to one. Along every forward characteristic the proportions are continuous and satisfy the
three transport equations, including relapse from recovery at rate `ρ a * force i t`. -/
def sol (s i r : Profile) : Prop :=
  ∀ t ≥ 0, s t 0 = 1 ∧ i t 0 = 0 ∧ r t 0 = 0 ∧
    IntegrableOn (fun a => i t a * m.density a) (Ici 0) ∧
    ∀ a ≥ 0, 0 ≤ s t a ∧ 0 ≤ i t a ∧ 0 ≤ r t a ∧ s t a + i t a + r t a = 1 ∧
      (∀ g ∈ ({s, i, r} : Set Profile), ContinuousOn (fun h => g (t + h) (a + h)) (Ici 0)) ∧
      char s t a (-m.β a * s t a * m.force i t) ∧
      char i t a (m.β a * s t a * m.force i t - (m.ϕ a + m.γ a) * i t a +
        m.ρ a * r t a * m.force i t) ∧
      char r t a ((m.ϕ a + m.γ a) * i t a - m.ρ a * r t a * m.force i t)

variable {m} {s i r : Profile}

-- The relapse terms cancel in i + r = 1 - s. Only use the boundary after the birth time.
private lemma birth_bound (hs : m.sol s i r) {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hB : ∀ t ≥ T, m.force i t ≤ M) {t a : ℝ} (ha : 0 ≤ a) (ht : T + a ≤ t) :
    i t a + r t a ≤ M * m.cum a := by
  let u := t - a
  have hu : T ≤ u := le_sub_iff_add_le.mpr ht
  have hu₀ := hT.trans hu
  obtain ⟨hβ, hβ₀⟩ := m.coeff m.β (by simp)
  have hcont : ContinuousOn m.cum (Icc 0 a) := by
    rw [← uIcc_of_le ha]
    apply intervalIntegral.continuousOn_primitive_interval
    rw [uIcc_of_le ha]
    exact (hβ.mono Icc_subset_Ici_self).integrableOn_Icc
  have hbound : 1 - s (u + a) a ≤ M * m.cum a := by
    refine image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := a)
      (f := fun x => 1 - s (u + x) x) (f' := fun x => -(-m.β x * s (u + x) x * m.force i (u + x)))
      (B := fun x => M * m.cum x) (B' := fun x => M * m.β x)
      ?_ ?_ ?_ (continuousOn_const.mul hcont) ?_ ?_ (right_mem_Icc.mpr ha)
    · obtain ⟨_, _, _, _, hc, _⟩ := (hs u hu₀).2.2.2.2 0 le_rfl
      have hsc := hc s (by simp)
      simp only [zero_add] at hsc
      exact continuousOn_const.sub (hsc.mono Icc_subset_Ici_self)
    · intro x hx
      obtain ⟨_, _, _, _, _, hd, _⟩ := (hs (u + x) (add_nonneg hu₀ hx.1)).2.2.2.2 x hx.1
      -- Recenter the right derivative from an increment of zero to age x.
      unfold char at hd
      have h := hd.comp_of_eq x ((hasDerivWithinAt_id x (Ici x)).sub_const x)
        (fun _ hy => sub_nonneg.mpr hy) (sub_self x).symm
      simpa [Function.comp_def, add_assoc] using h.const_sub 1
    · simp [cum, (hs u hu₀).1]
    · intro x hx
      have hc := hβ.mono (show Ioi x ⊆ Ici 0 from fun _ hy => hx.1.trans (le_of_lt hy))
      exact (intervalIntegral.integral_hasDerivWithinAt_right
        (ContinuousOn.intervalIntegrable_of_Icc hx.1 (hβ.mono Icc_subset_Ici_self))
        (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi x)
        ((hβ x hx.1).mono fun _ hy => hx.1.trans (le_of_lt hy))).const_mul M
    · intro x hx
      obtain ⟨hs₀, hi, hr, he, _⟩ := (hs (u + x) (add_nonneg hu₀ hx.1)).2.2.2.2 x hx.1
      rw [neg_mul, neg_mul, neg_neg, mul_comm M, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        (hB _ (hu.trans (le_add_of_nonneg_right hx.1))) hs₀).trans
        (mul_le_of_le_one_left hM (by linarith))) (hβ₀ _ hx.1)
  obtain ⟨_, _, _, hsum, _⟩ := (hs t ((add_nonneg hT ha).trans ht)).2.2.2.2 a ha
  rw [show u + a = t from sub_add_cancel t a] at hbound
  linarith

-- At ages above the cutoff only i ≤ 1 is known: those cohorts may predate time zero.
private lemma force_step (hs : m.sol s i r) (hp : IntegrableOn m.density (Ici 0))
    (hp₀ : ∀ a ≥ 0, 0 ≤ m.density a)
    (hC : IntegrableOn (fun a => m.density a * m.cum a) (Ici 0))
    (hC₀ : ∀ a ≥ 0, 0 ≤ m.density a * m.cum a) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ᶠ t in atTop, m.force i t ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, m.force i t ≤ M * m.RC + ε := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_ge_atTop 0).and hB)
  have htail : Tendsto (fun A => ∫ a in Ici A, m.density a) atTop (𝓝 0) :=
    tendsto_integral_Ici_zero tendsto_id
  obtain ⟨A, hA, hsmall⟩ := ((eventually_ge_atTop 0).and (htail.eventually (gt_mem_nhds hε))).exists
  filter_upwards [eventually_ge_atTop (T + A)] with t ht
  have hT₀ := (hT T le_rfl).1
  obtain ⟨_, _, _, hint, hsol⟩ := hs t ((add_nonneg hT₀ hA).trans ht)
  have hd := hp.indicator (measurableSet_Ici (a := A))
  calc
    m.force i t ≤ ∫ a in Ici (0 : ℝ), M * (m.density a * m.cum a) +
        (Ici A).indicator m.density a := by
      refine setIntegral_mono_on hint ((hC.integrable.const_mul M).add hd) measurableSet_Ici ?_
      intro a ha
      obtain ⟨hs₀, _, hr, he, _⟩ := hsol a ha
      by_cases haA : a ∈ Ici A
      · rw [indicator_of_mem haA]
        exact (mul_le_of_le_one_left (hp₀ a ha) (by linarith)).trans
          (le_add_of_nonneg_left (mul_nonneg hM (hC₀ a ha)))
      · rw [indicator_of_notMem haA, add_zero, mul_left_comm, mul_comm (m.density a)]
        have h := birth_bound hs hT₀ hM (fun u hu => (hT u hu).2) ha
          ((add_le_add_right (le_of_not_ge haA) T).trans ht)
        exact mul_le_mul_of_nonneg_right (by linarith) (hp₀ a ha)
    _ ≤ M * m.RC + ε := by
      rw [integral_add (hC.integrable.const_mul M) hd, integral_const_mul,
        integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        inter_eq_self_of_subset_left (Ici_subset_Ici.mpr hA)]
      exact add_le_add le_rfl hsmall.le

/-- If the survival-weighted activity has finite positive integral, the density times the
cumulative transmission rate is integrable and the critical reproduction number is below
one, every solution tends at each fixed nonnegative age to zero infectious and temporarily
recovered proportions and a susceptible proportion of one. No initial smallness is needed.

Source: The ATLAS page *Global stability of the infection-free state* credits Fabio Sanchez,
Juan G. Calvo, Esteban Segura, Zhilan Feng, *A Partial Differential Equation Model with
Age-Structure and Nonlinear Recidivism: Conditions for a Backward Bifurcation and a General
Numerical Implementation*, arXiv:1712.09105, Section 3, Theorem 3.2 (not read; unverified). -/
theorem converges (m : Model) (hraw : IntegrableOn m.raw (Ici 0))
    (hmass : 0 < ∫ z in Ici (0 : ℝ), m.raw z)
    (hC : IntegrableOn (fun a => m.density a * m.cum a) (Ici 0)) (hlt : m.RC < 1)
    (s i r : Profile) (hs : m.sol s i r) (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun t => i t a) atTop (𝓝 0) ∧ Tendsto (fun t => r t a) atTop (𝓝 0) ∧
      Tendsto (fun t => s t a) atTop (𝓝 1) := by
  have hp : IntegrableOn m.density (Ici 0) := hraw.integrable.div_const _
  have hp₀ (x : ℝ) (hx : 0 ≤ x) : 0 ≤ m.density x :=
    div_nonneg (mul_nonneg (m.activity x hx) (Real.exp_pos _).le) hmass.le
  have hC₀ (x : ℝ) (hx : 0 ≤ x) : 0 ≤ m.density x * m.cum x :=
    mul_nonneg (hp₀ x hx) (intervalIntegral.integral_nonneg hx fun y hy =>
      (m.coeff m.β (by simp)).2 y hy.1)
  have hRC : 0 ≤ m.RC := setIntegral_nonneg measurableSet_Ici hC₀
  -- Reserve the gap between RC and q for the initial tail at each iteration.
  let q := (1 + m.RC) / 2
  have hq : 0 < q := by unfold q; linarith
  have hq₁ : q < 1 := by unfold q; linarith
  have bound (n : ℕ) : ∀ᶠ t in atTop, m.force i t ≤ q ^ n := by
    induction n with
    | zero =>
      filter_upwards [eventually_ge_atTop 0] with t ht
      obtain ⟨_, _, _, hint, hsol⟩ := hs t ht
      calc
        m.force i t ≤ ∫ x in Ici (0 : ℝ), m.density x := by
          refine setIntegral_mono_on hint hp measurableSet_Ici fun x hx => ?_
          obtain ⟨hs₀, _, hr, he, _⟩ := hsol x hx
          exact mul_le_of_le_one_left (hp₀ x hx) (by linarith)
        _ = q ^ 0 := by
          unfold density
          rw [integral_div, div_self hmass.ne', pow_zero]
    | succ n ih =>
      have hn := pow_pos hq n
      have h := force_step hs hp hp₀ hC hC₀ hn.le ih (mul_pos hn (show 0 < q - m.RC by
        unfold q; linarith))
      rw [mul_sub, add_comm (_ * m.RC), sub_add_cancel, ← pow_succ] at h
      exact h
  have facts := (eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hs t ht).2.2.2.2 a ha
  have hsum : Tendsto (fun t => i t a + r t a) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun _ hu => facts.mono fun t h =>
      hu.trans_le (add_nonneg h.2.1 h.2.2.1), fun ε hε => ?_⟩
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq₁).mul_const (m.cum a)
    rw [zero_mul] at hpow
    obtain ⟨n, hn⟩ := (hpow.eventually (gt_mem_nhds hε)).exists
    obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_ge_atTop 0).and (bound n))
    filter_upwards [eventually_ge_atTop (T + a)] with t ht
    exact (birth_bound hs (hT T le_rfl).1 (pow_pos hq n).le (fun u hu => (hT u hu).2)
      ha ht).trans_lt hn
  refine ⟨tendsto_const_nhds.squeeze' hsum (facts.mono fun _ h => h.2.1)
      (facts.mono fun _ h => le_add_of_nonneg_right h.2.2.1),
    tendsto_const_nhds.squeeze' hsum (facts.mono fun _ h => h.2.2.1)
      (facts.mono fun _ h => le_add_of_nonneg_left h.2.1), ?_⟩
  have h := hsum.const_sub 1
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [facts] with t ht
  linarith [ht.2.2.2.1]

end Model

end Domains.Biology.Epidemiology.AgeProfile
