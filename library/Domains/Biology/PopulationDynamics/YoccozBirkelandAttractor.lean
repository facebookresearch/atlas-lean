/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.WeightedMovingIntegral
public import MathlibExt.Dynamics.CompactTrappingCore
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.ContinuousMap.Compact
import MathlibExt.Topology.ContinuousMap.ArzelaAscoliSequences
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The uncoupled Yoccoz–Birkeland renewal equation

A state records the time of year and the mature female population over the last maximal
lifespan. The renewal integral determines the population at the endpoint. When `c₀ m₀ > 2`,
the trapping region has a strictly positive floor and cannot absorb the zero solution.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped NNReal

namespace YoccozBirkeland

/-- Coefficients of the uncoupled renewal model: positive ages `A₀ < A₁`, fertility scale
`m₀ > 0`, exponent `γ ≥ 1`, winter length `0 < winter < 1`, fertility `m`, and seasonal
fraction `season` on the year circle with values in `[0,1]`. For `0 ≤ x ≤ 1`, fertility
lies in `[m₀/2,m₀]`; for `x ≥ 1`, it lies in `[min(1/2,x^(-γ))m₀,m₀ x^(-γ)]`.
The product `x m(x)` is uniformly continuous on the nonnegative half-line. The seasonal
coefficient is locally integrable; in each phase, looking backwards in age, there is an
interval of length `1 - winter` on which it equals one (endpoints do not affect integrals).
The circle encodes the one-year periodicity.

Sources: Arlot, Marmi and Papini, *Coupling the Yoccoz–Birkeland population model with price
dynamics*, §2, equation (2.1) and Theorem 2.1(assumptions 1–2), arXiv:1803.05404. -/
structure Model where
  A₀ : ℝ
  A₁ : ℝ
  m₀ : ℝ
  γ : ℝ
  winter : ℝ
  fertility : ℝ → ℝ
  season : UnitAddCircle → ℝ
  age_pos : 0 < A₀
  ages : A₀ < A₁
  fertility_pos : 0 < m₀
  exponent : 1 ≤ γ
  winter_mem : winter ∈ Ioo 0 1
  small : ∀ x ∈ Icc 0 1, fertility x ∈ Icc (m₀ / 2) m₀
  large : ∀ x ≥ 1, fertility x ∈ Icc (min (1 / 2) (x ^ (-γ)) * m₀) (m₀ * x ^ (-γ))
  regular : UniformContinuousOn (fun x => x * fertility x) (Ici 0)
  season_mem : ∀ θ, season θ ∈ Icc 0 1
  season_integrable : ∀ (θ : UnitAddCircle) (a b : ℝ),
    IntervalIntegrable (fun u : ℝ => season (θ + (u : UnitAddCircle))) volume a b
  summer : ∀ θ : UnitAddCircle, ∃ v : ℝ, ∀ a ∈ Ioo v (v + (1 - winter)),
    season (θ - (a : UnitAddCircle)) = 1

namespace Model

/-- For a renewal model the seasonal mass constant is the integral of `1 - a/A₁` from
`A₀ + winter` to `A₀ + 1`.

Sources: Arlot, Marmi and Papini, §2, Theorem 2.1 (assumption 3). -/
noncomputable def c₀ (p : Model) : ℝ :=
  ∫ a in p.A₀ + p.winter..p.A₀ + 1, 1 - a / p.A₁

/-- For a renewal model the uniform ceiling is `m₀ (A₁/2) (1 - A₀/A₁)`.

Sources: Arlot, Marmi and Papini, §2, Theorem 2.1. -/
noncomputable def ceiling (p : Model) : ℝ := p.m₀ * (p.A₁ / 2) * (1 - p.A₀ / p.A₁)

/-- For a renewal model the floor in the trapping region is `(c₀ m₀/2) ceiling^(1-γ)`.

Sources: Arlot, Marmi and Papini, §2, Theorem 2.1. -/
noncomputable def floor (p : Model) : ℝ := p.c₀ * p.m₀ / 2 * p.ceiling ^ (1 - p.γ)

/-- For a renewal model the Lipschitz bound is `m₀ (3 - A₀/A₁)`.

Sources: Arlot, Marmi and Papini, §2, Theorem 2.1. -/
noncomputable def slope (p : Model) : ℝ := p.m₀ * (3 - p.A₀ / p.A₁)

private theorem maxAge_pos (p : Model) : 0 < p.A₁ := p.age_pos.trans p.ages

/-- For a renewal model, phase `θ`, population trajectory `N` and real time `t` relative to
that phase, integrate the birth density `N(t-a) m(N(t-a)) season(θ+t-a)` against linear
survival `1-a/A₁` over the maturation-to-death interval `[A₀,A₁]`.

Sources: Arlot, Marmi and Papini, §2, equations (2.1)–(2.2). -/
noncomputable def renewal (p : Model) (θ : UnitAddCircle) (N : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ a in p.A₀..p.A₁, N (t - a) * p.fertility (N (t - a)) * p.season (θ + ↑(t - a)) * (1 - a / p.A₁)

/-- The phase space of a renewal model consists of pairs of a season phase and a continuous
nonnegative real history on `[-A₁,0]` whose endpoint equals the renewal integral at time
zero. Projection to `[-A₁,0]` extends the history constantly outside its domain and changes
no value sampled by the integral. The subtype carries the phase and uniform-history topology.

Sources: Arlot, Marmi and Papini, §2, definition of `Y♯` following (2.3). -/
abbrev State (p : Model) := {z : UnitAddCircle × C(Icc (-p.A₁) (0 : ℝ), ℝ) //
  (∀ u, 0 ≤ z.2 u) ∧ z.2 ⟨0, by constructor <;> linarith [p.maxAge_pos]⟩ =
    p.renewal z.1 (fun x => z.2 (projIcc _ _ (by linarith [p.maxAge_pos]) x)) 0}

/-- The trapping region consists of compatible phase-labelled histories whose values are
between `floor` and `ceiling` inclusive and whose differences satisfy the absolute-value
Lipschitz bound with constant `slope` on the entire closed history interval.

Sources: Arlot, Marmi and Papini, §2, Theorem 2.1 (definition of `K`). -/
def trappingSet (p : Model) : Set p.State := {z |
  (∀ u, z.1.2 u ∈ Icc p.floor p.ceiling) ∧
    ∀ u v, |z.1.2 u - z.1.2 v| ≤ p.slope * |(u : ℝ) - v|}

/-- A continuous semiflow generates the renewal dynamics if every initial state has a
continuous nonnegative trajectory `N` satisfying the renewal equation at every `t ≥ 0`, and
at time `s ≥ 0` its phase is the initial phase plus `s` modulo one and its entire history is
`u ↦ N(s+u)` on `[-A₁,0]`. Values before `-A₁` may be extended constantly and are not used.

Sources: Arlot, Marmi and Papini, §2, definition of the semiflow following (2.3). -/
def Generates (p : Model) (φ : Flow ℝ≥0 p.State) : Prop := ∀ z : p.State,
  ∃ N : C(ℝ, ℝ), (∀ u, 0 ≤ N u) ∧ (∀ t ≥ 0, N t = p.renewal z.1.1 N t) ∧
    ∀ s : ℝ≥0, (φ s z).1.1 = z.1.1 + ↑(s : ℝ) ∧
      ∀ u : Icc (-p.A₁) (0 : ℝ), (φ s z).1.2 u = N ((s : ℝ) + u)

private theorem production_mem (p : Model) {x : ℝ} (hx : 0 ≤ x) :
    x * p.fertility x ∈ Icc 0 p.m₀ := by
  by_cases h : x ≤ 1
  · have hm := p.small x ⟨hx, h⟩
    exact ⟨mul_nonneg hx (le_trans (by linarith [p.fertility_pos]) hm.1),
      (mul_le_mul_of_nonneg_left hm.2 hx).trans (by nlinarith [p.fertility_pos])⟩
  · have h1 := le_of_lt (lt_of_not_ge h)
    have hm := p.large x h1
    have hx' : 0 < x := lt_of_lt_of_le zero_lt_one h1
    have hl : 0 ≤ min (1 / 2 : ℝ) (x ^ (-p.γ)) * p.m₀ :=
      mul_nonneg (le_min (by norm_num) (Real.rpow_nonneg hx _)) p.fertility_pos.le
    refine ⟨mul_nonneg hx (hl.trans hm.1), (mul_le_mul_of_nonneg_left hm.2 hx).trans ?_⟩
    calc x * (p.m₀ * x ^ (-p.γ)) = p.m₀ * (x ^ (-p.γ) * x) := by ring
         _ = p.m₀ * x ^ (-p.γ + 1) := by rw [Real.rpow_add_one hx'.ne']
         _ ≤ p.m₀ * 1 := mul_le_mul_of_nonneg_left
           (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith [p.exponent])) p.fertility_pos.le
         _ = p.m₀ := mul_one _

private theorem survival_mem (p : Model) {a : ℝ} (ha : a ∈ Icc p.A₀ p.A₁) :
    1 - a / p.A₁ ∈ Icc 0 1 := by
  exact ⟨sub_nonneg.mpr ((div_le_one p.maxAge_pos).mpr ha.2),
    sub_le_self _ (div_nonneg (p.age_pos.le.trans ha.1) p.maxAge_pos.le)⟩

private theorem ceiling_pos (p : Model) : 0 < p.ceiling := by
  exact mul_pos (mul_pos p.fertility_pos (half_pos p.maxAge_pos))
    (sub_pos.mpr ((div_lt_one p.maxAge_pos).mpr p.ages))

private theorem survival_budget (p : Model) :
    p.m₀ * (∫ x in p.A₀..p.A₁, 1 - x / p.A₁) ≤ p.ceiling := by
  have hi' : IntervalIntegrable (fun x : ℝ => x / p.A₁) volume p.A₀ p.A₁ :=
    (continuous_id.div_const _).intervalIntegrable ..
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) intervalIntegrable_const hi',
    intervalIntegral.integral_div, intervalIntegral.integral_const, integral_id,
    smul_eq_mul]
  dsimp [ceiling]
  have h := p.maxAge_pos
  field_simp
  nlinarith [mul_nonneg (mul_nonneg p.fertility_pos.le p.age_pos.le) (sub_nonneg.mpr p.ages.le)]

/-- For every renewal model, phase and time, if the sampled population is nonnegative on
the age window `[A₀,A₁]`, the renewed population lies between zero and `Nmax`, inclusive.
No time regularity is required for this estimate on the (totalized) interval integral.

Sources: Arlot, Marmi and Papini, §2, (2.1)–(2.2) and the ceiling in Theorem 2.1;
the estimate for arbitrary nonnegative sampled data is derived here. -/
theorem renewal_mem_bounds (p : Model) (θ : UnitAddCircle) (N : ℝ → ℝ) (t : ℝ)
    (hN : ∀ a ∈ Icc p.A₀ p.A₁, 0 ≤ N (t - a)) : p.renewal θ N t ∈ Icc 0 p.ceiling := by
  let f (a : ℝ) := N (t - a) * p.fertility (N (t - a)) * p.season (θ + ↑(t - a)) * (1 - a / p.A₁)
  have hb (a : ℝ) (ha : a ∈ Icc p.A₀ p.A₁) : f a ∈ Icc 0 (p.m₀ * (1 - a / p.A₁)) := by
    have h := p.production_mem (hN a ha)
    have hs := p.season_mem (θ + ↑(t - a))
    have hw := (p.survival_mem ha).1
    exact ⟨mul_nonneg (mul_nonneg h.1 hs.1) hw, mul_le_mul_of_nonneg_right
      ((mul_le_mul h.2 hs.2 hs.1 p.fertility_pos.le).trans_eq (mul_one _)) hw⟩
  refine ⟨intervalIntegral.integral_nonneg p.ages.le (fun a ha => (hb a ha).1), ?_⟩
  have hi : ‖∫ a in p.A₀..p.A₁, f a‖ ≤ ∫ a in p.A₀..p.A₁, p.m₀ * (1 - a / p.A₁) :=
    intervalIntegral.norm_integral_le_of_norm_le p.ages.le (ae_of_all _ fun a ha => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hb a ⟨ha.1.le, ha.2⟩).1] using
        (hb a ⟨ha.1.le, ha.2⟩).2) ((by fun_prop : Continuous _).intervalIntegrable ..)
  refine (le_abs_self _).trans (hi.trans ?_)
  rw [intervalIntegral.integral_const_mul]
  exact p.survival_budget

/-- The identically zero trajectory satisfies the renewal equation for every model, phase and
real time, including the endpoint compatibility equation at time zero.

Sources: Derived here from Arlot, Marmi and Papini, §2, equation (2.1). -/
@[simp] theorem renewal_zero (p : Model) (θ : UnitAddCircle) (t : ℝ) :
    p.renewal θ (fun _ => 0) t = 0 := by simp [renewal]

/-- For any phase and any model the identically zero history is an endpoint-compatible state.

Sources: Derived here from Arlot, Marmi and Papini, §2, (2.1) and the definition of `Y♯`. -/
def zeroState (p : Model) (θ : UnitAddCircle) : p.State :=
  ⟨(θ, 0), fun _ => le_rfl, (p.renewal_zero θ 0).symm⟩

/-- If `c₀ m₀ > 2`, no zero history, at any phase, belongs to the trapping set: its floor
is strictly positive because the ceiling is positive, including when `γ = 1`.

Sources: Derived here from Arlot, Marmi and Papini, §2, (2.1) and Theorem 2.1's formula for `K`. -/
theorem zeroState_not_mem (p : Model) (hg : 2 < p.c₀ * p.m₀) (θ : UnitAddCircle) :
    p.zeroState θ ∉ p.trappingSet := by
  have hpos : 0 < p.floor := mul_pos (by linarith) (Real.rpow_pos_of_pos p.ceiling_pos _)
  intro h
  have hzero := (h.1 ⟨0, by constructor <;> linarith [p.maxAge_pos]⟩).1
  exact (not_le_of_gt hpos) hzero

private def density (p : Model) (θ : UnitAddCircle) (N : ℝ → ℝ) (u : ℝ) : ℝ :=
  N u * p.fertility (N u) * p.season (θ + ↑u)

private theorem density_int (p : Model) (θ : UnitAddCircle) (N : C(ℝ, ℝ)) (hN : ∀ u, 0 ≤ N u)
    (a b : ℝ) : IntervalIntegrable (p.density θ N) volume a b :=
  (p.season_integrable θ a b).continuousOn_mul
    ((p.regular.continuousOn.comp_continuous N.continuous hN).continuousOn)

private theorem flip_int {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b)
    (s a b : ℝ) : IntervalIntegrable (fun x => f (s - x)) volume a b := by
  simpa only [sub_sub_cancel] using (hf (s - a) (s - b)).comp_sub_left s

private theorem seasonal_mass (p : Model) (θ : UnitAddCircle) (hy : p.A₀ + 1 ≤ p.A₁) :
    p.c₀ ≤ ∫ a in p.A₀..p.A₁, p.season (θ - ↑a) * (1 - a / p.A₁) := by
  let r (a : ℝ) := p.season (θ - ↑a)
  let w (a : ℝ) := 1 - a / p.A₁
  have hr (a b : ℝ) : IntervalIntegrable r volume a b := by
    simpa [r, sub_eq_add_neg, AddCircle.coe_neg] using
      flip_int (p.season_integrable θ) 0 a b
  have hw : Continuous w := by dsimp [w]; fun_prop
  have per : Function.Periodic r 1 := by intro x; simp [r]
  obtain ⟨v, hv⟩ := p.summer θ
  have pos := p.winter_mem
  have mass : 1 - p.winter ≤ ∫ a in p.A₀..p.A₀ + 1, r a := by
    rw [per.intervalIntegral_add_eq p.A₀ v]
    have he := intervalIntegral.integral_congr_Ioo_of_le (μ := volume)
      (f := r) (g := fun _ => (1 : ℝ))
      (show v ≤ v + (1 - p.winter) by linarith [pos.2]) hv
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at he
    have hle := intervalIntegral.integral_mono_interval (le_refl v)
      (show v ≤ v + (1 - p.winter) by linarith [pos.2])
      (show v + (1 - p.winter) ≤ v + 1 by linarith [pos.1])
      (ae_of_all _ fun x => (p.season_mem (θ - ↑x)).1) (hr v (v + 1))
    linarith
  have hac : p.A₀ ≤ p.A₀ + p.winter := by linarith [pos.1]
  have hcb : p.A₀ + p.winter ≤ p.A₀ + 1 := by linarith [pos.2]
  have ha := intervalIntegral.integral_tail_le_integral_mul_of_antitone hac hcb hw
    (fun x _ y _ h => sub_le_sub_left (div_le_div_of_nonneg_right h p.maxAge_pos.le) _)
    (p.survival_mem ⟨hac, hcb.trans hy⟩).1 (hr ..) (fun x _ => p.season_mem _)
    (by linarith : p.A₀ + 1 - (p.A₀ + p.winter) ≤ ∫ a in p.A₀..p.A₀ + 1, r a)
  exact ha.trans (intervalIntegral.integral_mono_interval le_rfl (by linarith) hy
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx =>
      mul_nonneg (p.season_mem _).1 (p.survival_mem ⟨hx.1.le, hx.2⟩).1))
    ((hr ..).mul_continuousOn hw.continuousOn))

private theorem floor_pos (p : Model) (hg : 2 < p.c₀ * p.m₀) : 0 < p.floor :=
  mul_pos (by linarith) (Real.rpow_pos_of_pos p.ceiling_pos _)

private theorem seasonal_budget (p : Model) (hy : p.A₀ + 1 ≤ p.A₁) : p.c₀ * p.m₀ ≤ p.ceiling := by
  have pos := p.winter_mem
  have h := intervalIntegral.integral_mono_interval
    (show p.A₀ ≤ p.A₀ + p.winter by linarith [pos.1])
    (show p.A₀ + p.winter ≤ p.A₀ + 1 by linarith [pos.2]) hy
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx =>
      (p.survival_mem ⟨hx.1.le, hx.2⟩).1))
    (show IntervalIntegrable (fun a : ℝ => 1 - a / p.A₁) volume p.A₀ p.A₁ from
      (by fun_prop : Continuous _).intervalIntegrable ..)
  change p.c₀ ≤ _ at h
  nlinarith [mul_le_mul_of_nonneg_left h p.fertility_pos.le, p.survival_budget]

private theorem ceiling_ge_one (p : Model) (hy : p.A₀ + 1 ≤ p.A₁) (hg : 2 < p.c₀ * p.m₀) :
    1 ≤ p.ceiling := by linarith [p.seasonal_budget hy]

private theorem production_lower (p : Model) (hg : 2 < p.c₀ * p.m₀) (hmax : 1 ≤ p.ceiling)
    {x : ℝ} (hx : x ∈ Icc p.floor p.ceiling) :
    p.m₀ / 2 * p.ceiling ^ (1 - p.γ) ≤ x * p.fertility x := by
  let k := p.ceiling ^ (1 - p.γ)
  have hk : 0 ≤ k := (Real.rpow_pos_of_pos p.ceiling_pos _).le
  have hk1 : k ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hmax (by linarith [p.exponent])
  have hxp := (p.floor_pos hg).le.trans hx.1
  by_cases h : x ≤ 1
  · have hsmall := (p.small x ⟨hxp, h⟩).1
    have hxk : k ≤ x := by
      refine le_trans (b := p.floor) ?_ hx.1
      change k ≤ p.c₀ * p.m₀ / 2 * k
      nlinarith [mul_nonneg (show 0 ≤ p.c₀ * p.m₀ / 2 - 1 by linarith) hk]
    change p.m₀ / 2 * k ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hsmall hxp,
      mul_le_mul_of_nonneg_left hxk p.fertility_pos.le]
  · have h1 := le_of_lt (lt_of_not_ge h)
    have hx' := zero_lt_one.trans_le h1
    have hpow := Real.rpow_le_rpow_of_nonpos hx' hx.2 (show 1 - p.γ ≤ 0 by linarith [p.exponent])
    have hxpow : k ≤ x ^ (-p.γ) * x := by
      rw [← Real.rpow_add_one hx'.ne']; convert hpow using 2; ring
    have hmin : k / 2 ≤ x * min (1 / 2 : ℝ) (x ^ (-p.γ)) := by
      rcases le_total (1 / 2 : ℝ) (x ^ (-p.γ)) with hl | hl
      · rw [min_eq_left hl]; linarith
      · rw [min_eq_right hl]; nlinarith
    have hlarge := mul_le_mul_of_nonneg_left (p.large x h1).1 hxp
    change p.m₀ / 2 * k ≤ _
    nlinarith [mul_le_mul_of_nonneg_right hmin p.fertility_pos.le]

private theorem renewal_floor (p : Model) (θ : UnitAddCircle) (N : C(ℝ, ℝ)) (hn : ∀ u, 0 ≤ N u)
    (hy : p.A₀ + 1 ≤ p.A₁) (hg : 2 < p.c₀ * p.m₀) (t : ℝ)
    (H : ∀ a ∈ Icc p.A₀ p.A₁, N (t - a) ∈ Icc p.floor p.ceiling) : p.floor ≤ p.renewal θ N t := by
  let k := p.m₀ / 2 * p.ceiling ^ (1 - p.γ)
  have hk : 0 ≤ k := mul_nonneg (by linarith [p.fertility_pos])
    (Real.rpow_nonneg p.ceiling_pos.le _)
  let r (a : ℝ) := p.season (θ + ↑(t - a))
  let w (a : ℝ) := 1 - a / p.A₁
  have ri := flip_int (p.season_integrable θ) t p.A₀ p.A₁
  have hw : Continuous w := by dsimp [w]; fun_prop
  have mass : p.c₀ ≤ ∫ a in p.A₀..p.A₁, r a * w a := by
    simpa only [r, w, AddCircle.coe_sub, add_sub_assoc] using p.seasonal_mass (θ + ↑t) hy
  have bound := intervalIntegral.integral_mono_on p.ages.le
    ((ri.mul_continuousOn hw.continuousOn).const_mul k)
    ((flip_int (p.density_int θ N hn) t p.A₀ p.A₁).mul_continuousOn hw.continuousOn) (by
      intro a ha
      change k * (r a * w a) ≤ N (t - a) * p.fertility (N (t - a)) * r a * w a
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (p.production_lower hg (p.ceiling_ge_one hy hg) (H _ ha)) (p.season_mem _).1)
        (p.survival_mem ha).1)
  rw [intervalIntegral.integral_const_mul] at bound
  exact (show p.floor = k * p.c₀ by dsimp [floor, k]; ring).le.trans
    ((mul_le_mul_of_nonneg_left mass hk).trans bound)

private def clip (x : ℝ) : ℝ := max 0 (min 1 x)

private theorem clip_mem (x : ℝ) : clip x ∈ Icc 0 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

private theorem renewal_diff (p : Model) (θ : UnitAddCircle) (N : C(ℝ, ℝ)) (hn : ∀ u, 0 ≤ N u)
    (t s : ℝ) : |p.renewal θ N t - p.renewal θ N s| ≤ p.slope * |t - s| := by
  let w (a : ℝ) := clip (1 - a / p.A₁)
  have Hclip : LipschitzWith 1 clip := (LipschitzWith.id.const_min 1).const_max 0
  have he (q : ℝ) : p.renewal θ N q = ∫ u in q - p.A₁..q - p.A₀, p.density θ N u * w (q - u) := by
    rw [← intervalIntegral.integral_comp_sub_left
      (f := fun u => p.density θ N u * w (q - u)) (a := p.A₀) (b := p.A₁) q]
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le p.ages.le] at ha
    obtain ⟨h0, h1⟩ := p.survival_mem ha
    simp [density, w, clip, h0, h1]
  have hf (u : ℝ) : |p.density θ N u| ≤ p.m₀ := by
    have H := p.production_mem (hn u)
    have S := p.season_mem (θ + ↑u)
    rw [abs_of_nonneg (show 0 ≤ p.density θ N u from mul_nonneg H.1 S.1)]
    exact (mul_le_mul H.2 S.2 S.1 p.fertility_pos.le).trans_eq (mul_one _)
  have hw : Continuous w := Hclip.continuous.comp (continuous_const.sub (continuous_id.div_const _))
  have hD (x y : ℝ) : |w x - w y| ≤ (1 / p.A₁) * |x - y| := by
    have h := Hclip.dist_le_mul (1 - x / p.A₁) (1 - y / p.A₁)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
    refine h.trans_eq ?_
    rw [show 1 - x / p.A₁ - (1 - y / p.A₁) = -(x - y) / p.A₁ by ring, abs_div, abs_neg,
      abs_of_pos p.maxAge_pos]; ring
  rw [he t, he s]
  have H := intervalIntegral.abs_sub_weighted_movingIntegral_le p.ages.le (p.density_int θ N hn)
    hf hw (fun u => by rw [abs_of_nonneg (clip_mem _).1]; exact (clip_mem _).2) hD t s
  convert H using 2
  dsimp [slope]; field_simp [p.maxAge_pos.ne']; ring

private theorem methodSteps (p : Model) {P : ℝ → Prop} (initial : ∀ t ∈ Icc (-p.A₁) 0, P t)
    (step : ∀ t ≥ 0, (∀ a ∈ Icc p.A₀ p.A₁, P (t - a)) → P t) : ∀ t ≥ -p.A₁, P t := by
  have slabs (n : ℕ) : ∀ t ∈ Icc (-p.A₁) (n * p.A₀), P t := by
    induction n with
    | zero => simpa using initial
    | succ n ih =>
      intro t ht
      by_cases h : t ≤ n * p.A₀
      · exact ih t ⟨ht.1, h⟩
      · have h0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg _) p.age_pos.le).trans (le_of_not_ge h)
        apply step t h0
        intro a ha
        apply ih
        rw [Nat.cast_succ, add_mul, one_mul] at ht
        exact ⟨by linarith [ha.2], by linarith [ht.2, ha.1]⟩
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_ge (t / p.A₀)
  exact slabs n t ⟨ht, (div_le_iff₀ p.age_pos).mp hn⟩

private theorem stitched {F : ℝ → ℝ} {a L : ℝ} (ha : a ≤ 0)
    (past : ∀ x ∈ Icc a 0, ∀ y ∈ Icc a 0, |F x - F y| ≤ L * |x - y|)
    (future : ∀ x ≥ 0, ∀ y ≥ 0, |F x - F y| ≤ L * |x - y|)
    {x y : ℝ} (hx : a ≤ x) (hy : a ≤ y) : |F x - F y| ≤ L * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · simpa only [abs_sub_comm (F y) (F x), abs_sub_comm y x] using this hy hx (le_of_not_ge hxy)
  by_cases h0 : 0 ≤ x
  · exact future x h0 y (h0.trans hxy)
  by_cases h1 : y ≤ 0
  · exact past x ⟨hx, hxy.trans h1⟩ y ⟨hy, h1⟩
  refine (abs_sub_le (F x) (F 0) (F y)).trans ?_
  have H := add_le_add (past x ⟨hx, le_of_not_ge h0⟩ 0 ⟨ha, le_rfl⟩)
    (future 0 le_rfl y (le_of_not_ge h1))
  refine H.trans_eq ?_
  rw [← mul_add, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h0)),
    abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h1)), abs_of_nonpos (sub_nonpos.mpr hxy)]; ring

/-- For the continuous semiflow generated by an uncoupled renewal model, suppose
`A₁ ≥ max(2A₀,A₀+1)` and `c₀ m₀ > 2`. Every compatible history between the stated floor and
ceiling with Lipschitz constant `m₀(3-A₀/A₁)` retains all three bounds at every nonnegative
time. Only `A₁ ≥ A₀+1` of the two age inequalities is needed for this argument.

Sources: Arlot, Marmi and Papini, *Coupling the Yoccoz–Birkeland population model with price
dynamics*, §2, Theorem 2.1(1), forward invariance. -/
theorem trappingSet_forward (p : Model) {φ : Flow ℝ≥0 p.State} (hφ : p.Generates φ)
    (hage : max (2 * p.A₀) (p.A₀ + 1) ≤ p.A₁) (hg : 2 < p.c₀ * p.m₀) :
    IsInvariant φ p.trappingSet := by
  intro s z hz
  obtain ⟨N, hn, eqN, tr⟩ := hφ z
  have old (u : Icc (-p.A₁) (0 : ℝ)) : z.1.2 u = N u := by simpa using (tr 0).2 u
  have hi (x : ℝ) (hx : x ∈ Icc (-p.A₁) 0) : N x ∈ Icc p.floor p.ceiling := by
    rw [← old ⟨x, hx⟩]; exact hz.1 _
  have bounds := p.methodSteps hi (fun t ht H => by
    rw [eqN t ht]
    exact ⟨p.renewal_floor _ N hn ((le_max_right ..).trans hage) hg t H,
      (p.renewal_mem_bounds _ N t (fun _ _ => hn _)).2⟩)
  have shift (u : Icc (-p.A₁) (0 : ℝ)) : -p.A₁ ≤ (s : ℝ) + u :=
    u.2.1.trans (le_add_of_nonneg_left s.2)
  refine ⟨fun u => ?_, fun u v => ?_⟩
  · rw [(tr s).2]; exact bounds _ (shift u)
  · rw [(tr s).2, (tr s).2]
    have H := stitched (F := N) (L := p.slope) (neg_nonpos.mpr p.maxAge_pos.le)
      (fun x hx y hy => by rw [← old ⟨x, hx⟩, ← old ⟨y, hy⟩]; exact hz.2 ..)
      (fun x hx y hy => by rw [eqN x hx, eqN y hy]; exact p.renewal_diff _ N hn _ _)
      (shift u) (shift v)
    simpa only [add_sub_add_left_eq_sub] using H

private abbrev Hist (p : Model) := C(Icc (-p.A₁) (0 : ℝ), ℝ)

private def envelope (p : Model) : Set p.Hist := {h |
  (∀ u, h u ∈ Icc p.floor p.ceiling) ∧ ∀ u v, |h u - h v| ≤ p.slope * |(u : ℝ) - v|}

private theorem envelope_compact (p : Model) (hg : 2 < p.c₀ * p.m₀) : IsCompact p.envelope := by
  apply MathlibExt.ArzelaAscoliSequences.isCompact_of_isClosed_of_isBounded_of_uniformEquicontinuous
  · simp only [envelope, ofPred_and, ofPred_forall]
    refine (isClosed_iInter fun u => isClosed_Icc.preimage (continuous_eval_const u)).inter ?_
    exact isClosed_iInter fun u => isClosed_iInter fun v =>
      isClosed_le ((continuous_eval_const u).sub (continuous_eval_const v)).abs continuous_const
  · refine isBounded_iff_forall_norm_le.mpr ⟨p.ceiling, fun h hh => ?_⟩
    refine (h.norm_le p.ceiling_pos.le).mpr fun u => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg ((p.floor_pos hg).le.trans (hh.1 u).1)]
    exact (hh.1 u).2
  · have hL : 0 < p.slope := mul_pos p.fertility_pos (by
      linarith [(div_lt_one p.maxAge_pos).mpr p.ages])
    refine Metric.uniformEquicontinuous_iff.mpr fun ε hε => ⟨ε / p.slope, div_pos hε hL, ?_⟩
    intro x y hxy h
    rw [Real.dist_eq]
    exact (h.2.2 x y).trans_lt (by
      rw [mul_comm]; exact (lt_div_iff₀ hL).mp hxy)

private noncomputable def extended (p : Model) (h : p.Hist) (u : ℝ) : ℝ :=
  max 0 (h (projIcc _ _ (neg_nonpos.mpr p.maxAge_pos.le) u))

private noncomputable def kernel (p : Model) (q : ℝ × p.Hist) (u : ℝ) : ℝ :=
  let n := p.extended q.2 (u - q.1)
  n * p.fertility n * clip (1 - (q.1 - u) / p.A₁)

private noncomputable def endpoint (p : Model) (q : ℝ × p.Hist) : ℝ :=
  ∫ u in q.1 - p.A₁..q.1 - p.A₀, p.season ↑u * p.kernel q u

private theorem endpoint_continuous (p : Model) : Continuous p.endpoint := by
  have hj : Continuous fun z : (ℝ × p.Hist) × ℝ => p.extended z.1.2 (z.2 - z.1.1) := by
    dsimp [extended]; fun_prop
  have hk : Continuous fun z : (ℝ × p.Hist) × ℝ => p.kernel z.1 z.2 := by
    have hn := p.regular.continuousOn.comp_continuous hj (fun z => le_max_left ..)
    exact hn.mul (by dsimp [clip]; fun_prop)
  apply intervalIntegral.continuous_integral_varying_endpoints_of_bound (M := p.m₀)
    (l := fun q : ℝ × p.Hist => q.1 - p.A₁) (r := fun q => q.1 - p.A₀)
  · intro q a b
    have hs : IntervalIntegrable (fun u : ℝ => p.season ↑u) volume a b := by
      simpa using p.season_integrable 0 a b
    exact hs.mul_continuousOn (hk.comp (continuous_const.prodMk continuous_id)).continuousOn
  · intro q u
    have hn := p.production_mem (show 0 ≤ p.extended q.2 (u - q.1) from le_max_left ..)
    have hs := p.season_mem (u : UnitAddCircle)
    have hw := clip_mem (1 - (q.1 - u) / p.A₁)
    dsimp [kernel]
    rw [abs_of_nonneg (mul_nonneg hs.1 (mul_nonneg hn.1 hw.1))]
    exact (mul_le_mul hs.2 ((mul_le_mul hn.2 hw.2 hw.1 p.fertility_pos.le).trans_eq (mul_one _))
      (mul_nonneg hn.1 hw.1) zero_le_one).trans_eq (one_mul _)
  · intro u
    exact continuous_const.mul (hk.comp (continuous_id.prodMk continuous_const))
  · fun_prop
  · fun_prop

private theorem endpoint_eq (p : Model) (q : ℝ × p.Hist) (hn : ∀ u, 0 ≤ q.2 u) :
    p.endpoint q = p.renewal ↑q.1
      (fun x => q.2 (projIcc _ _ (neg_nonpos.mpr p.maxAge_pos.le) x)) 0 := by
  unfold endpoint renewal
  rw [← intervalIntegral.integral_comp_sub_left (f := fun u => p.season ↑u * p.kernel q u)
    (a := p.A₀) (b := p.A₁) q.1]
  apply intervalIntegral.integral_congr
  intro a ha
  rw [uIcc_of_le p.ages.le] at ha
  obtain ⟨h0,h1⟩ := p.survival_mem ha
  change p.season ↑(q.1 - a) *
    (p.extended q.2 (q.1 - a - q.1) * p.fertility (p.extended q.2 (q.1 - a - q.1)) *
      clip (1 - (q.1 - (q.1 - a)) / p.A₁)) = _
  rw [sub_sub_cancel, show q.1 - a - q.1 = -a by ring]
  have hs : (↑(q.1 - a) : UnitAddCircle) = ↑q.1 + ↑(-a) := by
    rw [← AddCircle.coe_add]; congr 1
  simp only [zero_sub, hs, extended, max_eq_right (hn _), clip, min_eq_right h1, max_eq_right h0]
  ring

private abbrev HistPos (p : Model) := {h : p.Hist // ∀ u, 0 ≤ h u}

private noncomputable def boundary (p : Model) (q : UnitAddCircle × p.HistPos) : ℝ :=
  p.renewal q.1 (fun x => q.2.1 (projIcc _ _ (neg_nonpos.mpr p.maxAge_pos.le) x)) 0

private theorem boundary_continuous (p : Model) : Continuous p.boundary := by
  have hπ : IsOpenQuotientMap ((↑) : ℝ → UnitAddCircle) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  have h := hπ.prodMap (IsOpenQuotientMap.id (X := p.HistPos))
  apply h.isQuotientMap.continuous_iff.mpr
  have hc : Continuous fun q : ℝ × p.HistPos => p.endpoint (q.1, q.2.1) :=
    p.endpoint_continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  exact hc.congr (fun q => p.endpoint_eq (q.1, q.2.1) q.2.2)

private theorem renewal_congr (p : Model) {θ : UnitAddCircle} {F G : ℝ → ℝ} {t : ℝ}
    (H : ∀ a ∈ Icc p.A₀ p.A₁, F (t - a) = G (t - a)) : p.renewal θ F t = p.renewal θ G t := by
  apply intervalIntegral.integral_congr
  intro a ha
  rw [uIcc_of_le p.ages.le] at ha
  simp only [H a ha]

private theorem renewal_shift (p : Model) (θ : UnitAddCircle) (N : ℝ → ℝ) (s t : ℝ) :
    p.renewal (θ + ↑s) (fun x => N (s + x)) t = p.renewal θ N (s + t) := by
  apply intervalIntegral.integral_congr
  intro a _
  dsimp only
  have H : θ + ↑s + ↑(t - a) = θ + (↑(s + t - a) : UnitAddCircle) := by
    rw [add_assoc, ← AddCircle.coe_add, add_sub_assoc]
  rw [H, ← add_sub_assoc]

private theorem renewal_continuous {X : Type*} [TopologicalSpace X] (p : Model)
    {F : X × ℝ → ℝ} (hF : Continuous F) (hn : ∀ q, 0 ≤ F q) {phase : X → UnitAddCircle}
    (hphase : Continuous phase) : Continuous fun q : X × ℝ =>
      p.renewal (phase q.1) (fun u => F (q.1, u)) q.2 := by
  let H (q : X × ℝ) : p.HistPos := ⟨⟨fun u => F (q.1, q.2 + u),
    hF.comp (continuous_const.prodMk (continuous_const.add continuous_subtype_val))⟩,
    fun _ => hn _⟩
  have hH : Continuous H := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hF.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)))
  have hc := p.boundary_continuous.comp (((hphase.comp continuous_fst).add
    ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd)).prodMk hH)
  apply hc.congr
  intro q
  change p.renewal (phase q.1 + ↑q.2) (fun x => (H q).1 (projIcc _ _ _ x)) 0 = _
  refine Eq.trans (b := p.renewal (phase q.1 + ↑q.2) (fun u => F (q.1, q.2 + u)) 0) ?_
    (by simpa only [add_zero] using p.renewal_shift (phase q.1) (fun u => F (q.1, u)) q.2 0)
  apply p.renewal_congr
  intro a ha
  have h : 0 - a ∈ Icc (-p.A₁) 0 := ⟨by linarith [ha.2], by linarith [ha.1, p.age_pos]⟩
  change F (q.1, q.2 + (projIcc (-p.A₁) 0 _ (0 - a)).1) = _
  rw [projIcc_of_mem _ h]

private noncomputable def start (p : Model) (z : p.State) (t : ℝ) : ℝ :=
  z.1.2 (projIcc _ _ (neg_nonpos.mpr p.maxAge_pos.le) t)

private noncomputable def slab (p : Model) : ℕ → p.State → ℝ → ℝ
  | 0, z, t => p.start z t
  | n + 1, z, t => if t ≤ 0 then p.start z t else p.renewal z.1.1 (p.slab n z) t

private theorem slab_past (p : Model) (n : ℕ) (z : p.State) {t : ℝ} (ht : t ≤ 0) :
    p.slab n z t = p.start z t := by cases n <;> simp [slab, ht]

private theorem slab_nonneg (p : Model) (n : ℕ) (z : p.State) (t : ℝ) : 0 ≤ p.slab n z t := by
  induction n generalizing t with
  | zero => exact z.2.1 _
  | succ n ih =>
    simp only [slab]; split
    · exact z.2.1 _
    · exact (p.renewal_mem_bounds _ _ _ (fun a _ => ih _)).1

private theorem slab_continuous (p : Model) (n : ℕ) :
    Continuous fun q : p.State × ℝ => p.slab n q.1 q.2 := by
  have H : Continuous fun q : p.State × ℝ => p.start q.1 q.2 := by dsimp [start]; fun_prop
  induction n with
  | zero => exact H
  | succ n ih =>
    apply H.if_le (p.renewal_continuous ih (fun q => p.slab_nonneg n q.1 q.2)
      (continuous_fst.comp continuous_subtype_val)) continuous_snd continuous_const
    rintro ⟨z, t⟩ (rfl : t = 0)
    calc p.start z 0 = p.renewal z.1.1 (p.start z) 0 := by
          unfold start; rw [projIcc_right]; exact z.2.2
         _ = _ := p.renewal_congr fun a ha => (p.slab_past n z (by linarith [p.age_pos, ha.1])).symm

private theorem slab_stable (p : Model) (n : ℕ) (z : p.State) {t : ℝ} (ht : t ≤ n * p.A₀) :
    p.slab (n + 1) z t = p.slab n z t := by
  induction n generalizing t with
  | zero => rw [p.slab_past _ z (by simpa using ht)]; rfl
  | succ n ih =>
    by_cases h0 : t ≤ 0
    · rw [p.slab_past _ z h0, p.slab_past _ z h0]
    · simp only [slab, h0, ↓reduceIte]
      apply p.renewal_congr
      intro a ha
      apply ih
      rw [Nat.cast_succ, add_mul, one_mul] at ht
      linarith [ha.1]

private noncomputable def trajectory (p : Model) (z : p.State) (t : ℝ) : ℝ :=
  p.slab ⌈t / p.A₀⌉₊ z t

private theorem trajectory_eq_slab (p : Model) (z : p.State) {t : ℝ} (n : ℕ)
    (ht : t ≤ n * p.A₀) : p.trajectory z t = p.slab n z t := by
  let k := ⌈t / p.A₀⌉₊
  have hk : k ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ p.age_pos).mpr ht)
  have H : t ≤ k * p.A₀ := (div_le_iff₀ p.age_pos).mp (Nat.le_ceil _)
  change p.slab k z t = p.slab n z t
  induction n, hk using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have ht₁ := H.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) p.age_pos.le)
    exact (ih ht₁).trans (p.slab_stable n z ht₁).symm

private theorem trajectory_continuous (p : Model) :
    Continuous fun q : p.State × ℝ => p.trajectory q.1 q.2 := by
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨n, hn⟩ := exists_nat_gt (q.2 / p.A₀)
  have ht := (div_lt_iff₀ p.age_pos).mp hn
  apply (p.slab_continuous n).continuousAt.congr_of_eventuallyEq
  filter_upwards [((isOpen_lt continuous_snd continuous_const).mem_nhds ht)] with x hx
  exact p.trajectory_eq_slab x.1 n (le_of_lt hx)

private theorem trajectory_past (p : Model) (z : p.State) {t : ℝ} (ht : t ≤ 0) :
    p.trajectory z t = p.start z t := p.slab_past _ _ ht

private theorem trajectory_solves (p : Model) (z : p.State) {t : ℝ} (ht : 0 ≤ t) :
    p.trajectory z t = p.renewal z.1.1 (p.trajectory z) t := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [p.trajectory_past z le_rfl]
    calc p.start z 0 = p.renewal z.1.1 (p.start z) 0 := by
          unfold start; rw [projIcc_right]; exact z.2.2
         _ = _ := p.renewal_congr fun a ha =>
           (p.trajectory_past z (by linarith [p.age_pos, ha.1])).symm
  · obtain ⟨n, hn⟩ := exists_nat_ge (t / p.A₀)
    have htn := (div_le_iff₀ p.age_pos).mp hn
    rw [p.trajectory_eq_slab z (n + 1) (by push_cast; nlinarith [p.age_pos]), slab]
    simp only [show ¬ t ≤ 0 from ht.not_ge, ↓reduceIte]
    exact p.renewal_congr fun a ha =>
      (p.trajectory_eq_slab z n (by linarith [ha.1, p.age_pos])).symm

private noncomputable def evolve (p : Model) (s : ℝ≥0) (z : p.State) : p.State := by
  let h : p.Hist := ⟨fun u => p.trajectory z (s + u), p.trajectory_continuous.comp
    (continuous_const.prodMk (continuous_const.add continuous_subtype_val))⟩
  refine ⟨(z.1.1 + ↑(s : ℝ), h), (fun u => p.slab_nonneg _ _ _), ?_⟩
  change p.trajectory z ((s : ℝ) + 0) = _
  rw [add_zero]
  refine (p.trajectory_solves z (t := (s : ℝ)) s.2).trans ?_
  refine (show p.renewal z.1.1 (p.trajectory z) (s : ℝ) = _ by
    simpa only [add_zero] using (p.renewal_shift z.1.1 (p.trajectory z) (s : ℝ) 0).symm).trans ?_
  apply p.renewal_congr
  intro a ha
  have hmem : 0 - a ∈ Icc (-p.A₁) 0 := ⟨by linarith [ha.2], by linarith [p.age_pos, ha.1]⟩
  change p.trajectory z _ = p.trajectory z ((s : ℝ) + (projIcc (-p.A₁) 0 _ (0 - a)).1)
  rw [projIcc_of_mem _ hmem]

private theorem trajectory_shift (p : Model) (z : p.State) (s : ℝ≥0) {x : ℝ} (hx : -p.A₁ ≤ x) :
    p.trajectory (p.evolve s z) x = p.trajectory z (s + x) := by
  apply p.methodSteps (P := fun t => p.trajectory (p.evolve s z) t = p.trajectory z (s + t))
    _ _ x hx
  · intro t ht
    rw [p.trajectory_past _ ht.2]
    change p.trajectory z ((s : ℝ) + (projIcc (-p.A₁) 0 _ t).1) = _
    rw [projIcc_of_mem _ ht]
  · intro t ht ih
    refine (p.trajectory_solves _ ht).trans ?_
    refine Eq.trans ?_ (p.trajectory_solves z (t := (s : ℝ) + t) (add_nonneg s.2 ht)).symm
    refine Eq.trans ?_ (p.renewal_shift z.1.1 (p.trajectory z) (s : ℝ) t)
    exact p.renewal_congr (F := p.trajectory (p.evolve s z))
      (G := fun x => p.trajectory z (s + x)) (t := t) ih

/-- The continuous semiflow on endpoint-compatible nonnegative histories of a renewal model:
time `s` adds `s` to the year phase and shifts the unique population trajectory, obtained by
successive renewal on intervals of length `A₀`, by `s` along the history window `[-A₁,0]`.

Sources: Arlot, Marmi and Papini, §2, equation (2.1) and the construction of `Tˢ` after (2.3). -/
private noncomputable def builtFlow (p : Model) : Flow ℝ≥0 p.State where
  toFun := p.evolve
  cont' := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · change Continuous fun q : ℝ≥0 × p.State => q.2.1.1 + ↑(q.1 : ℝ)
      fun_prop
    · apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous fun q : (ℝ≥0 × p.State) × Icc (-p.A₁) (0 : ℝ) =>
        p.trajectory q.1.2 ((q.1.1 : ℝ) + q.2)
      apply p.trajectory_continuous.comp (f := fun q : (ℝ≥0 × p.State) × Icc (-p.A₁) (0 : ℝ) =>
        (q.1.2, (q.1.1 : ℝ) + q.2))
      fun_prop
  map_add' s t z := by
    apply Subtype.ext; apply Prod.ext
    · change z.1.1 + ↑((s : ℝ) + t) = z.1.1 + ↑(t : ℝ) + ↑(s : ℝ)
      rw [AddCircle.coe_add]; abel
    · ext u
      change p.trajectory z (((s : ℝ) + t) + u) = p.trajectory (p.evolve t z) (s + u)
      refine Eq.trans ?_ (p.trajectory_shift z t (x := (s : ℝ) + u)
        (u.2.1.trans (le_add_of_nonneg_left s.2))).symm
      congr 1; ring
  map_zero' z := by
    apply Subtype.ext; apply Prod.ext
    · change z.1.1 + ↑(0 : ℝ) = _; simp
    · ext u
      change p.trajectory z (0 + u) = _
      rw [zero_add, p.trajectory_past z u.2.2]; simp [start]

/-- The semiflow constructed from each model realizes the shifted phase and entire history
of a continuous nonnegative trajectory solving the renewal integral for every `t ≥ 0`.

Sources: Arlot, Marmi and Papini, §2, (2.1) and the definition of `Tˢ` after (2.3). -/
private theorem builtFlow_generates (p : Model) : p.Generates p.builtFlow := by
  intro z
  exact ⟨⟨p.trajectory z, p.trajectory_continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun _ => p.slab_nonneg _ _ _, fun _ ht => p.trajectory_solves z ht,
    fun _ => ⟨rfl, fun _ => rfl⟩⟩

private theorem hasFlow (p : Model) : ∃ φ, p.Generates φ :=
  ⟨p.builtFlow, p.builtFlow_generates⟩

/-- For each model, the continuous semiflow on compatible nonnegative histories given by
advancing the year phase and translating the trajectory solving the renewal equation. Its
existence is proved by continuation on time intervals of length `A₀`.

Sources: Arlot, Marmi and Papini, §2, (2.1) and the semiflow after (2.3). -/
noncomputable def semiflow (p : Model) : Flow ℝ≥0 p.State :=
  Classical.choose (show ∃ φ, p.Generates φ by exact p.hasFlow)

/-- The semiflow selected for each model gives the translated year phase and entire history
of a continuous nonnegative solution of the renewal equation at all nonnegative times.

Sources: Arlot, Marmi and Papini, §2, definition of the semiflow following (2.3). -/
theorem generates_semiflow (p : Model) : p.Generates p.semiflow := Classical.choose_spec p.hasFlow

/-- For every renewal model with `c₀ m₀ > 2`, its set of compatible, phase-labelled histories
with values in `[floor,ceiling]` and Lipschitz bound `slope` is compact in the phase and
uniform-history topology. The seasonal coefficient need not be continuous.

Sources: Arlot, Marmi and Papini, *Coupling the Yoccoz–Birkeland population model with price
dynamics*, §2, Theorem 2.1(1); compactness obtained here by Arzelà–Ascoli. -/
theorem trappingSet_compact (p : Model) (hg : 2 < p.c₀ * p.m₀) : IsCompact p.trappingSet := by
  let zero : Icc (-p.A₁) (0 : ℝ) := ⟨0, neg_nonpos.mpr p.maxAge_pos.le, le_rfl⟩
  let G : Set (ℝ × p.Hist) := (Icc 0 1 ×ˢ p.envelope) ∩ {q | q.2 zero = p.endpoint q}
  have hG : IsCompact G := (isCompact_Icc.prod (p.envelope_compact hg)).inter_right
    (isClosed_eq ((continuous_eval_const zero).comp continuous_snd) p.endpoint_continuous)
  let π (q : ℝ × p.Hist) : UnitAddCircle × p.Hist := (↑q.1, q.2)
  have hπ : Continuous π :=
    ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst).prodMk continuous_snd
  rw [Subtype.isCompact_iff]
  convert hG.image hπ using 1
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    have cover : x.1.1 ∈ ((↑) : ℝ → UnitAddCircle) '' Icc (0 : ℝ) 1 := by
      rw [show ((↑) : ℝ → UnitAddCircle) '' Icc (0 : ℝ) 1 = univ by
        simpa only [zero_add] using AddCircle.coe_image_Icc_eq (1 : ℝ) 0]
      exact mem_univ _
    obtain ⟨r,hr,he⟩ := cover
    have eq := p.endpoint_eq (r, x.1.2) x.2.1
    refine ⟨(r, x.1.2), ⟨⟨hr,hx⟩, ?_⟩, Prod.ext he rfl⟩
    change x.1.2 zero = p.endpoint (r, x.1.2)
    rw [eq]; change x.1.2 zero = p.renewal (r : UnitAddCircle) _ 0
    rw [he]; exact x.2.2
  · rintro ⟨q,hq,rfl⟩
    have he : q.2 ∈ p.envelope := hq.1.2
    have hn : ∀ u, 0 ≤ q.2 u := fun u => (p.floor_pos hg).le.trans (he.1 u).1
    exact ⟨⟨π q, hn, hq.2.trans (p.endpoint_eq q hn)⟩, he, rfl⟩

/-- Under the age condition `A₀+1 ≤ A₁` and the growth condition `c₀ m₀ > 2`, the trapping
region is nonempty at every year phase. A constant history can be chosen at that phase;
this is an endpoint compatibility assertion, not a claim that the trajectory is constant.

Sources: Derived here by the intermediate value theorem from Arlot, Marmi and Papini, §2,
equation (2.1) and the bounds in Theorem 2.1. -/
theorem exists_trappingState (p : Model) (hy : p.A₀ + 1 ≤ p.A₁) (hg : 2 < p.c₀ * p.m₀)
    (θ : UnitAddCircle) : ∃ z ∈ p.trappingSet, z.1.1 = θ ∧ ∃ v : ℝ, ∀ u, z.1.2 u = v := by
  have bounds : p.floor ≤ p.ceiling := by
    have h := Real.rpow_le_one_of_one_le_of_nonpos (p.ceiling_ge_one hy hg)
      (show 1 - p.γ ≤ 0 by linarith [p.exponent])
    exact (mul_le_mul_of_nonneg_left h (show 0 ≤ p.c₀ * p.m₀ / 2 by linarith)).trans
      (by linarith [p.seasonal_budget hy])
  let B (v : ℝ) := p.renewal θ (fun _ => v) 0
  let mass := ∫ a in p.A₀..p.A₁, p.season (θ + ↑(0 - a)) * (1 - a / p.A₁)
  have eqB (v : ℝ) : B v = (v * p.fertility v) * mass := by
    unfold B renewal mass
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ => mul_assoc ..
  have cont : ContinuousOn (fun v => B v - v) (Icc p.floor p.ceiling) := by
    simp_rw [eqB]
    have hsub : Icc p.floor p.ceiling ⊆ Ici 0 := fun _ hv => (p.floor_pos hg).le.trans hv.1
    exact ((p.regular.continuousOn.mono hsub).mul continuousOn_const).sub continuousOn_id
  have lo := p.renewal_floor θ (ContinuousMap.const ℝ p.floor) (fun _ => (p.floor_pos hg).le)
    hy hg 0 (fun _ _ => ⟨le_rfl, bounds⟩)
  have hi := (p.renewal_mem_bounds θ (fun _ => p.ceiling) 0 (fun _ _ => p.ceiling_pos.le)).2
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc' bounds cont
    (show (0 : ℝ) ∈ Icc (B p.ceiling - p.ceiling) (B p.floor - p.floor) from
      ⟨sub_nonpos.mpr hi, sub_nonneg.mpr lo⟩)
  have eq : B v = v := sub_eq_zero.mp he
  let z : p.State := ⟨(θ, ContinuousMap.const _ v), fun _ => (p.floor_pos hg).le.trans hv.1,
    eq.symm⟩
  have hL : 0 < p.slope := mul_pos p.fertility_pos (by
    linarith [(div_lt_one p.maxAge_pos).mpr p.ages])
  refine ⟨z, ⟨fun _ => hv, fun u w => ?_⟩, rfl, v, fun _ => rfl⟩
  change |v - v| ≤ _
  simpa only [sub_self, abs_zero] using (mul_nonneg hL.le (abs_nonneg ((u : ℝ) - w)))

private theorem core_nonempty (p : Model) {φ : Flow ℝ≥0 p.State} (hK : IsCompact p.trappingSet)
    (hT : IsInvariant φ p.trappingSet) (hN : p.trappingSet.Nonempty) :
    (⋂ n : ℕ, φ (n : ℝ≥0) '' p.trappingSet).Nonempty := by
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
  · rintro n _ ⟨z,hz,rfl⟩
    exact ⟨φ 1 z, hT 1 hz, by rw [Nat.cast_add, Nat.cast_one, φ.map_add]⟩
  · exact fun _ => hN.image _
  · exact hK.image (φ.continuous_toFun _)
  · exact fun n => (hK.image (φ.continuous_toFun n)).isClosed

/-- For positive ages `A₀ < A₁`, fertility scale `m₀ > 0`, exponent `γ ≥ 1` and winter length
`0 < winter < 1`, suppose `N m(N)` is uniformly continuous on `[0,∞)`. Assume
`m₀/2 ≤ m(N) ≤ m₀` on `[0,1]` and `min(1/2,N^(-γ)) m₀ ≤ m(N) ≤ m₀ N^(-γ)` for `N ≥ 1`.
The locally integrable, annually periodic season takes values in `[0,1]` and equals one on
an interval of length `1-winter` each year. Assume `A₁ ≥ max(2A₀,A₀+1)` and `c₀ m₀ > 2`,
where `c₀` integrates linear survival `1-a/A₁` from `A₀+winter` to `A₀+1`. With
`Nmax = m₀(A₁/2)(1-A₀/A₁)`, let `K` be the compatible phase-labelled histories on `[-A₁,0]`
between `(c₀ m₀/2) Nmax^(1-γ)` and `Nmax`, with Lipschitz bound `m₀(3-A₀/A₁)`.
Then `K` is compact and forward invariant for the constructed renewal semiflow. The intersection
of its integer-time images is nonempty, compact and maps onto
itself at every nonnegative real time. Every neighborhood of this intersection contains
all sufficiently late images of `K`. The attraction statement concerns `K`, not all histories.

Sources: Arlot, Marmi and Papini, *Coupling the Yoccoz–Birkeland population model with price
dynamics*, §2, Theorem 2.1(1),(3); nonemptiness and uniform attraction on `K` are derived here. -/
theorem trappingSet_and_attractor (p : Model)
    (hage : max (2 * p.A₀) (p.A₀ + 1) ≤ p.A₁) (hg : 2 < p.c₀ * p.m₀) :
    let φ := p.semiflow
    let K := p.trappingSet
    let Λ := ⋂ n : ℕ, φ (n : ℝ≥0) '' K
    IsCompact K ∧ IsInvariant φ K ∧ Λ.Nonempty ∧ IsCompact Λ ∧ (∀ s, φ s '' Λ = Λ) ∧
      ∀ U ∈ 𝓝ˢ Λ, ∀ᶠ s in atTop, φ s '' K ⊆ U :=
  ⟨p.trappingSet_compact hg, p.trappingSet_forward p.generates_semiflow hage hg,
    p.core_nonempty (p.trappingSet_compact hg) (p.trappingSet_forward p.generates_semiflow hage hg)
      (by obtain ⟨z,hz,_⟩ := p.exists_trappingState ((le_max_right ..).trans hage) hg 0
          exact ⟨z,hz⟩),
    p.semiflow.compact_invariant_attracting_iInter_nat_image (p.trappingSet_compact hg)
      (p.trappingSet_forward p.generates_semiflow hage hg)⟩

/-- For a generated renewal semiflow, the trajectory from zero at any phase has zero history
at every nonnegative time; only its year phase advances.

Sources: Derived here from Arlot, Marmi and Papini, §2, equation (2.1), by steps of length `A₀`. -/
theorem map_zeroState (p : Model) {φ : Flow ℝ≥0 p.State} (hφ : p.Generates φ)
    (θ : UnitAddCircle) (s : ℝ≥0) : φ s (p.zeroState θ) = p.zeroState (θ + ↑(s : ℝ)) := by
  obtain ⟨N, _, eqN, tr⟩ := hφ (p.zeroState θ)
  have hn := p.methodSteps (P := fun u => N u = 0) (fun t ht => by
    simpa [zeroState] using ((tr 0).2 ⟨t, ht⟩).symm) (fun t ht prev => by
      rw [eqN t ht]
      calc _ = ∫ _ in p.A₀..p.A₁, (0 : ℝ) := by
              apply intervalIntegral.integral_congr
              intro a ha
              rw [uIcc_of_le p.ages.le] at ha
              simp [prev a ha]
           _ = 0 := intervalIntegral.integral_zero)
  apply Subtype.ext
  apply Prod.ext (tr s).1
  ext u
  exact ((tr s).2 u).trans (hn _ (u.2.1.trans (le_add_of_nonneg_left s.2)))

/-- If at every point of a compatible initial history either the population or the seasonal
factor vanishes, then every generating semiflow carries it to a zero history by time `A₁`.
This includes nonzero histories supported wholly in the winter closure of reproduction.

Sources: Derived here from Arlot, Marmi and Papini, §2, equations (2.1)–(2.2). -/
theorem map_eq_zeroState_of_season_null (p : Model) {φ : Flow ℝ≥0 p.State} (hφ : p.Generates φ)
    {z : p.State} (hz : ∀ u, z.1.2 u * p.season (z.1.1 + ↑(u : ℝ)) = 0)
    (s : ℝ≥0) (hs : p.A₁ ≤ (s : ℝ)) : φ s z = p.zeroState (z.1.1 + ↑(s : ℝ)) := by
  obtain ⟨N, _, eqN, tr⟩ := hφ z
  let P (u : ℝ) := N u * p.season (z.1.1 + ↑u) = 0
  have renew (t : ℝ) (H : ∀ a ∈ Icc p.A₀ p.A₁, P (t - a)) : p.renewal z.1.1 N t = 0 := by
    refine Eq.trans (b := ∫ _ in p.A₀..p.A₁, (0 : ℝ)) ?_ intervalIntegral.integral_zero
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le p.ages.le] at ha
    dsimp only
    rcases mul_eq_zero.mp (H a ha) with hx | hx
    · rw [hx, zero_mul, zero_mul, zero_mul]
    · rw [hx, mul_zero, zero_mul]
  have allP := p.methodSteps (P := P) (fun t ht => by
    have h : z.1.2 ⟨t, ht⟩ = N t := by simpa using (tr 0).2 ⟨t, ht⟩
    change N t * _ = 0
    rw [← h]; exact hz ⟨t, ht⟩) (fun t ht H => by
      change N t * _ = 0
      rw [eqN t ht, renew t H, zero_mul])
  have extinct (t : ℝ) (ht : 0 ≤ t) : N t = 0 :=
    (eqN t ht).trans (renew t fun a ha => allP _ (by linarith [ha.2]))
  apply Subtype.ext
  apply Prod.ext (tr s).1
  ext u
  exact ((tr s).2 u).trans (extinct _ (by linarith only [hs, (u.2.1 : -p.A₁ ≤ (u : ℝ))]))

/-- If `c₀ m₀ > 2`, the intersection of the integer-time images of `K` does not attract
every compatible history under a generated renewal semiflow: an open set containing the
intersection misses the entire orbit of the zero history at each starting phase. Thus the
compact-core theorem does not imply whole-space attraction.

Sources: Derived here from Arlot, Marmi and Papini, §2, (2.1) and the stated positive floor
of `K` in Theorem 2.1. -/
theorem exists_open_missing_zero_orbit (p : Model) {φ : Flow ℝ≥0 p.State} (hφ : p.Generates φ)
    (hg : 2 < p.c₀ * p.m₀) : ∃ U : Set p.State, IsOpen U ∧
    (⋂ n : ℕ, φ (n : ℝ≥0) '' p.trappingSet) ⊆ U ∧
    ∀ (θ : UnitAddCircle) (s : ℝ≥0), φ s (p.zeroState θ) ∉ U := by
  let zero : Icc (-p.A₁) (0 : ℝ) := ⟨0, neg_nonpos.mpr p.maxAge_pos.le, le_rfl⟩
  let U : Set p.State := {z | 0 < z.1.2 zero}
  refine ⟨U, isOpen_lt continuous_const ((continuous_eval_const zero).comp
    (continuous_snd.comp continuous_subtype_val)), ?_, ?_⟩
  · intro z hz
    have h : z ∈ p.trappingSet := by simpa using mem_iInter.mp hz 0
    exact (p.floor_pos hg).trans_le (h.1 zero).1
  · intro θ s
    rw [p.map_zeroState hφ]
    exact lt_irrefl (0 : ℝ)

end Model
end YoccozBirkeland
