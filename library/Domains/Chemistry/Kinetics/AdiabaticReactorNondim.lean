/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Chemistry.ReactingTransportPorts
public import PhyslibExt.Chemistry.AdiabaticReactorUniqueness
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Nondimensionalization of the adiabatic stirred-tank reactor

Consider a constant-volume, constant-pressure adiabatic stirred tank with a single first-order
Arrhenius reaction. Flow, volume, feed concentration and absolute temperature, rate prefactor,
activation energy, gas constant and volumetric heat capacity are positive. Reaction enthalpy is
constant and nonpositive. Set `D = Q/V`, `τ = D t`, `c = C/Cin` and `θ = T/Tin`.
A positive-temperature path satisfies the dimensional balances on `I` if and only if its scaled
path satisfies the dimensionless balances on `D I` with positive temperature. Positive-temperature
equilibria and admissible initial data correspond under the same scaling; all three equivalences
are stated in `nondimensionalization_correspondences`. The adiabatic model excludes external
cooling and zero activation energy but includes zero heat release.

At equilibrium the conversion `x = 1 - c` sets the temperature through `θ = 1 + β x`.
The scalar conversion residual changes sign between zero and one. Its roots need not be unique;
`β b < 4` is a sufficient condition. Strictly positive heat generation and removal require
strictly negative reaction enthalpy, not merely nonpositive enthalpy.

## Reference

- J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
  2nd ed., seventh printing, §6.3, equations 6.30–6.32 (pp. 284–285), and §6.3.1,
  adiabatic material and energy balances (pp. 288–289).
  <https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/>
-/

@[expose] public section

namespace Domains.Chemistry.Kinetics.AdiabaticReactorNondim

open Chemistry.ReactingTransportPorts Chemistry.AdiabaticReactor

/-- Data for one first-order reaction in a constant-pressure, constant-volume adiabatic tank.
All scales are positive; the constant reaction enthalpy may be negative (exothermic) or zero.
The feed and contents have the same constant volumetric heat capacity. -/
structure Parameters where
  /-- Volumetric flow rate. -/
  Q : ℝ
  /-- Reactor volume. -/
  V : ℝ
  /-- Feed concentration. -/
  Cin : ℝ
  /-- Feed absolute temperature. -/
  Tin : ℝ
  /-- Arrhenius prefactor. -/
  k₀ : ℝ
  /-- Activation energy. -/
  Ea : ℝ
  /-- Gas constant. -/
  R : ℝ
  /-- Volumetric heat capacity. -/
  ρCp : ℝ
  /-- Reaction enthalpy. -/
  ΔH : ℝ
  Q_pos : 0 < Q
  V_pos : 0 < V
  Cin_pos : 0 < Cin
  Tin_pos : 0 < Tin
  k₀_pos : 0 < k₀
  Ea_pos : 0 < Ea
  R_pos : 0 < R
  ρCp_pos : 0 < ρCp
  ΔH_nonpos : ΔH ≤ 0

namespace Parameters

/-- The dilution rate `D = Q/V` for the positive flow and volume. -/
noncomputable def D (p : Parameters) : ℝ := p.Q / p.V

/-- The log prefactor `a = log(k₀/D)` for the positive rate and dilution scales. -/
noncomputable def a (p : Parameters) : ℝ := Real.log (p.k₀ / p.D)

/-- The dimensionless activation energy `b = Ea/(R Tin)`. -/
noncomputable def b (p : Parameters) : ℝ := p.Ea / (p.R * p.Tin)

/-- The adiabatic temperature rise at full conversion, in units of feed temperature:
`β = -ΔH * Cin / (ρCp * Tin)`. -/
noncomputable def β (p : Parameters) : ℝ := -p.ΔH * p.Cin / (p.ρCp * p.Tin)

/-- The feed-temperature Damköhler number `Da = k₀ * exp(-Ea / (R * Tin)) / D`. -/
noncomputable def Da (p : Parameters) : ℝ := arrheniusRateConstant p.k₀ (p.Ea / p.R) p.Tin / p.D

/-- The concentration and temperature rates in the adiabatic tank are
```
(D * (Cin - C) - k₀ * exp(-Ea / (R * T)) * C,
 D * (Tin - T) + (-ΔH / ρCp) * k₀ * exp(-Ea / (R * T)) * C).
```
Only `T > 0` is physical. At `T = 0`, total division gives `1 / 0 = 0`, so `exp 0 = 1`
and the rate constant is `k₀`. The field there is
`(D * (Cin - C) - k₀ * C, D * Tin + (-ΔH / ρCp) * k₀ * C)`. -/
noncomputable def field (p : Parameters) (C T : ℝ) : ℝ × ℝ :=
  cstrField p.D (-p.ΔH / p.ρCp) 0 p.Cin p.Tin 0 (arrheniusRateConstant p.k₀ (p.Ea / p.R)) (C, T)

end Parameters

private lemma dilution_pos (p : Parameters) : 0 < p.D := div_pos p.Q_pos p.V_pos

/-- For physical parameters, the dimensionless activation energy `b = Ea / (R * Tin)` and the
feed Damköhler number `Da` are positive. The adiabatic temperature rise `β` is nonnegative. -/
theorem parameter_signs (p : Parameters) : 0 < p.b ∧ 0 ≤ p.β ∧ 0 < p.Da :=
  ⟨div_pos p.Ea_pos (mul_pos p.R_pos p.Tin_pos),
    div_nonneg (mul_nonneg (neg_nonneg.mpr p.ΔH_nonpos) p.Cin_pos.le)
      (mul_pos p.ρCp_pos p.Tin_pos).le,
    div_pos (mul_pos p.k₀_pos (Real.exp_pos _)) (dilution_pos p)⟩

/-- For physical parameters, dividing the dimensional Arrhenius rate by `D` gives
`exp (a - b / (T/Tin))`. This identity of totalized expressions holds for every real `T`;
only `T > 0` is physical. -/
theorem scaled_rate (p : Parameters) (T : ℝ) :
    arrheniusRateConstant p.k₀ (p.Ea / p.R) T / p.D = Real.exp (p.a - p.b / (T / p.Tin)) := by
  rw [Parameters.a, sub_eq_add_neg, Real.exp_add, Real.exp_log (div_pos p.k₀_pos (dilution_pos p))]
  unfold arrheniusRateConstant Parameters.b
  have he : -(p.Ea / p.R) / T = -(p.Ea / (p.R * p.Tin) / (T / p.Tin)) := by
    by_cases hT : T = 0
    · simp [hT]
    · field_simp [hT, p.Tin_pos.ne', p.R_pos.ne']
  rw [he]
  ring

private lemma field_components (p : Parameters) (C T : ℝ) :
    (p.field C T).1 = p.D * p.Cin *
      (1 - C / p.Cin - Real.exp (p.a - p.b / (T / p.Tin)) * (C / p.Cin)) ∧
    (p.field C T).2 = p.D * p.Tin *
      (1 - T / p.Tin + p.β * Real.exp (p.a - p.b / (T / p.Tin)) * (C / p.Cin)) := by
  rw [← scaled_rate]
  simp only [Parameters.field, cstrField, concentrationRhs, temperatureRhs, zero_mul, sub_zero,
    Parameters.β]
  constructor <;> field_simp [p.Cin_pos.ne', p.Tin_pos.ne', (dilution_pos p).ne']

private lemma rescale_deriv_iff {f : ℝ → ℝ} {v D m t : ℝ} {I : Set ℝ}
    (hD : D ≠ 0) (hm : m ≠ 0) :
    HasDerivWithinAt f (D * m * v) I t ↔ HasDerivWithinAt (fun τ ↦ f (τ / D) / m) v
      ((fun s ↦ D * s) '' I) (D * t) := by
  have hinv (s : ℝ) : D * s / D = s := mul_div_cancel_left₀ _ hD
  have hback : Set.MapsTo (fun τ ↦ τ / D) ((fun s ↦ D * s) '' I) I := by
    rintro _ ⟨s, hs, rfl⟩
    simpa only [hinv] using hs
  constructor
  · intro hf
    have hf' : HasDerivWithinAt f (D * m * v) I (D * t / D) := by rwa [hinv]
    have hd := ((hasDerivAt_id' (D * t)).div_const D).hasDerivWithinAt (s := (D * ·) '' I)
    exact ((hf'.comp (D * t) hd hback).div_const m).congr_deriv (by field_simp)
  · intro hf
    have hd := ((hasDerivAt_id' t).const_mul D).hasDerivWithinAt (s := I)
    have h := (hf.comp t hd (Set.mapsTo_image _ _)).const_mul m
    simpa only [Function.comp_def, hinv, mul_div_cancel₀ _ hm, mul_one, mul_left_comm,
      mul_comm, mul_assoc] using h

/-- A path with `T > 0` on `I` solves the dimensional balances
`C' = D * (Cin - C) - k₀ * exp(-Ea / (R * T)) * C` and
`T' = D * (Tin - T) + (-ΔH / ρCp) * k₀ * exp(-Ea / (R * T)) * C`
iff its scaled path has `θ > 0` and solves `c' = 1 - c - exp(a - b / θ) * c` and
`θ' = 1 - θ + β * exp(a - b / θ) * c` on the image of `I` under `τ = D t`.
Here `c = C/Cin` and `θ = T/Tin`; the scaled derivatives are with respect to `τ`.
At an included endpoint of a nondegenerate interval the derivative is one-sided. On a singleton
the within-derivative condition allows any derivative value; the temperature must still be
positive. -/
theorem nondimensionalization (p : Parameters) (C T : ℝ → ℝ) (I : Set ℝ) :
    let J := (fun t ↦ p.D * t) '' I
    let c := fun τ ↦ C (τ / p.D) / p.Cin
    let θ := fun τ ↦ T (τ / p.D) / p.Tin
    (∀ t ∈ I, 0 < T t ∧ HasDerivWithinAt C (p.field (C t) (T t)).1 I t ∧
      HasDerivWithinAt T (p.field (C t) (T t)).2 I t) ↔
    (∀ τ ∈ J, 0 < θ τ ∧ HasDerivWithinAt c (1 - c τ - Real.exp (p.a - p.b / θ τ) * c τ) J τ ∧
      HasDerivWithinAt θ (1 - θ τ + p.β * Real.exp (p.a - p.b / θ τ) * c τ) J τ) := by
  dsimp only
  have hD := (dilution_pos p).ne'
  have at_time (t : ℝ) := field_components p (C t) (T t)
  constructor
  · intro h _ hτ
    obtain ⟨t, ht, rfl⟩ := hτ
    simp only [mul_div_cancel_left₀ _ hD]
    obtain ⟨hT, hC', hT'⟩ := h t ht
    rw [(at_time t).1] at hC'
    rw [(at_time t).2] at hT'
    exact ⟨div_pos hT p.Tin_pos, (rescale_deriv_iff hD p.Cin_pos.ne').mp hC',
      (rescale_deriv_iff hD p.Tin_pos.ne').mp hT'⟩
  · intro h t ht
    have hh := h (p.D * t) ⟨t, ht, rfl⟩
    simp only [mul_div_cancel_left₀ _ hD] at hh
    rw [(at_time t).1, (at_time t).2]
    exact ⟨(div_pos_iff_of_pos_right p.Tin_pos).mp hh.1,
      (rescale_deriv_iff hD p.Cin_pos.ne').mpr hh.2.1,
      (rescale_deriv_iff hD p.Tin_pos.ne').mpr hh.2.2⟩

/-- For positive feed scales, `0 ≤ C(0) ≤ Cin` with `0 < T(0)` holds iff
`0 ≤ c(0) ≤ 1` and `0 < θ(0)` in rescaled time and feed units. -/
theorem initial_data_iff (p : Parameters) (C T : ℝ → ℝ) :
    (C 0 ∈ Set.Icc 0 p.Cin ∧ 0 < T 0) ↔
      C (0 / p.D) / p.Cin ∈ Set.Icc 0 1 ∧ 0 < T (0 / p.D) / p.Tin := by
  simp only [zero_div, Set.mem_Icc, le_div_iff₀ p.Cin_pos, zero_mul, div_le_one p.Cin_pos,
    div_pos_iff_of_pos_right p.Tin_pos]

/-- For physical parameters and arbitrary real `C` and `T`, the dimensional field is zero iff
the feed-scaled pair satisfies both dimensionless steady balances. This is an algebraic statement
using total real division; only states with `T > 0` have a physical temperature. -/
theorem equilibrium_iff (p : Parameters) (C T : ℝ) :
    p.field C T = 0 ↔ IsSteadyState p.a p.b p.β (C / p.Cin, T / p.Tin) := by
  rw [Prod.ext_iff, (field_components p C T).1, (field_components p C T).2]
  simp [IsSteadyState, (dilution_pos p).ne', p.Cin_pos.ne', p.Tin_pos.ne']

/-- Under `τ = D t`, `c = C/Cin` and `θ = T/Tin`, the positive-temperature solutions of
`C' = D * (Cin - C) - k₀ * exp(-Ea / (R * T)) * C` and
`T' = D * (Tin - T) + (-ΔH / ρCp) * k₀ * exp(-Ea / (R * T)) * C` on `I`
correspond exactly to the positive-temperature solutions of `c' = 1 - c - exp(a - b / θ) * c` and
`θ' = 1 - θ + β * exp(a - b / θ) * c` on the scaled time set. The same scaling identifies
positive-temperature equilibria and takes the initial conditions `0 ≤ C(0) ≤ Cin`, `0 < T(0)`
to `0 ≤ c(0) ≤ 1`, `0 < θ(0)` and back. -/
theorem nondimensionalization_correspondences (p : Parameters) (C T : ℝ → ℝ) (I : Set ℝ) :
    let J := (fun t ↦ p.D * t) '' I
    let c := fun τ ↦ C (τ / p.D) / p.Cin
    let θ := fun τ ↦ T (τ / p.D) / p.Tin
    ((∀ t ∈ I, 0 < T t ∧ HasDerivWithinAt C (p.field (C t) (T t)).1 I t ∧
      HasDerivWithinAt T (p.field (C t) (T t)).2 I t) ↔
      ∀ τ ∈ J, 0 < θ τ ∧ HasDerivWithinAt c (1 - c τ - Real.exp (p.a - p.b / θ τ) * c τ) J τ ∧
        HasDerivWithinAt θ (1 - θ τ + p.β * Real.exp (p.a - p.b / θ τ) * c τ) J τ) ∧
    (∀ Cₛ Tₛ : ℝ, (0 < Tₛ ∧ p.field Cₛ Tₛ = 0) ↔
      0 < Tₛ / p.Tin ∧ IsSteadyState p.a p.b p.β (Cₛ / p.Cin, Tₛ / p.Tin)) ∧
    ((C 0 ∈ Set.Icc 0 p.Cin ∧ 0 < T 0) ↔ c 0 ∈ Set.Icc 0 1 ∧ 0 < θ 0) := by
  refine ⟨nondimensionalization p C T I, fun Cₛ Tₛ ↦ ?_, initial_data_iff p C T⟩
  exact and_congr (div_pos_iff_of_pos_right p.Tin_pos).symm (equilibrium_iff p Cₛ Tₛ)

/-- The conversion residual on the adiabatic line `θ = 1 + β * x` is
`exp(a - b / (1 + β * x)) * (1 - x) - x`. At `1 + β * x = 0`, the quotient `b / 0` is zero
by the convention `x / 0 = 0` for real division. -/
noncomputable def conversionResidual (p : Parameters) (x : ℝ) : ℝ :=
  Real.exp (p.a - p.b / (1 + p.β * x)) * (1 - x) - x

private lemma steady_conversion_iff (p : Parameters) (x θ : ℝ) :
    IsSteadyState p.a p.b p.β (1 - x, θ) ↔ θ = 1 + p.β * x ∧ conversionResidual p x = 0 := by
  change (1 - (1 - x) - Real.exp (p.a - p.b / θ) * (1 - x) = 0 ∧
    1 - θ + p.β * Real.exp (p.a - p.b / θ) * (1 - x) = 0) ↔ _
  constructor
  · rintro ⟨hc, ht⟩
    have hline : θ = 1 + p.β * x := by linear_combination -(ht + p.β * hc)
    refine ⟨hline, ?_⟩
    unfold conversionResidual
    rw [← hline]
    linarith only [hc]
  · rintro ⟨rfl, hx⟩
    unfold conversionResidual at hx
    constructor
    · linarith only [hx]
    · linear_combination p.β * hx

/-- For any real dimensional state of a physical reactor, set `x = 1 - C/Cin`. Both balances
vanish iff the temperature lies on `T = Tin + (Tin β) x` and the scalar conversion residual
vanishes. Retaining the temperature condition is necessary for the reverse implication. -/
theorem equilibrium_iff_conversion (p : Parameters) (C T : ℝ) :
    let x := 1 - C / p.Cin
    p.field C T = 0 ↔ T = p.Tin + (p.Tin * p.β) * x ∧ conversionResidual p x = 0 := by
  dsimp only
  rw [equilibrium_iff, ← sub_sub_cancel 1 (C / p.Cin)]
  -- Eliminate temperature in normalized coordinates, then restore its feed units.
  rw [steady_conversion_iff, div_eq_iff p.Tin_pos.ne']
  ring_nf

/-- For any real conversion `x`, reconstructing `C = Cin (1 - x)` and `T = Tin (1 + β x)`
turns the two dimensional equilibrium equations into precisely one scalar equation. For `β > 0`,
`x = -1/β` gives `T = 0`: the identity there uses Lean's `b / 0 = 0`, not a physical rate. -/
theorem balances_on_adiabatic_line_iff (p : Parameters) (x : ℝ) :
    p.field (p.Cin * (1 - x)) (p.Tin * (1 + p.β * x)) = 0 ↔ conversionResidual p x = 0 := by
  rw [equilibrium_iff, mul_div_cancel_left₀ _ p.Cin_pos.ne', mul_div_cancel_left₀ _ p.Tin_pos.ne',
    steady_conversion_iff, eq_self, true_and]

/-- On the physical conversion interval the same residual is the feed Damköhler number times
`exp (b β x / (1 + β x)) (1 - x)`, minus `x`. Here `Da > 0`, and `1 + β x ≥ 1`. -/
theorem conversionResidual_eq_damkohler (p : Parameters) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    conversionResidual p x = p.Da * Real.exp (p.b * p.β * x / (1 + p.β * x)) * (1 - x) - x := by
  have hDa := scaled_rate p p.Tin
  rw [div_self p.Tin_pos.ne', div_one] at hDa
  have hθ : 0 < 1 + p.β * x := by linarith only [mul_nonneg (parameter_signs p).2.1 hx.1]
  rw [conversionResidual, (show p.Da = _ from hDa), ← Real.exp_add]
  congr 3
  field_simp [hθ.ne']
  ring

/-- For every physical parameter set, every real root of `conversionResidual` lies strictly
in `(0, 1)`. -/
theorem conversion_mem_Ioo (p : Parameters) {x : ℝ} (hx : conversionResidual p x = 0) :
    x ∈ Set.Ioo 0 1 := by
  let k := Real.exp (p.a - p.b / (1 + p.β * x))
  have hk : 0 < k := Real.exp_pos _
  have hd : 0 < 1 + k := by linarith
  change k * (1 - x) - x = 0 at hx
  have he : x = k / (1 + k) := (eq_div_iff hd.ne').2 (by linarith only [hx])
  exact he ▸ ⟨div_pos hk hd, (div_lt_one hd).2 (by linarith)⟩

/-- For physical parameters (including zero enthalpy), some `0 < x < 1` makes the scalar
residual zero and yields a dimensional equilibrium. This uses continuity on `[0,1]`, where
the temperature denominator is at least one; no uniqueness condition is required. -/
theorem exists_equilibrium (p : Parameters) :
    ∃ x ∈ Set.Ioo 0 1, conversionResidual p x = 0 ∧
      p.field (p.Cin * (1 - x)) (p.Tin * (1 + p.β * x)) = 0 := by
  have hθ (x : ℝ) (hx : x ∈ Set.Icc 0 1) : 1 + p.β * x ≠ 0 := by
    have := mul_nonneg (parameter_signs p).2.1 hx.1
    linarith
  have hc : ContinuousOn (conversionResidual p) (Set.Icc 0 1) := by
    unfold conversionResidual
    fun_prop (disch := exact hθ _ ‹_›)
  have hl : 0 ≤ conversionResidual p 0 := by simp [conversionResidual, (Real.exp_pos _).le]
  have hr : conversionResidual p 1 ≤ 0 := by simp [conversionResidual]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc' zero_le_one hc
    (show 0 ∈ Set.Icc (conversionResidual p 1) (conversionResidual p 0) from ⟨hr, hl⟩)
  exact ⟨x, conversion_mem_Ioo p hx, hx, (balances_on_adiabatic_line_iff p x).mpr hx⟩

/-- If `ΔH < 0` and both dimensional balances vanish, the heat generated by the reaction and
the sensible heat removed by flow above feed temperature are strictly positive, expressed as
temperature rates after division by the volumetric heat capacity. -/
theorem equilibrium_heat_pos (p : Parameters) {C T : ℝ} (hexo : p.ΔH < 0)
    (he : p.field C T = 0) :
    0 < (-p.ΔH / p.ρCp) * arrheniusRateConstant p.k₀ (p.Ea / p.R) T * C ∧
      0 < p.D * (T - p.Tin) := by
  obtain ⟨hline, hx⟩ := (equilibrium_iff_conversion p C T).mp he
  obtain ⟨hx₀, hx₁⟩ := conversion_mem_Ioo p hx
  have hC : 0 < C := (div_pos_iff_of_pos_right p.Cin_pos).mp (by linarith only [hx₁])
  have hβ : 0 < p.β := div_pos (mul_pos (neg_pos.mpr hexo) p.Cin_pos) (mul_pos p.ρCp_pos p.Tin_pos)
  refine ⟨mul_pos (mul_pos (div_pos (neg_pos.mpr hexo) p.ρCp_pos)
    (mul_pos p.k₀_pos (Real.exp_pos _))) hC, mul_pos (dilution_pos p) ?_⟩
  rw [hline, add_sub_cancel_left]
  exact mul_pos (mul_pos p.Tin_pos hβ) hx₀

/-- For physical parameters, `β b < 4` suffices for a unique real conversion root. This is the
dimensionless steady-pair criterion in conversion coordinates; necessity is not asserted. -/
theorem unique_conversion_of_small_heat_feedback (p : Parameters) (h : p.β * p.b < 4) :
    ∃! x : ℝ, conversionResidual p x = 0 := by
  obtain ⟨_, heq⟩ := steady_state_interval_and_uniqueness p.a (parameter_signs p).1
    (parameter_signs p).2.1
  obtain ⟨s, _, hu⟩ := heq h
  obtain ⟨x, _, hx, _⟩ := exists_equilibrium p
  have hs (y : ℝ) (hy : conversionResidual p y = 0) :=
    hu (1 - y, 1 + p.β * y) ((steady_conversion_iff p y _).mpr ⟨rfl, hy⟩)
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  have hxy : 1 - y = 1 - x := congrArg Prod.fst ((hs y hy).trans (hs x hx).symm)
  linarith only [hxy]

end Domains.Chemistry.Kinetics.AdiabaticReactorNondim
