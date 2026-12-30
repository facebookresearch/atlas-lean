/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIR
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Domains.Biology.Epidemiology.SIRExistence
import Domains.Biology.Epidemiology.SIRSingleSwitchIntervention
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Optimal SIR intervention under a hospital-capacity constraint

This module defines a normalized SIR intervention with parameters
`WantedExt.Biology.SIRHospitalCapacity.Parameters`, whose control `σ` takes values in `[σs, σf]`
almost everywhere on `[0, T]` and satisfies `∫₀ᵀ σ ≥ σs τ + σf (T - τ)`, and whose objective is
the susceptible
fraction that remains when the epidemic runs free after `T`. It proves the form of an optimal
control under the hospital constraint `y ≤ K`.

## Main definitions

* `WantedExt.Biology.SIRHospitalCapacity.ControlledTrajectory`: the controlled SIR equations in
  integral form.
* `WantedExt.Biology.SIRHospitalCapacity.Admissible` and
  `WantedExt.Biology.SIRHospitalCapacity.Optimal`: admissible and optimal interventions, with or
  without the hospital constraint.
* `WantedExt.Biology.SIRHospitalCapacity.fourPhaseControl`: the free–boundary–strict–free control.
* `WantedExt.Biology.SIRHospitalCapacity.boundaryBudget` and
  `WantedExt.Biology.SIRHospitalCapacity.BudgetCrossing`: the strict-intervention length `F(t)`
  that the budget allows after a boundary arc ending at `t`, and the crossing of `t + F(t)` with
  the horizon `T`.

## Main results

* `WantedExt.Biology.SIRHospitalCapacity.optimal_control_and_switching_times`: given
  unconstrained and constrained optimizers — assuming the unconstrained optimum is unique up to
  a.e. control equality, the selected constrained optimum ends strictly below `K`, and if the
  unconstrained trajectory breaches `K` then `x(s) > 1 / (σf)` holds at every `ContactOrExit`
  of the selected trajectory — the constrained control is unique up to null sets and has
  free–boundary–strict–free form. It equals the unconstrained optimal control when the latter
  respects the capacity; otherwise the boundary arc starts at the first capacity hit of the free
  trajectory and its end is given by the three-case rule.

## Proof outline

The proof uses the cumulative removals `w = x₀ + y₀ - x - y` as independent variable and the level
`J = log x + σf w`, which is nondecreasing with slope at most `σf - σs` in `w`; the final
susceptible fraction increases with the final level. The hospital constraint is a lower barrier for
`J`. Every admissible trajectory is compared with one that follows the barrier, climbs at slope
`σf - σs` and then stays level, has the same end point and duration, and uses no more of the
budget. Local perturbations of the optimal climb give sign conditions on the switching function,
and convexity of `1 / y` in `w` turns them into uniqueness and the three cases.

Source: Rocío Balderrama, Mariana Inés Prieto, Constanza Sánchez de la Vega and Federico Vazquez,
*Optimal control for a SIR model with limited hospitalised patients*, Theorems 2.1 and 4.1,
arXiv:2406.06770; Mathematical Biosciences 378 (2024), 109317 (not read; unverified).
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace WantedExt.Biology.SIRHospitalCapacity

/-- Parameters of a normalized SIR intervention: the tuple `(γ, σs, σf, T, τ, K, x₀, y₀)` of
the recovery rate `γ` per unit time, the strict and free reproduction numbers `σs` and `σf`,
the horizon `T`, the strict-measure allowance `τ`, the hospital capacity `K`, and the initial
susceptible and infected fractions `x₀` and `y₀`. -/
structure Parameters where
  γ : ℝ
  σs : ℝ
  σf : ℝ
  T : ℝ
  τ : ℝ
  K : ℝ
  x₀ : ℝ
  y₀ : ℝ

/-- A control, its susceptible and infected fractions, and its final susceptible fraction.
The relations among these data are imposed by `Admissible`. -/
structure Intervention where
  σ : ℝ → ℝ
  x : ℝ → ℝ
  y : ℝ → ℝ
  finalSusceptible : ℝ

/-- Integral formulation of the controlled normalized SIR equations: `x` and `y` are
continuous on `[0, T]`, `-γ σ x y` and `γ σ x y - γ y` are integrable on `[0, T]`, and for
`t ∈ [0, T]`, `x(t) = x₀ - ∫₀ᵗ γ σ x y` and `y(t) = y₀ + ∫₀ᵗ (γ σ x y - γ y)`. Integrable
right-hand sides allow switching controls and determine absolutely continuous state
trajectories. -/
def ControlledTrajectory (p : Parameters) (σ x y : ℝ → ℝ) : Prop :=
  ContinuousOn x (Icc 0 p.T) ∧ ContinuousOn y (Icc 0 p.T) ∧
    IntervalIntegrable (fun t => -p.γ * σ t * x t * y t) volume 0 p.T ∧
    IntervalIntegrable (fun t => p.γ * σ t * x t * y t - p.γ * y t) volume 0 p.T ∧
    ∀ t ∈ Icc 0 p.T,
      x t = p.x₀ + ∫ r in (0 : ℝ)..t, -p.γ * σ r * x r * y r ∧
      y t = p.y₀ + ∫ r in (0 : ℝ)..t, p.γ * σ r * x r * y r - p.γ * y r

/-- `z` is the free final size from `(x, y)`: the limit of `S(t)` as `t → ∞` for a solution
of `S' = -γ σf S I`, `I' = γ σf S I - γ I`, `R' = γ I` on `[0, ∞)` with `S(0) = x`,
`I(0) = y` and `R(0) = 1 - x - y`. -/
def FreeFinalSize (p : Parameters) (x y z : ℝ) : Prop :=
  ∃ S I R : ℝ → ℝ,
    MathlibExt.Biology.Epidemiology.SIR.IsSolution (p.γ * p.σf) p.γ 1 S I R ∧
      S 0 = x ∧ I 0 = y ∧ R 0 = 1 - x - y ∧ Tendsto S atTop (𝓝 z)

/-- An intervention is admissible, with or without the constraint `y ≤ K` on `[0, T]`, when
its control `σ` is integrable on `[0, T]` with `σs ≤ σ ≤ σf` almost everywhere there,
`(σ, x, y)` solves the controlled SIR equations on `[0, T]` in integral form, `0 < x(t)`,
`0 < y(t)` and `x(t) + y(t) ≤ 1` for `t ∈ [0, T]`, the budget
`∫₀ᵀ σ ≥ σs τ + σf (T - τ)` holds, `y ≤ K` on `[0, T]` when the constraint is imposed, and
its final susceptible fraction is the free final size from `(x(T), y(T))`. -/
def Admissible (p : Parameters) (hospital : Bool) (a : Intervention) : Prop :=
  IntervalIntegrable a.σ volume 0 p.T ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 p.T), p.σs ≤ a.σ t ∧ a.σ t ≤ p.σf) ∧
    ControlledTrajectory p a.σ a.x a.y ∧
    (∀ t ∈ Icc 0 p.T, 0 < a.x t ∧ 0 < a.y t ∧ a.x t + a.y t ≤ 1) ∧
    p.σs * p.τ + p.σf * (p.T - p.τ) ≤ ∫ t in (0 : ℝ)..p.T, a.σ t ∧
    (hospital = true → ∀ t ∈ Icc 0 p.T, a.y t ≤ p.K) ∧
    FreeFinalSize p (a.x p.T) (a.y p.T) a.finalSusceptible

/-- An admissible intervention, with or without the hospital constraint, whose final
susceptible fraction is at least that of every admissible intervention. -/
def Optimal (p : Parameters) (hospital : Bool) (a : Intervention) : Prop :=
  Admissible p hospital a ∧
    ∀ b : Intervention, Admissible p hospital b → b.finalSusceptible ≤ a.finalSusceptible

/-- Equality of controls modulo null sets on the intervention horizon. -/
def SameControl (p : Parameters) (a b : Intervention) : Prop :=
  a.σ =ᵐ[volume.restrict (Icc 0 p.T)] b.σ

/-- A contact or exit point of `y` at the capacity `K`: a time `s ∈ (0, T)` with
`y(s) = K` that is either an isolated point of the contact set `{t ∈ [0, T] : y(t) = K}` or
the right end of an interval `[a, s]`, `0 ≤ a < s`, on which `y = K`. -/
def ContactOrExit (p : Parameters) (y : ℝ → ℝ) (s : ℝ) : Prop :=
  s ∈ Ioo 0 p.T ∧ y s = p.K ∧
    ((∃ ε > 0, ∀ t ∈ Icc 0 p.T, |t - s| < ε → y t = p.K → t = s) ∨
      ∃ a ∈ Ico 0 s, ∀ t ∈ Icc a s, y t = p.K)

/-- The free–boundary–strict–free control: `σf` for `t ≤ t₁`, `1 / x(t)` for
`t₁ < t ≤ t₂`, `σs` for `t₂ < t ≤ t₂ + μ`, and `σf` afterwards. -/
noncomputable def fourPhaseControl (p : Parameters) (x : ℝ → ℝ) (t₁ t₂ μ : ℝ) (t : ℝ) : ℝ :=
  if t ≤ t₁ then p.σf
  else if t ≤ t₂ then 1 / x t
  else if t ≤ t₂ + μ then p.σs
  else p.σf

/-- The strict-intervention length allowed by the budget after a boundary arc that starts at
`t₁` with susceptible fraction `x_b`:
`F(t) = τ + σf (t - t₁) / (σs - σf) + ln(1 - γ K (t - t₁) / x_b) / (γ K (σs - σf))`,
the source's (29). -/
noncomputable def boundaryBudget (p : Parameters) (t₁ xb t : ℝ) : ℝ :=
  p.τ + p.σf * (t - t₁) / (p.σs - p.σf) +
    Real.log (1 - p.γ * p.K * (t - t₁) / xb) / (p.γ * p.K * (p.σs - p.σf))

/-- A crossing time `t_c` of `t + F(t)` with the terminal time `T` on `[t₁, t_f]`:
`t_c ∈ [t₁, t_f]`, `t + F(t) < T` on `[t₁, t_c)` and `t + F(t) > T` on `(t_c, t_f]`,
`t_c + F(t_c) = T` when `t₁ < t_c < t_f`, `t_c = t₁` when `t + F(t) > T` on all of
`(t₁, t_f]`, and `t_c = t_f` when `t + F(t) < T` on all of `[t₁, t_f)`. -/
def BudgetCrossing (T t₁ tf tc : ℝ) (F : ℝ → ℝ) : Prop :=
  tc ∈ Icc t₁ tf ∧
    (∀ t ∈ Ico t₁ tc, t + F t < T) ∧
    (∀ t ∈ Ioc tc tf, T < t + F t) ∧
    (t₁ < tc ∧ tc < tf → tc + F tc = T) ∧
    ((∀ t ∈ Ioc t₁ tf, T < t + F t) → tc = t₁) ∧
    ((∀ t ∈ Ico t₁ tf, t + F t < T) → tc = tf)

/-- Susceptible fraction at cumulative removals `w` and level `J`. -/
private noncomputable def xC (f w J : ℝ) : ℝ := Real.exp (J - f * w)

/-- Infected fraction at cumulative removals `w` and level `J`, for initial total `s`. -/
private noncomputable def yC (s f w J : ℝ) : ℝ := s - w - xC f w J

private theorem xC_pos (f w J : ℝ) : 0 < xC f w J := Real.exp_pos _

private theorem xC_shift (f w J d : ℝ) : xC f (w + d) J = xC f w J * Real.exp (-(f * d)) := by
  unfold xC
  rw [← Real.exp_add]
  ring_nf

private theorem yC_strictAnti (s f w : ℝ) : StrictAnti (yC s f w) := fun a b h => by
  unfold yC xC
  have := Real.exp_lt_exp.2 (sub_lt_sub_right h (f * w))
  linarith

private theorem xC_continuous (f : ℝ) : Continuous fun q : ℝ × ℝ => xC f q.1 q.2 := by
  unfold xC
  fun_prop

private theorem yC_continuous (s f : ℝ) : Continuous fun q : ℝ × ℝ => yC s f q.1 q.2 := by
  unfold yC xC
  fun_prop

private theorem yC_shift_le (s f w J d : ℝ) :
    yC s f (w + d) J ≤ yC s f w J + d * (f * xC f w J - 1) := by
  unfold yC
  rw [xC_shift]
  have h := Real.add_one_le_exp (-(f * d))
  have hx := xC_pos f w J
  nlinarith

private theorem yC_shift_lt {f : ℝ} (s w J : ℝ) {d : ℝ} (hf : 0 < f) (hd : d ≠ 0) :
    yC s f (w + d) J < yC s f w J + d * (f * xC f w J - 1) := by
  unfold yC
  rw [xC_shift]
  have h := Real.add_one_lt_exp (neg_ne_zero.2 (mul_ne_zero hf.ne' hd))
  have hx := xC_pos f w J
  nlinarith

private theorem inv_tangent {Y q : ℝ} (hY : 0 < Y) (hq : 0 < Y + q) :
    1 / Y - q / Y ^ 2 ≤ 1 / (Y + q) := by
  rw [div_sub_div _ _ hY.ne' (by positivity), div_le_div_iff₀ (by positivity) hq]
  nlinarith [mul_nonneg hY.le (sq_nonneg q)]

/-- The reciprocal of the infected fraction is convex in `w`: tangent inequality. -/
private theorem inv_yC_tangent {s f w J d : ℝ} (h0 : 0 < yC s f w J)
    (h1 : 0 < yC s f (w + d) J) :
    1 / yC s f w J - d * ((f * xC f w J - 1) / yC s f w J ^ 2) ≤ 1 / yC s f (w + d) J := by
  have h := yC_shift_le s f w J d
  calc _ = 1 / yC s f w J - d * (f * xC f w J - 1) / yC s f w J ^ 2 := by ring
    _ ≤ _ := inv_tangent h0 (h1.trans_le h)
    _ ≤ _ := one_div_le_one_div_of_le h1 h

private theorem inv_yC_tangent_lt {s f w J d : ℝ} (hf : 0 < f) (hd : d ≠ 0)
    (h0 : 0 < yC s f w J) (h1 : 0 < yC s f (w + d) J) :
    1 / yC s f w J - d * ((f * xC f w J - 1) / yC s f w J ^ 2) < 1 / yC s f (w + d) J := by
  have h := yC_shift_lt s w J hf hd
  calc _ = 1 / yC s f w J - d * (f * xC f w J - 1) / yC s f w J ^ 2 := by ring
    _ ≤ _ := inv_tangent h0 (h1.trans h)
    _ < _ := one_div_lt_one_div_of_lt h1 h

/-- The multiplier density as a function of the susceptible fraction. -/
private noncomputable def lagr (S l x : ℝ) : ℝ :=
  1 / (S * (S - x)) + (Real.log x - Real.log (S - x)) / S ^ 2 - l / (S - x)

private theorem lagr_hasDerivAt {S l x : ℝ} (hx : 0 < x) (hxS : x < S) :
    HasDerivAt (lagr S l) ((1 / x - l) / (S - x) ^ 2) x := by
  have hS : 0 < S := hx.trans hxS
  have h1 : HasDerivAt (fun x => S - x) (-1) x := by
    simpa using (hasDerivAt_id' x).const_sub S
  have hne : S - x ≠ 0 := (sub_pos.2 hxS).ne'
  have h2 := (h1.const_mul S).inv (mul_ne_zero hS.ne' hne)
  have h3 := ((Real.hasDerivAt_log hx.ne').sub (h1.log hne)).div_const (S ^ 2)
  have h4 := (h1.inv hne).const_mul l
  have h5 := (h2.add h3).sub h4
  refine (h5.congr_of_eventuallyEq ?_).congr_deriv ?_
  · refine Eventually.of_forall fun z => ?_
    simp [lagr, div_eq_mul_inv]
  · field_simp
    ring

private theorem lagr_strictMono {S l a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < S)
    (hl : l * b ≤ 1) : lagr S l a < lagr S l b := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) (fun z hz => (lagr_hasDerivAt
    (ha.trans_le hz.1) (hz.2.trans_lt hb)).continuousAt.continuousWithinAt) (fun z hz => ?_)
    ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  rw [interior_Icc] at hz
  have hz0 : 0 < z := ha.trans hz.1
  rw [(lagr_hasDerivAt hz0 (hz.2.trans hb)).deriv]
  have hzS : 0 < S - z := sub_pos.2 (hz.2.trans hb)
  refine div_pos (sub_pos.2 ?_) (by positivity)
  rw [lt_div_iff₀ hz0]
  rcases le_or_gt l 0 with h | h
  · nlinarith
  · nlinarith [mul_lt_mul_of_pos_left hz.2 h]

private theorem lagr_strictAnti {S l a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < S)
    (hl : 1 ≤ l * a) : lagr S l b < lagr S l a := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b) (fun z hz => (lagr_hasDerivAt
    (ha.trans_le hz.1) (hz.2.trans_lt hb)).continuousAt.continuousWithinAt) (fun z hz => ?_)
    ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  rw [interior_Icc] at hz
  have hz0 : 0 < z := ha.trans hz.1
  rw [(lagr_hasDerivAt hz0 (hz.2.trans hb)).deriv]
  have hzS : 0 < S - z := sub_pos.2 (hz.2.trans hb)
  have hl0 : 0 < l := by
    by_contra h
    nlinarith
  refine div_neg_of_neg_of_pos (sub_neg.2 ?_) (by positivity)
  rw [div_lt_iff₀ hz0]
  nlinarith [mul_lt_mul_of_pos_left hz.1 hl0]

/-! ### Absolutely continuous helpers -/

private theorem ftc_ae {F F' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hd : ∀ᵐ t, t ∈ Ioo a b → HasDerivAt F (F' t) t) :
    ∫ t in a..b, F' t = F b - F a := by
  rw [← hF.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  have hb : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hd, hb] with t h h' ht
  rw [uIoc_of_le hab] at ht
  exact (h ⟨ht.1, lt_of_le_of_ne ht.2 h'⟩).deriv.symm

private theorem ac_log {F : ℝ → ℝ} {a b : ℝ} (hF : AbsolutelyContinuousOnInterval F a b)
    (hpos : ∀ t ∈ uIcc a b, 0 < F t) :
    AbsolutelyContinuousOnInterval (fun t => Real.log (F t)) a b := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_uIcc.exists_isMinOn (nonempty_uIcc (a := a) (b := b))
    hF.continuousOn
  obtain ⟨t₁, ht₁, hmax⟩ := isCompact_uIcc.exists_isMaxOn (nonempty_uIcc (a := a) (b := b))
    hF.continuousOn
  have h0 := hpos t₀ ht₀
  obtain ⟨K, hK⟩ := ContDiffOn.exists_lipschitzOnWith (n := 1) (f := Real.log)
    (s := Icc (F t₀) (F t₁))
    (fun z hz => (Real.contDiffAt_log.2 (h0.trans_le hz.1).ne').contDiffWithinAt) one_ne_zero
    (convex_Icc _ _) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval (fun t ht => ⟨hmin ht, hmax ht⟩) hF

private theorem ac_inv {F : ℝ → ℝ} {a b : ℝ} (hF : AbsolutelyContinuousOnInterval F a b)
    (hpos : ∀ t ∈ uIcc a b, 0 < F t) :
    AbsolutelyContinuousOnInterval (fun t => (F t)⁻¹) a b := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_uIcc.exists_isMinOn (nonempty_uIcc (a := a) (b := b))
    hF.continuousOn
  obtain ⟨t₁, ht₁, hmax⟩ := isCompact_uIcc.exists_isMaxOn (nonempty_uIcc (a := a) (b := b))
    hF.continuousOn
  have h0 := hpos t₀ ht₀
  obtain ⟨K, hK⟩ := ContDiffOn.exists_lipschitzOnWith (n := 1) (f := fun z : ℝ => z⁻¹)
    (s := Icc (F t₀) (F t₁))
    (fun z hz => (contDiffAt_inv ℝ (h0.trans_le hz.1).ne').contDiffWithinAt) one_ne_zero
    (convex_Icc _ _) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval (fun t ht => ⟨hmin ht, hmax ht⟩) hF

private theorem ac_primitive {F g : ℝ → ℝ} {c T : ℝ} (hT : 0 ≤ T)
    (hg : IntervalIntegrable g volume 0 T)
    (h : ∀ t ∈ Icc 0 T, F t = c + ∫ r in (0 : ℝ)..t, g r) :
    AbsolutelyContinuousOnInterval F 0 T ∧
      ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt F (g t) t := by
  have hI : uIcc (0 : ℝ) T = Icc 0 T := uIcc_of_le hT
  constructor
  · have h1 := (contDiffOn_const (c := c) (s := uIcc (0 : ℝ) T)
      |>.absolutelyContinuousOnInterval).add
      (hg.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc)
    exact h1.congr fun t ht => (h t (hI ▸ ht)).symm
  · filter_upwards [hg.ae_hasDerivAt_integral] with t ht htI
    refine ((ht (hI ▸ Ioo_subset_Icc_self htI) 0 left_mem_uIcc).const_add c).congr_of_eventuallyEq
      ?_
    filter_upwards [Ioo_mem_nhds htI.1 htI.2] with r hr using h r (Ioo_subset_Icc_self hr)

/-! ### Runs along a curve -/

/-- `w` runs along the curve `J = D w`: `w' = γ y`. -/
private structure Run (γ s f T : ℝ) (D w : ℝ → ℝ) : Prop where
  zero : w 0 = 0
  cont : ContinuousOn w (Icc 0 T)
  deriv : ∀ t ∈ Ioo 0 T, HasDerivAt w (γ * yC s f (w t) (D (w t))) t
  pos : ∀ t ∈ Icc 0 T, 0 < yC s f (w t) (D (w t))

private theorem exists_run {γ s f T : ℝ} {D : ℝ → ℝ} (hγ : 0 < γ) (hT : 0 < T)
    (hD : Continuous D) (hlip : ∀ a b, a ≤ b → D b - D a ≤ f * (b - a))
    (hs : 0 < s) (h0 : 0 < yC s f 0 (D 0)) :
    ∃ w : ℝ → ℝ, Continuous w ∧ StrictMono w ∧ Run γ s f T D w := by
  set y₀ := yC s f 0 (D 0) with hy₀
  set δ := y₀ * Real.exp (-(γ * T)) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hy₀s : y₀ ≤ s := by
    have := xC_pos f 0 (D 0)
    simp only [hy₀, yC]
    linarith
  have hexp1 : Real.exp (-(γ * T)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hδy : δ < y₀ := by
    have hh : 0 < y₀ := h0
    simp only [hδ]
    nlinarith
  set k : ℝ → ℝ := fun w => max (yC s f (max w 0) (D (max w 0))) δ with hk
  have hkc : Continuous k := by
    have h1 : Continuous fun w : ℝ => (max w 0, D (max w 0)) := by fun_prop
    exact ((yC_continuous s f).comp h1).max continuous_const
  have hkpos : ∀ w, 0 < k w := fun w => hδ0.trans_le (le_max_right _ _)
  have hkle : ∀ w, k w ≤ s := fun w => by
    refine max_le ?_ (hδy.le.trans hy₀s)
    have := xC_pos f (max w 0) (D (max w 0))
    have h2 : 0 ≤ max w 0 := le_max_right _ _
    simp only [yC]
    linarith
  have hk0 : k 0 = y₀ := by
    simp only [hk, max_self]
    exact max_eq_left hδy.le
  -- `k` decreases with slope at most one
  have hkslope : ∀ a b, a ≤ b → k a - (b - a) ≤ k b := fun a b hab => by
    have hmab : max a 0 ≤ max b 0 := max_le_max_right 0 hab
    have hmd : max b 0 - max a 0 ≤ b - a := by
      rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
        simp [ha, hb] <;> linarith
    have hx : xC f (max b 0) (D (max b 0)) ≤ xC f (max a 0) (D (max a 0)) := by
      refine Real.exp_le_exp.2 ?_
      have := hlip _ _ hmab
      linarith
    have hy : yC s f (max a 0) (D (max a 0)) - (b - a) ≤ yC s f (max b 0) (D (max b 0)) := by
      simp only [yC]
      linarith
    simp only [hk]
    rcases max_cases (yC s f (max a 0) (D (max a 0))) δ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    · exact hy.trans (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
  set g : ℝ → ℝ := fun w => (γ * k w)⁻¹ with hg
  have hgc : Continuous g := (continuous_const.mul hkc).inv₀ fun w => (mul_pos hγ (hkpos w)).ne'
  have hgpos : ∀ w, 0 < g w := fun w => inv_pos.2 (mul_pos hγ (hkpos w))
  set θ : ℝ → ℝ := fun w => ∫ r in (0 : ℝ)..w, g r with hθ
  have hθd : ∀ w, HasDerivAt θ (g w) w := fun w => (hgc.integral_hasStrictDerivAt 0 w).hasDerivAt
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun w => (hθd w).continuousAt
  have hθm : StrictMono θ := strictMono_of_deriv_pos fun w => by
    rw [(hθd w).deriv]
    exact hgpos w
  set c := (γ * s)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hθslope : Monotone fun w => θ w - c * w := by
    have hd : ∀ w, HasDerivAt (fun w => θ w - c * w) (g w - c * 1) w := fun w =>
      (hθd w).sub ((hasDerivAt_id' w).const_mul c)
    refine monotone_of_deriv_nonneg (fun w => (hd w).differentiableAt) fun w => ?_
    rw [(hd w).deriv]
    have : c ≤ g w := inv_anti₀ (mul_pos hγ (hkpos w)) (mul_le_mul_of_nonneg_left (hkle w) hγ.le)
    linarith
  have hθ0 : θ 0 = 0 := intervalIntegral.integral_same
  have hsurj : Function.Surjective θ := by
    refine hθc.surjective ?_ ?_
    · refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hc0)
      filter_upwards [eventually_ge_atTop 0] with w hw
      have := hθslope hw
      simp only [hθ0, mul_zero, sub_zero, id] at this ⊢
      linarith
    · refine tendsto_atBot_mono' atBot ?_ (tendsto_id.const_mul_atBot hc0)
      filter_upwards [eventually_le_atBot 0] with w hw
      have := hθslope hw
      simp only [hθ0, mul_zero, sub_zero, id] at this ⊢
      linarith
  set e := hθm.orderIsoOfSurjective θ hsurj with he
  set w : ℝ → ℝ := fun t => e.symm t with hw
  have hθw : ∀ t, θ (w t) = t := fun t => hθm.orderIsoOfSurjective_self_symm_apply _ hsurj t
  have hwc : Continuous w := e.symm.continuous
  have hwm : StrictMono w := e.symm.strictMono
  have hw0 : w 0 = 0 := hθm.injective (by rw [hθw, hθ0])
  have hwd : ∀ t, HasDerivAt w (γ * k (w t)) t := fun t => by
    have := HasDerivAt.of_local_left_inverse hwc.continuousAt (hθd (w t)) (hgpos _).ne'
      (Eventually.of_forall hθw)
    simpa [hg] using this
  -- the truncation is inactive on `[0, T]`
  have hkey : ∀ t ∈ Icc 0 T, δ < k (w t) := fun t ht => by
    have hmono : MonotoneOn (fun r => (k (w t) + w t - w r) * Real.exp (γ * r)) (Icc 0 t) := by
      have hd : ∀ r, HasDerivAt (fun r => (k (w t) + w t - w r) * Real.exp (γ * r))
          (-(γ * k (w r)) * Real.exp (γ * r) +
            (k (w t) + w t - w r) * (Real.exp (γ * r) * γ)) r := fun r => by
        have h1 := (hwd r).const_sub (k (w t) + w t)
        have h2 : HasDerivAt (fun r => Real.exp (γ * r)) (Real.exp (γ * r) * γ) r := by
          simpa using ((hasDerivAt_id' r).const_mul γ).exp
        exact h1.mul h2
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun r _ => (hd r).continuousAt.continuousWithinAt)
        (fun r _ => (hd r).differentiableAt.differentiableWithinAt) fun r hr => ?_
      rw [interior_Icc] at hr
      rw [(hd r).deriv]
      have h1 := hkslope (w r) (w t) (hwm.monotone hr.2.le)
      have h2 : 0 ≤ γ * Real.exp (γ * r) * (k (w t) + w t - w r - k (w r)) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have h1 := hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    simp only [hw0, sub_zero, mul_zero, Real.exp_zero, mul_one, add_sub_cancel_right] at h1
    have h2 : y₀ ≤ k (w t) + w t := by
      have := hkslope 0 (w t) (by rw [← hw0]; exact hwm.monotone ht.1)
      rw [hk0] at this
      linarith
    have h3 : Real.exp (γ * t) ≤ Real.exp (γ * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hγ.le)
    have h4 : y₀ ≤ k (w t) * Real.exp (γ * T) :=
      (h2.trans h1).trans (mul_le_mul_of_nonneg_left h3 (hkpos _).le)
    have h5 : Real.exp (-(γ * T)) * Real.exp (γ * T) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h6 : y₀ * Real.exp (-(γ * T)) ≤ k (w t) := by
      calc _ ≤ k (w t) * Real.exp (γ * T) * Real.exp (-(γ * T)) :=
            mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
        _ = k (w t) := by rw [mul_assoc, mul_comm (Real.exp (γ * T)), h5, mul_one]
    have h7 : 0 < y₀ * Real.exp (-(γ * T)) := by positivity
    simp only [hδ]
    linarith
  have hkeq : ∀ t ∈ Icc 0 T, k (w t) = yC s f (w t) (D (w t)) := fun t ht => by
    have h1 : 0 ≤ w t := by
      rw [← hw0]
      exact hwm.monotone ht.1
    have h2 := hkey t ht
    simp only [hk, max_eq_left h1] at h2 ⊢
    rcases max_cases (yC s f (w t) (D (w t))) δ with ⟨h3, -⟩ | ⟨h3, -⟩
    · exact h3
    · exact absurd h2 (by rw [h3]; exact lt_irrefl _)
  exact ⟨w, hwc, hwm, hw0, hwc.continuousOn,
    fun t ht => hkeq t (Ioo_subset_Icc_self ht) ▸ hwd t,
    fun t ht => hkeq t ht ▸ hkpos _⟩

namespace Run

variable {γ s f T : ℝ} {D w : ℝ → ℝ}

private theorem strictMonoOn (h : Run γ s f T D w) (hγ : 0 < γ) :
    StrictMonoOn w (Icc 0 T) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 T) h.cont fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(h.deriv t ht).deriv]
  exact mul_pos hγ (h.pos t (Ioo_subset_Icc_self ht))

private theorem nonneg (h : Run γ s f T D w) (hγ : 0 < γ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ w t := by
  rw [← h.zero]
  exact (h.strictMonoOn hγ).monotoneOn ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1

private theorem exists_time (h : Run γ s f T D w) (hT : 0 ≤ T) {v : ℝ}
    (hv : v ∈ Icc 0 (w T)) : ∃ t ∈ Icc 0 T, w t = v := by
  have := intermediate_value_Icc hT h.cont
  rw [h.zero] at this
  exact this hv

private theorem pos_curve (h : Run γ s f T D w) (hT : 0 ≤ T) {v : ℝ}
    (hv : v ∈ Icc 0 (w T)) : 0 < yC s f v (D v) := by
  obtain ⟨t, ht, rfl⟩ := h.exists_time hT hv
  exact h.pos t ht

private theorem continuousOn_yC (h : Run γ s f T D w) (hD : Continuous D) :
    ContinuousOn (fun t => yC s f (w t) (D (w t))) (Icc 0 T) :=
  (yC_continuous s f).comp_continuousOn (h.cont.prodMk (hD.comp_continuousOn h.cont))

/-- Change of variables along a run, for integrands of the form `G (w) y`. -/
private theorem integral_comp (h : Run γ s f T D w) (hγ : 0 < γ) (hD : Continuous D)
    {G : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hG : ContinuousOn G (Icc (w a) (w b))) :
    ∫ t in a..b, G (w t) * (γ * yC s f (w t) (D (w t))) = ∫ v in w a..w b, G v := by
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  refine intervalIntegral.integral_comp_mul_deriv'' (f := w) (g := G)
    (hu ▸ h.cont.mono hsub) (fun t ht => ?_) (hu ▸ ?_) ?_
  · rw [min_eq_left hab, max_eq_right hab] at ht
    exact (h.deriv t ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩).hasDerivWithinAt
  · exact continuousOn_const.mul ((h.continuousOn_yC hD).mono hsub)
  · refine hG.mono ?_
    rw [hu]
    rintro _ ⟨t, ht, rfl⟩
    have hm := (h.strictMonoOn hγ).monotoneOn
    exact ⟨hm (hsub ⟨le_rfl, hab⟩) (hsub ht) ht.1, hm (hsub ht) (hsub ⟨hab, le_rfl⟩) ht.2⟩

private theorem continuousOn_inv (h : Run γ s f T D w) (hT : 0 ≤ T) (hD : Continuous D) :
    ContinuousOn (fun v => 1 / yC s f v (D v)) (Icc 0 (w T)) := by
  have h1 : Continuous fun v => yC s f v (D v) :=
    (yC_continuous s f).comp (continuous_id.prodMk hD)
  exact continuousOn_const.div h1.continuousOn fun v hv => (h.pos_curve hT hv).ne'

/-- The time functional. -/
private theorem time_eq (h : Run γ s f T D w) (hγ : 0 < γ) (hD : Continuous D) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ∫ v in w a..w b, 1 / yC s f v (D v) = γ * (b - a) := by
  have hT : 0 ≤ T := ha.trans (hab.trans hb)
  have hsub : Icc (w a) (w b) ⊆ Icc 0 (w T) :=
    Icc_subset_Icc (h.nonneg hγ ⟨ha, hab.trans hb⟩)
      ((h.strictMonoOn hγ).monotoneOn ⟨ha.trans hab, hb⟩ ⟨hT, le_rfl⟩ hb)
  rw [← h.integral_comp hγ hD ha hab hb ((h.continuousOn_inv hT hD).mono hsub)]
  have : ∀ t ∈ uIcc a b, 1 / yC s f (w t) (D (w t)) * (γ * yC s f (w t) (D (w t))) = γ := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have := h.pos t ⟨ha.trans ht.1, ht.2.trans hb⟩
    field_simp
  rw [intervalIntegral.integral_congr this, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- A curve point whose time functional is at most `γ T` is reached by the run. -/
private theorem le_of_time_le (h : Run γ s f T D w) (hγ : 0 < γ) (hT : 0 ≤ T)
    (hD : Continuous D) {q : ℝ} (hpos : ∀ v ∈ Icc 0 q, 0 < yC s f v (D v))
    (hq : ∫ v in (0 : ℝ)..q, 1 / yC s f v (D v) ≤ γ * T) : q ≤ w T := by
  by_contra hlt
  push Not at hlt
  have h0 : 0 ≤ w T := h.nonneg hγ ⟨hT, le_rfl⟩
  have h1 := h.time_eq hγ hD le_rfl hT le_rfl
  rw [h.zero, sub_zero] at h1
  have h2 : Continuous fun v => yC s f v (D v) :=
    (yC_continuous s f).comp (continuous_id.prodMk hD)
  have hc : ContinuousOn (fun v => 1 / yC s f v (D v)) (Icc 0 q) :=
    continuousOn_const.div h2.continuousOn fun v hv => (hpos v hv).ne'
  have hi : ∀ a b, 0 ≤ a → a ≤ b → b ≤ q →
      IntervalIntegrable (fun v => 1 / yC s f v (D v)) volume a b := fun a b ha hab hb =>
    (hc.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (w T) le_rfl h0 hlt.le)
    (hi (w T) q h0 hlt.le le_rfl), h1] at hq
  have h3 : 0 < ∫ v in w T..q, 1 / yC s f v (D v) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hi _ _ h0 hlt.le le_rfl)
      (fun v hv => one_div_pos.2 (hpos v ⟨h0.trans hv.1.le, hv.2.le⟩)) hlt
  linarith

/-- Two runs along curves that agree up to `w t` agree at time `t`. -/
private theorem eq_of_eqOn {D' w' : ℝ → ℝ} (h : Run γ s f T D w) (h' : Run γ s f T D' w')
    (hγ : 0 < γ) (hD : Continuous D) (hD' : Continuous D') {t : ℝ} (ht : t ∈ Icc 0 T)
    (heq : ∀ v ∈ Icc 0 (w t), D v = D' v) : w t = w' t := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h1 := h.time_eq hγ hD le_rfl ht.1 ht.2
  have h2 := h'.time_eq hγ hD' le_rfl ht.1 ht.2
  rw [h.zero] at h1
  rw [h'.zero] at h2
  have h0 := h.nonneg hγ ht
  have h0' := h'.nonneg hγ ht
  have e1 : ∫ v in (0 : ℝ)..w t, 1 / yC s f v (D v) = ∫ v in (0 : ℝ)..w t, 1 / yC s f v (D' v) :=
    intervalIntegral.integral_congr fun v hv => by
      rw [uIcc_of_le h0] at hv
      simp only [heq v hv]
  rw [e1] at h1
  have hc' : Continuous fun v => yC s f v (D' v) :=
    (yC_continuous s f).comp (continuous_id.prodMk hD')
  have hpos : ∀ v ∈ Icc 0 (max (w t) (w' t)), 0 < yC s f v (D' v) := fun v hv => by
    rcases le_total v (w t) with hle | hle
    · rw [← heq v ⟨hv.1, hle⟩]
      exact h.pos_curve hT ⟨hv.1, hle.trans
        ((h.strictMonoOn hγ).monotoneOn ht ⟨hT, le_rfl⟩ ht.2)⟩
    · rcases le_total v (w' t) with hle' | hle'
      · exact h'.pos_curve hT ⟨hv.1, hle'.trans
          ((h'.strictMonoOn hγ).monotoneOn ht ⟨hT, le_rfl⟩ ht.2)⟩
      · rcases le_max_iff.1 hv.2 with h3 | h3
        · rw [le_antisymm h3 hle, ← heq _ ⟨h0, le_rfl⟩]
          exact h.pos t ht
        · rw [le_antisymm h3 hle']
          exact h'.pos t ht
  have hc : ContinuousOn (fun v => 1 / yC s f v (D' v)) (Icc 0 (max (w t) (w' t))) :=
    continuousOn_const.div hc'.continuousOn fun v hv => (hpos v hv).ne'
  have key : ∀ a b, 0 ≤ a → a < b → b ≤ max (w t) (w' t) →
      ∫ v in (0 : ℝ)..a, 1 / yC s f v (D' v) < ∫ v in (0 : ℝ)..b, 1 / yC s f v (D' v) := by
    intro a b ha hab hb
    have hi : ∀ c d, 0 ≤ c → c ≤ d → d ≤ b →
        IntervalIntegrable (fun v => 1 / yC s f v (D' v)) volume c d := fun c d hc0 hcd hd =>
      (hc.mono (by rw [uIcc_of_le hcd]; exact Icc_subset_Icc hc0 (hd.trans hb))).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a le_rfl ha hab.le)
      (hi a b ha hab.le le_rfl)]
    have := intervalIntegral.intervalIntegral_pos_of_pos_on (hi a b ha hab.le le_rfl)
      (fun v hv => one_div_pos.2 (hpos v ⟨ha.trans hv.1.le, hv.2.le.trans hb⟩)) hab
    linarith
  rcases lt_trichotomy (w t) (w' t) with hlt | heq' | hlt
  · have := key _ _ h0 hlt (le_max_right _ _)
    linarith
  · exact heq'
  · have := key _ _ h0' hlt (le_max_left _ _)
    linarith

end Run

/-! ### Admissible trajectories in the coordinates `(w, J)` -/

/-- Cumulative removals `w = x₀ + y₀ - x - y`. -/
private noncomputable def wOf (p : Parameters) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  p.x₀ + p.y₀ - x t - y t

/-- Level `J = log x + σf w`. -/
private noncomputable def jOf (p : Parameters) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.log (x t) + p.σf * wOf p x y t

private theorem xC_wOf (p : Parameters) {x y : ℝ → ℝ} {t : ℝ} (hx : 0 < x t) :
    xC p.σf (wOf p x y t) (jOf p x y t) = x t := by
  unfold xC jOf
  rw [add_sub_cancel_right, Real.exp_log hx]

private theorem yC_wOf (p : Parameters) {x y : ℝ → ℝ} {t : ℝ} (hx : 0 < x t) :
    yC (p.x₀ + p.y₀) p.σf (wOf p x y t) (jOf p x y t) = y t := by
  unfold yC
  rw [xC_wOf p hx]
  unfold wOf
  ring

/-- Time density of the budget after integration by parts. -/
private noncomputable def dens (x y : ℝ) : ℝ :=
  1 / (x + y) + (Real.log x - Real.log y) * y / (x + y) ^ 2

/-- Boundary term of the budget after integration by parts. -/
private noncomputable def bdry (x y : ℝ) : ℝ := (Real.log x - Real.log y) / (x + y)

private structure Facts (p : Parameters) (σ x y : ℝ → ℝ) : Prop where
  zero : wOf p x y 0 = 0
  init : jOf p x y 0 = Real.log p.x₀
  cont : ContinuousOn (wOf p x y) (Icc 0 p.T)
  contJ : ContinuousOn (jOf p x y) (Icc 0 p.T)
  deriv : ∀ t ∈ Ioo 0 p.T, HasDerivAt (wOf p x y) (p.γ * y t) t
  slope : ∀ a b, 0 ≤ a → a ≤ b → b ≤ p.T → 0 ≤ jOf p x y b - jOf p x y a ∧
    jOf p x y b - jOf p x y a ≤ (p.σf - p.σs) * (wOf p x y b - wOf p x y a)
  derivJ : ∀ᵐ t, t ∈ Ioo 0 p.T → HasDerivAt (jOf p x y) (p.γ * (p.σf - σ t) * y t) t
  budget : ∫ t in (0 : ℝ)..p.T, σ t = (∫ t in (0 : ℝ)..p.T, dens (x t) (y t)) -
    (bdry (x p.T) (y p.T) - bdry (x 0) (y 0)) / p.γ

private theorem facts_of_trajectory {p : Parameters} (hγ : 0 < p.γ) (hT : 0 < p.T)
    {σ x y : ℝ → ℝ} (hσ : IntervalIntegrable σ volume 0 p.T)
    (hb : ∀ᵐ t ∂volume.restrict (Icc 0 p.T), p.σs ≤ σ t ∧ σ t ≤ p.σf)
    (hc : ControlledTrajectory p σ x y) (hpos : ∀ t ∈ Icc 0 p.T, 0 < x t ∧ 0 < y t) :
    Facts p σ x y := by
  obtain ⟨hxc, hyc, hi1, hi2, heq⟩ := hc
  have hI : uIcc (0 : ℝ) p.T = Icc 0 p.T := uIcc_of_le hT.le
  have h0T : (0 : ℝ) ∈ Icc 0 p.T := ⟨le_rfl, hT.le⟩
  have hx0 : x 0 = p.x₀ := by simpa using (heq 0 h0T).1
  have hy0 : y 0 = p.y₀ := by simpa using (heq 0 h0T).2
  obtain ⟨hxac, hxd⟩ := ac_primitive hT.le hi1 fun t ht => (heq t ht).1
  obtain ⟨hyac, hyd⟩ := ac_primitive hT.le hi2 fun t ht => (heq t ht).2
  have hyi : IntervalIntegrable (fun t => p.γ * y t) volume 0 p.T :=
    (continuousOn_const.mul (hI ▸ hyc)).intervalIntegrable
  -- `w` is a primitive of `γ y`
  have hw : ∀ t ∈ Icc 0 p.T, wOf p x y t = 0 + ∫ r in (0 : ℝ)..t, p.γ * y r := fun t ht => by
    have hsub : uIcc 0 t ⊆ uIcc 0 p.T := by
      rw [hI, uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl ht.2
    have e : ∫ r in (0 : ℝ)..t, p.γ * y r = -((∫ r in (0 : ℝ)..t, -p.γ * σ r * x r * y r) +
        ∫ r in (0 : ℝ)..t, p.γ * σ r * x r * y r - p.γ * y r) := by
      rw [← intervalIntegral.integral_add (hi1.mono_set hsub) (hi2.mono_set hsub),
        ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun r _ => by ring
    rw [e, wOf, (heq t ht).1, (heq t ht).2]
    ring
  obtain ⟨hwac, -⟩ := ac_primitive hT.le hyi hw
  have hwd : ∀ t ∈ Ioo 0 p.T, HasDerivAt (wOf p x y) (p.γ * y t) t := fun t ht => by
    have hct : ContinuousAt (fun t => p.γ * y t) t :=
      continuousAt_const.mul (hyc.continuousAt (Icc_mem_nhds ht.1 ht.2))
    have hsm : StronglyMeasurableAtFilter (fun t => p.γ * y t) (𝓝 t) :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (continuousOn_const.mul (hyc.mono Ioo_subset_Icc_self)) t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 p.T := by
      rw [hI, uIcc_of_le ht.1.le]
      exact Icc_subset_Icc le_rfl ht.2.le
    refine ((intervalIntegral.integral_hasDerivAt_right (hyi.mono_set hsub) hsm hct).const_add
      0).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr using hw r (Ioo_subset_Icc_self hr)
  have hxpos : ∀ t ∈ uIcc 0 p.T, 0 < x t := fun t ht => (hpos t (hI ▸ ht)).1
  have hypos : ∀ t ∈ uIcc 0 p.T, 0 < y t := fun t ht => (hpos t (hI ▸ ht)).2
  have hlx := ac_log hxac hxpos
  have hly := ac_log hyac hypos
  have hJac : AbsolutelyContinuousOnInterval (jOf p x y) 0 p.T :=
    hlx.add (hwac.const_mul p.σf)
  have hJd : ∀ᵐ t, t ∈ Ioo 0 p.T → HasDerivAt (jOf p x y) (p.γ * (p.σf - σ t) * y t) t := by
    filter_upwards [hxd] with t htx ht
    have hx := (hpos t (Ioo_subset_Icc_self ht)).1
    refine (((htx ht).log hx.ne').add ((hwd t ht).const_mul p.σf)).congr_deriv ?_
    field_simp
    ring
  have hb' : ∀ᵐ t, t ∈ Icc 0 p.T → p.σs ≤ σ t ∧ σ t ≤ p.σf :=
    (ae_restrict_iff' measurableSet_Icc).1 hb
  have hJi : IntervalIntegrable (fun t => p.γ * (p.σf - σ t) * y t) volume 0 p.T :=
    ((intervalIntegrable_const.sub hσ).const_mul p.γ).mul_continuousOn (hI ▸ hyc)
  refine ⟨?_, ?_, fun t ht => ?_, ?_, hwd, fun a b ha hab hbT => ?_, hJd, ?_⟩
  · simp [wOf, hx0, hy0]
  · simp [jOf, wOf, hx0, hy0]
  · exact ((continuousWithinAt_const.sub (hxc t ht)).sub (hyc t ht))
  · exact hI ▸ hJac.continuousOn
  · have hsub : uIcc a b ⊆ uIcc 0 p.T := by
      rw [hI, uIcc_of_le hab]
      exact Icc_subset_Icc ha hbT
    have hsub' : Ioo a b ⊆ Ioo 0 p.T := Ioo_subset_Ioo ha hbT
    have e1 := ftc_ae hab (hJac.mono hsub) (hJd.mono fun t h ht => h (hsub' ht))
    have e2 := ftc_ae hab (hwac.mono hsub) (Eventually.of_forall fun t ht => hwd t (hsub' ht))
    rw [← e1, ← e2, ← intervalIntegral.integral_const_mul]
    constructor
    · refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hb'] with t ht hts
      have hts' : t ∈ Icc 0 p.T := Icc_subset_Icc ha hbT hts
      have := (hpos t hts').2
      have := (ht hts').2
      exact mul_nonneg (mul_nonneg hγ.le (by linarith)) (by linarith)
    · refine intervalIntegral.integral_mono_ae_restrict hab (hJi.mono_set hsub)
        ((hyi.mono_set hsub).const_mul _) ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hb'] with t ht hts
      have hts' : t ∈ Icc 0 p.T := Icc_subset_Icc ha hbT hts
      have h1 := (hpos t hts').2
      have h2 := (ht hts').1
      have : 0 ≤ p.γ * y t * (σ t - p.σs) := by
        have : 0 ≤ σ t - p.σs := by linarith
        positivity
      linarith
  · have hsum : AbsolutelyContinuousOnInterval (fun t => (x t + y t)⁻¹) 0 p.T :=
      ac_inv (hxac.add hyac) fun t ht => add_pos (hxpos t ht) (hypos t ht)
    have hQ : AbsolutelyContinuousOnInterval (fun t => bdry (x t) (y t)) 0 p.T :=
      ((hlx.sub hly).mul hsum).congr fun t _ => by simp [bdry, div_eq_mul_inv]
    have hQd : ∀ᵐ t, t ∈ Ioo 0 p.T → HasDerivAt (fun t => bdry (x t) (y t))
        (p.γ * (dens (x t) (y t) - σ t)) t := by
      filter_upwards [hxd, hyd] with t htx hty ht
      have hx := (hpos t (Ioo_subset_Icc_self ht)).1
      have hy := (hpos t (Ioo_subset_Icc_self ht)).2
      refine ((((htx ht).log hx.ne').sub ((hty ht).log hy.ne')).div ((htx ht).add (hty ht))
        (add_pos hx hy).ne').congr_deriv ?_
      have hxy : x t + y t ≠ 0 := (add_pos hx hy).ne'
      simp only [dens, Pi.add_apply, Pi.sub_apply]
      field_simp
      ring
    have e := ftc_ae hT.le hQ hQd
    have hdc : IntervalIntegrable (fun t => dens (x t) (y t)) volume 0 p.T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [hI]
      have hlxc : ContinuousOn (fun t => Real.log (x t)) (Icc 0 p.T) :=
        hxc.log fun t ht => (hpos t ht).1.ne'
      have hlyc : ContinuousOn (fun t => Real.log (y t)) (Icc 0 p.T) :=
        hyc.log fun t ht => (hpos t ht).2.ne'
      have hne : ∀ t ∈ Icc 0 p.T, x t + y t ≠ 0 := fun t ht =>
        (add_pos (hpos t ht).1 (hpos t ht).2).ne'
      exact (continuousOn_const.div (hxc.add hyc) hne).add
        (((hlxc.sub hlyc).mul hyc).div ((hxc.add hyc).pow 2) fun t ht => pow_ne_zero 2 (hne t ht))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hdc hσ] at e
    rw [← e]
    field_simp
    ring

/-! ### Switching curves -/

/-- Follow `E` until `u`, climb at rate `δ` until `v`, then stay level. -/
private noncomputable def crv (E : ℝ → ℝ) (δ u v w : ℝ) : ℝ :=
  E (min w u) + δ * (max u (min w v) - u)

/-- The slope of `crv E δ u v`, where `e` is the slope of `E`. -/
private noncomputable def rate (e : ℝ → ℝ) (δ u v w : ℝ) : ℝ :=
  if w ≤ u then e w else if w ≤ v then δ else 0

private theorem crv_of_le {E : ℝ → ℝ} {δ u v w : ℝ} (hw : w ≤ u) :
    crv E δ u v w = E w := by
  unfold crv
  rw [min_eq_left hw, max_eq_left ((min_le_left _ _).trans hw)]
  ring

private theorem crv_of_mem {E : ℝ → ℝ} {δ u v w : ℝ} (hw : u ≤ w) (hw' : w ≤ v) :
    crv E δ u v w = E u + δ * (w - u) := by
  unfold crv
  rw [min_eq_right hw, min_eq_left hw', max_eq_right hw]

private theorem crv_of_ge {E : ℝ → ℝ} {δ u v w : ℝ} (huv : u ≤ v) (hw : v ≤ w) :
    crv E δ u v w = E u + δ * (v - u) := by
  unfold crv
  rw [min_eq_right (huv.trans hw), min_eq_right hw, max_eq_right huv]

/-- A lower barrier `E` for the levels of admissible trajectories, with slope `e` off a
countable set `B`, which lies on the capacity line `y = K` wherever it is not flat. -/
private structure Barrier (p : Parameters) (E e : ℝ → ℝ) (B : Set ℝ) : Prop where
  init : E 0 = Real.log p.x₀
  mono : Monotone E
  lip : ∀ a b, a ≤ b → E b - E a ≤ (p.σf - p.σs) * (b - a)
  countable : B.Countable
  deriv : ∀ w, w ∉ B → HasDerivAt E (e w) w
  meas : Measurable e
  rate_mem : ∀ w, 0 ≤ e w ∧ e w ≤ p.σf - p.σs
  touch : ∀ w, 0 ≤ w → e w ≠ 0 → yC (p.x₀ + p.y₀) p.σf w (E w) = p.K

namespace Barrier

variable {p : Parameters} {E e : ℝ → ℝ} {B : Set ℝ}

private theorem continuous (h : Barrier p E e B) (hσ : p.σs < p.σf) : Continuous E := by
  refine (LipschitzWith.of_dist_le_mul (K := (p.σf - p.σs).toNNReal) fun a b => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by linarith)]
  rcases le_total a b with hab | hab
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (h.mono hab)), abs_sub_comm a,
      abs_of_nonneg (sub_nonneg.2 hab)]
    exact h.lip a b hab
  · rw [abs_of_nonneg (sub_nonneg.2 (h.mono hab)), abs_of_nonneg (sub_nonneg.2 hab)]
    exact h.lip b a hab

private theorem crv_continuous (h : Barrier p E e B) (hσ : p.σs < p.σf) (δ u v : ℝ) :
    Continuous (crv E δ u v) := by
  have := h.continuous hσ
  unfold crv
  fun_prop

private theorem crv_slope (h : Barrier p E e B) (hσ : p.σs < p.σf) {u v : ℝ} (huv : u ≤ v)
    {a b : ℝ} (hab : a ≤ b) :
    0 ≤ crv E (p.σf - p.σs) u v b - crv E (p.σf - p.σs) u v a ∧
      crv E (p.σf - p.σs) u v b - crv E (p.σf - p.σs) u v a ≤ (p.σf - p.σs) * (b - a) := by
  have hδ : 0 < p.σf - p.σs := sub_pos.2 hσ
  have h1 : min a u ≤ min b u := min_le_min_right u hab
  have h2 := h.mono h1
  have h3 := h.lip _ _ h1
  have h4 : max u (min a v) ≤ max u (min b v) := max_le_max_left u (min_le_min_right v hab)
  have h5 : (min b u - min a u) + (max u (min b v) - max u (min a v)) ≤ b - a := by
    rcases le_total a u with ha | ha <;> rcases le_total b u with hb | hb <;>
      rcases le_total a v with ha' | ha' <;> rcases le_total b v with hb' | hb' <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, *] <;> linarith
  unfold crv
  constructor
  · have := mul_le_mul_of_nonneg_left h4 hδ.le
    linarith
  · have := mul_le_mul_of_nonneg_left h5 hδ.le
    linarith

private theorem crv_ge (h : Barrier p E e B) {u v w : ℝ} (huv : u ≤ v)
    (hw : v ≤ w → E w ≤ E u + (p.σf - p.σs) * (v - u)) :
    E w ≤ crv E (p.σf - p.σs) u v w := by
  rcases le_total w u with h1 | h1
  · rw [crv_of_le h1]
  · rcases le_total w v with h2 | h2
    · rw [crv_of_mem h1 h2]
      linarith [h.lip u w h1]
    · rw [crv_of_ge huv h2]
      exact hw h2

private theorem crv_hasDerivAt (h : Barrier p E e B) (δ : ℝ) {u v w : ℝ} (huv : u ≤ v)
    (hw : w ∉ B) (hwu : w ≠ u) (hwv : w ≠ v) :
    HasDerivAt (crv E δ u v) (rate e δ u v w) w := by
  rcases lt_or_gt_of_ne hwu with h1 | h1
  · rw [rate, ite_eq_left h1.le]
    refine (h.deriv w hw).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h1] with z hz using crv_of_le (le_of_lt hz)
  · rcases lt_or_gt_of_ne hwv with h2 | h2
    · rw [rate, ite_eq_right (not_le.2 h1), ite_eq_left h2.le]
      have hd : HasDerivAt (fun z => E u + δ * (z - u)) δ w := by
        simpa using (((hasDerivAt_id' w).sub_const u).const_mul δ).const_add (E u)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds h1 h2] with z hz using crv_of_mem hz.1.le hz.2.le
    · rw [rate, ite_eq_right (not_le.2 h1), ite_eq_right (not_le.2 h2)]
      refine (hasDerivAt_const w (E u + δ * (v - u))).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h2] with z hz using crv_of_ge huv (le_of_lt hz)

private theorem rate_measurable (h : Barrier p E e B) (δ u v : ℝ) :
    Measurable (rate e δ u v) :=
  Measurable.ite measurableSet_Iic h.meas
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)

private theorem rate_bounds (h : Barrier p E e B) (hσ : p.σs < p.σf) (u v w : ℝ) :
    0 ≤ rate e (p.σf - p.σs) u v w ∧ rate e (p.σf - p.σs) u v w ≤ p.σf - p.σs := by
  unfold rate
  have := h.rate_mem w
  split_ifs
  · exact this
  · exact ⟨by linarith, le_rfl⟩
  · exact ⟨le_rfl, by linarith⟩

end Barrier

/-- Everything known about the trajectory that follows a switching curve. -/
private structure CurveRun (p : Parameters) (E e : ℝ → ℝ) (u v : ℝ) (w : ℝ → ℝ) : Prop where
  cont : Continuous w
  strictMono : StrictMono w
  run : Run p.γ (p.x₀ + p.y₀) p.σf p.T (crv E (p.σf - p.σs) u v) w

/-- Control, susceptible and infected fractions along a curve run. -/
private noncomputable def cσ (p : Parameters) (e : ℝ → ℝ) (u v : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  p.σf - rate e (p.σf - p.σs) u v (w t)

private noncomputable def cx (p : Parameters) (E : ℝ → ℝ) (u v : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  xC p.σf (w t) (crv E (p.σf - p.σs) u v (w t))

private noncomputable def cy (p : Parameters) (E : ℝ → ℝ) (u v : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  yC (p.x₀ + p.y₀) p.σf (w t) (crv E (p.σf - p.σs) u v (w t))

/-- Standing assumptions on the parameters. -/
private structure Std (p : Parameters) : Prop where
  hγ : 0 < p.γ
  hσs : 0 ≤ p.σs
  hσ : p.σs < p.σf
  hσs₁ : p.σs < 1
  hT : 0 < p.T
  hτT : p.τ < p.T
  hx₀ : 0 < p.x₀
  hy₀ : 0 < p.y₀
  hpop : p.x₀ + p.y₀ ≤ 1
  hK : p.y₀ < p.K

namespace Barrier

variable {p : Parameters} {E e : ℝ → ℝ} {B : Set ℝ}

private theorem crv_zero (h : Barrier p E e B) {u v : ℝ} (hu : 0 ≤ u) (δ : ℝ) :
    crv E δ u v 0 = Real.log p.x₀ := by
  rw [crv_of_le hu, h.init]

private theorem exists_curveRun (h : Barrier p E e B) (hp : Std p) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u ≤ v) : ∃ w, CurveRun p E e u v w := by
  obtain ⟨w, h1, h2, h3⟩ := exists_run (γ := p.γ) (s := p.x₀ + p.y₀) (f := p.σf) (T := p.T)
    (D := crv E (p.σf - p.σs) u v) hp.hγ hp.hT (h.crv_continuous hp.hσ _ _ _)
    (fun a b hab => ((h.crv_slope hp.hσ huv hab).2).trans
      (mul_le_mul_of_nonneg_right (by linarith [hp.hσs]) (sub_nonneg.2 hab)))
    (add_pos hp.hx₀ hp.hy₀) (by
      rw [h.crv_zero hu]
      simp only [yC, xC, mul_zero, sub_zero, Real.exp_log hp.hx₀]
      linarith [hp.hy₀])
  exact ⟨w, h1, h2, h3⟩

end Barrier

namespace CurveRun

variable {p : Parameters} {E e : ℝ → ℝ} {B : Set ℝ} {u v : ℝ} {w : ℝ → ℝ}

private theorem cσ_integrable (h : CurveRun p E e u v w) (hE : Barrier p E e B) (hp : Std p)
    (a b : ℝ) : IntervalIntegrable (cσ p e u v w) volume a b := by
  have hm : Measurable (cσ p e u v w) :=
    measurable_const.sub ((hE.rate_measurable _ u v).comp h.cont.measurable)
  refine (intervalIntegrable_const (c := p.σf)).mono_fun hm.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  have h1 := hE.rate_bounds hp.hσ u v (w t)
  have h2 : 0 < p.σf := hp.hσs.trans_lt hp.hσ
  change |cσ p e u v w t| ≤ |p.σf|
  rw [abs_of_pos h2, abs_of_nonneg]
  · simp only [cσ]
    linarith [h1.1]
  · simp only [cσ]
    linarith [h1.2, hp.hσs]

private theorem cσ_bounds (hE : Barrier p E e B) (hp : Std p) (t : ℝ) :
    p.σs ≤ cσ p e u v w t ∧ cσ p e u v w t ≤ p.σf := by
  have h1 := hE.rate_bounds hp.hσ u v (w t)
  simp only [cσ]
  constructor <;> linarith [h1.1, h1.2]

private theorem controlled (h : CurveRun p E e u v w) (hE : Barrier p E e B) (hp : Std p)
    (hu : 0 ≤ u) (huv : u ≤ v) :
    ControlledTrajectory p (cσ p e u v w) (cx p E u v w) (cy p E u v w) := by
  have hDc := hE.crv_continuous hp.hσ (p.σf - p.σs) u v
  have hpair : Continuous fun t => (w t, crv E (p.σf - p.σs) u v (w t)) :=
    h.cont.prodMk (hDc.comp h.cont)
  have hxc : Continuous (cx p E u v w) := (xC_continuous p.σf).comp hpair
  have hyc : Continuous (cy p E u v w) := (yC_continuous (p.x₀ + p.y₀) p.σf).comp hpair
  have hσi := h.cσ_integrable hE hp
  have hi1 : ∀ a b, IntervalIntegrable
      (fun t => -p.γ * cσ p e u v w t * cx p E u v w t * cy p E u v w t) volume a b :=
    fun a b => (((hσi a b).const_mul (-p.γ)).mul_continuousOn hxc.continuousOn).mul_continuousOn
      hyc.continuousOn
  have hi2 : ∀ a b, IntervalIntegrable (fun t => p.γ * cσ p e u v w t * cx p E u v w t *
      cy p E u v w t - p.γ * cy p E u v w t) volume a b := fun a b =>
    ((((hσi a b).const_mul p.γ).mul_continuousOn hxc.continuousOn).mul_continuousOn
      hyc.continuousOn).sub ((continuous_const.mul hyc).intervalIntegrable a b)
  set N : Set ℝ := w ⁻¹' (B ∪ {u, v}) with hN
  have hNc : N.Countable :=
    (hE.countable.union (Set.toFinite _).countable).preimage h.strictMono.injective
  have hxd : ∀ t ∈ Ioo 0 p.T \ N, HasDerivAt (cx p E u v w)
      (-p.γ * cσ p e u v w t * cx p E u v w t * cy p E u v w t) t := fun t ht => by
    have hn : w t ∉ B ∧ w t ≠ u ∧ w t ≠ v := by
      have := ht.2
      simp only [hN, mem_preimage, mem_union, mem_insert_iff, mem_singleton_iff, not_or] at this
      exact this
    have hw := h.run.deriv t ht.1
    have h1 := (hE.crv_hasDerivAt (p.σf - p.σs) huv hn.1 hn.2.1 hn.2.2).comp t hw
    have h2 := (h1.sub (hw.const_mul p.σf)).exp
    refine h2.congr_deriv ?_
    simp only [Function.comp_apply, Pi.sub_apply, cσ, cx, cy, xC]
    ring
  have hyd : ∀ t ∈ Ioo 0 p.T \ N, HasDerivAt (cy p E u v w)
      (p.γ * cσ p e u v w t * cx p E u v w t * cy p E u v w t - p.γ * cy p E u v w t) t :=
    fun t ht => by
      refine (((h.run.deriv t ht.1).const_sub (p.x₀ + p.y₀)).sub (hxd t ht)).congr_deriv ?_
      simp only [cy]
      ring
  have hx0 : cx p E u v w 0 = p.x₀ := by
    simp only [cx, h.run.zero, hE.crv_zero hu, xC, mul_zero, sub_zero, Real.exp_log hp.hx₀]
  have hy0 : cy p E u v w 0 = p.y₀ := by
    have : cy p E u v w 0 = p.x₀ + p.y₀ - w 0 - cx p E u v w 0 := rfl
    rw [this, hx0, h.run.zero]
    ring
  refine ⟨hxc.continuousOn, hyc.continuousOn, hi1 _ _, hi2 _ _, fun t ht => ⟨?_, ?_⟩⟩
  · have := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (cx p E u v w)
      (fun t => -p.γ * cσ p e u v w t * cx p E u v w t * cy p E u v w t) ht.1 hNc
      hxc.continuousOn (fun r hr => hxd r ⟨⟨hr.1.1, hr.1.2.trans_le ht.2⟩, hr.2⟩) (hi1 _ _)
    rw [this, hx0]
    ring
  · have := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (cy p E u v w)
      (fun t => p.γ * cσ p e u v w t * cx p E u v w t * cy p E u v w t - p.γ * cy p E u v w t)
      ht.1 hNc hyc.continuousOn (fun r hr => hyd r ⟨⟨hr.1.1, hr.1.2.trans_le ht.2⟩, hr.2⟩)
      (hi2 _ _)
    rw [this, hy0]
    ring

private theorem positive (h : CurveRun p E e u v w) (hp : Std p) {t : ℝ} (ht : t ∈ Icc 0 p.T) :
    0 < cx p E u v w t ∧ 0 < cy p E u v w t ∧ cx p E u v w t + cy p E u v w t ≤ 1 := by
  refine ⟨xC_pos _ _ _, h.run.pos t ht, ?_⟩
  have h1 := h.run.nonneg hp.hγ ht
  have h2 : cx p E u v w t + cy p E u v w t = p.x₀ + p.y₀ - w t := by
    simp only [cx, cy, yC]
    ring
  rw [h2]
  linarith [hp.hpop]

end CurveRun

open Domains.Biology.Epidemiology.SIRSingleSwitchIntervention (finalSusceptible firstIntegral
  tendsto_finalSusceptible_of_isSolution finalSusceptible_le_finalSusceptible_iff)

/-! ### The final size in terms of the final level -/

private theorem final_eq {p : Parameters} (hp : Std p) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y ≤ 1) (h : FreeFinalSize p x y z) :
    z = finalSusceptible p.σf x y := by
  obtain ⟨S, I, R, hs, h1, h2, h3, h4⟩ := h
  have := tendsto_finalSusceptible_of_isSolution hs hp.hγ
    (hp.hσs.trans_lt hp.hσ) (h1 ▸ hx) (h2 ▸ hy) (by rw [h3]; linarith)
  rw [h1, h2] at this
  exact tendsto_nhds_unique h4 this

private theorem final_exists {p : Parameters} (hp : Std p) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y ≤ 1) :
    FreeFinalSize p x y (finalSusceptible p.σf x y) := by
  obtain ⟨S, I, R, hs, h1, h2, h3, -⟩ :=
    MathlibExt.Biology.Epidemiology.SIR.exists_isSolution_nonneg (β := p.γ * p.σf) (γ := p.γ)
      (N := 1) hp.hγ.le hx.le hy.le (by linarith : (0 : ℝ) ≤ 1 - x - y)
  refine ⟨S, I, R, hs, h1, h2, h3, ?_⟩
  have := tendsto_finalSusceptible_of_isSolution hs hp.hγ
    (hp.hσs.trans_lt hp.hσ) (h1 ▸ hx) (h2 ▸ hy) (by rw [h3]; linarith)
  rwa [h1, h2] at this

/-- The final size increases with the level `log x + σf (s - x - y)`. -/
private theorem final_le_iff {f s x y x' y' : ℝ} (hf : 0 < f) (hx : 0 < x) (hy : 0 < y)
    (hx' : 0 < x') (hy' : 0 < y') :
    finalSusceptible f x y ≤
        finalSusceptible f x' y' ↔
      Real.log x + f * (s - x - y) ≤ Real.log x' + f * (s - x' - y') := by
  rw [finalSusceptible_le_finalSusceptible_iff hf hx hy hx' hy']
  unfold firstIntegral
  rw [← Real.log_le_log_iff (mul_pos hx (Real.exp_pos _)) (mul_pos hx' (Real.exp_pos _)),
    Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_mul hx'.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp]
  constructor <;> intro h <;> linarith

/-! ### Climbing lines -/

/-- Infected fraction on the climbing line from `(u, j)` after removals `r`. -/
private noncomputable def lY (s f δ u j r : ℝ) : ℝ := yC s f (u + r) (j + δ * r)

/-- Susceptible fraction on the climbing line from `(u, j)` after removals `r`. -/
private noncomputable def lX (f δ u j r : ℝ) : ℝ := xC f (u + r) (j + δ * r)

/-- Rescaled duration of the climb. -/
private noncomputable def lP (s f δ u j l : ℝ) : ℝ := ∫ r in (0 : ℝ)..l, 1 / lY s f δ u j r

/-- Rescaled switching function of the climb. -/
private noncomputable def lW (s f δ u j l : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..l, (f * lX f δ u j r - 1) / lY s f δ u j r ^ 2

private theorem lY_continuous (s f δ : ℝ) :
    Continuous fun q : ℝ × ℝ × ℝ => lY s f δ q.1 q.2.1 q.2.2 := by
  unfold lY yC xC
  fun_prop

private theorem lX_continuous (f δ : ℝ) :
    Continuous fun q : ℝ × ℝ × ℝ => lX f δ q.1 q.2.1 q.2.2 := by
  unfold lX xC
  fun_prop

private theorem lY_continuous_r (s f δ u j : ℝ) : Continuous (lY s f δ u j) := by
  unfold lY yC xC
  fun_prop

private theorem lX_continuous_r (f δ u j : ℝ) : Continuous (lX f δ u j) := by
  unfold lX xC
  fun_prop

private theorem lY_eq (s f δ u j r : ℝ) : lY s f δ u j r = s - (u + r) - lX f δ u j r := rfl

private theorem lX_pos (f δ u j r : ℝ) : 0 < lX f δ u j r := xC_pos _ _ _

private theorem inv_cont {g : ℝ → ℝ} (hg : Continuous g) {S : Set ℝ} (h : ∀ r ∈ S, 0 < g r) :
    ContinuousOn (fun r => 1 / g r) S :=
  continuousOn_const.div hg.continuousOn fun r hr => (h r hr).ne'

private theorem inv_int {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ r ∈ Icc a b, 0 < g r) : IntervalIntegrable (fun r => 1 / g r) volume a b :=
  (inv_cont hg (by rwa [uIcc_of_le hab])).intervalIntegrable

private theorem lW_int {s f δ u j a b : ℝ} (hab : a ≤ b) (h : ∀ r ∈ Icc a b, 0 < lY s f δ u j r) :
    IntervalIntegrable (fun r => (f * lX f δ u j r - 1) / lY s f δ u j r ^ 2) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  exact ((continuous_const.mul (lX_continuous_r f δ u j)).sub continuous_const).continuousOn.div
    ((lY_continuous_r s f δ u j).pow 2).continuousOn fun r hr => (pow_pos (h r hr) 2).ne'

/-- Comparison of two climbs to the same level, by convexity of `1 / y` in the removals. -/
private theorem climb_le {s f δ K u j l u' j' l' : ℝ} (hK : 0 < K) (hl : 0 ≤ l)
    (hlev : j + δ * l = j' + δ * l') (hpos : ∀ r ∈ Icc 0 l, 0 < lY s f δ u j r)
    (hpos' : ∀ r ∈ Icc 0 l', 0 < lY s f δ u' j' r)
    (hc1 : ∀ r ∈ Icc 0 (l' - l), lY s f δ u' j' r ≤ K)
    (hc2 : ∀ r ∈ Icc (l' - l) 0, K ≤ lY s f δ u' j' r) :
    lP s f δ u j l - (u' + l' - u - l) * lW s f δ u j l + (l' - l) / K ≤ lP s f δ u' j' l' ∧
      (0 < f → 0 < l → u' + l' ≠ u + l →
        lP s f δ u j l - (u' + l' - u - l) * lW s f δ u j l + (l' - l) / K <
          lP s f δ u' j' l') := by
  set d := u' + l' - u - l with hd
  have hshift : ∀ r, lY s f δ u' j' (r + (l' - l)) = yC s f (u + r + d) (j + δ * r) := fun r => by
    unfold lY
    congr 1
    · rw [hd]; ring
    · linear_combination -hlev
  have hpos2 : ∀ r ∈ Icc (l' - l) l', 0 < lY s f δ u' j' r := fun r hr => by
    rcases le_total 0 r with h | h
    · exact hpos' r ⟨h, hr.2⟩
    · exact hK.trans_le (hc2 r ⟨hr.1, h⟩)
  have hpos3 : ∀ r ∈ Icc 0 l, 0 < yC s f (u + r + d) (j + δ * r) := fun r hr => by
    rw [← hshift]
    exact hpos2 _ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hYc := lY_continuous_r s f δ u' j'
  have hYc2 := lY_continuous_r s f δ u j
  have hYc3 : Continuous fun r => yC s f (u + r + d) (j + δ * r) := by
    unfold yC xC
    fun_prop
  have hi2 : IntervalIntegrable (fun r => 1 / lY s f δ u' j' r) volume (l' - l) l' :=
    inv_int hYc (by linarith) hpos2
  have hi1 : IntervalIntegrable (fun r => 1 / lY s f δ u' j' r) volume 0 (l' - l) := by
    rcases le_total 0 (l' - l) with h | h
    · exact inv_int hYc h fun r hr => hpos' r ⟨hr.1, by linarith [hr.2]⟩
    · exact (inv_int hYc h fun r hr => hK.trans_le (hc2 r hr)).symm
  have e1 : lP s f δ u' j' l' = (∫ r in (0 : ℝ)..(l' - l), 1 / lY s f δ u' j' r) +
      ∫ r in (0 : ℝ)..l, 1 / yC s f (u + r + d) (j + δ * r) := by
    have h1 := intervalIntegral.integral_comp_add_right (a := 0) (b := l)
      (fun r => 1 / lY s f δ u' j' r) (l' - l)
    simp only [hshift, zero_add, add_sub_cancel] at h1
    rw [h1, lP, intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have e2 : (l' - l) / K ≤ ∫ r in (0 : ℝ)..(l' - l), 1 / lY s f δ u' j' r := by
    rcases le_total 0 (l' - l) with h | h
    · have := intervalIntegral.integral_mono_on h
        (intervalIntegrable_const (c := 1 / K)) hi1 fun r hr =>
          one_div_le_one_div_of_le (hpos' r ⟨hr.1, by linarith [hr.2]⟩) (hc1 r hr)
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith [show (l' - l - 0) * (1 / K) = (l' - l) / K by ring]
    · have := intervalIntegral.integral_mono_on h hi1.symm
        (intervalIntegrable_const (c := 1 / K)) fun r hr =>
          one_div_le_one_div_of_le hK (hc2 r hr)
      rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_symm] at this
      linarith [show (0 - (l' - l)) * (1 / K) = -((l' - l) / K) by ring]
  have hiP : IntervalIntegrable (fun r => 1 / lY s f δ u j r) volume 0 l := inv_int hYc2 hl hpos
  have hiW := lW_int hl hpos
  have e3 : lP s f δ u j l - d * lW s f δ u j l =
      ∫ r in (0 : ℝ)..l, (1 / lY s f δ u j r -
        d * ((f * lX f δ u j r - 1) / lY s f δ u j r ^ 2)) := by
    rw [intervalIntegral.integral_sub hiP (hiW.const_mul d), intervalIntegral.integral_const_mul]
    rfl
  have hi3 : IntervalIntegrable (fun r => 1 / yC s f (u + r + d) (j + δ * r)) volume 0 l :=
    inv_int hYc3 hl hpos3
  constructor
  · have := intervalIntegral.integral_mono_on hl (hiP.sub (hiW.const_mul d)) hi3 fun r hr =>
      inv_yC_tangent (hpos r hr) (hpos3 r hr)
    rw [e1, e3]
    linarith
  · intro hf hl0 hne
    have hd0 : d ≠ 0 := fun h => hne (by linarith)
    have : ∫ r in (0 : ℝ)..l, (1 / lY s f δ u j r -
        d * ((f * lX f δ u j r - 1) / lY s f δ u j r ^ 2)) <
        ∫ r in (0 : ℝ)..l, 1 / yC s f (u + r + d) (j + δ * r) := by
      rw [← sub_pos, ← intervalIntegral.integral_sub hi3 (hiP.sub (hiW.const_mul d))]
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (hi3.sub (hiP.sub (hiW.const_mul d))) (fun r hr => sub_pos.2 ?_) hl0
      exact inv_yC_tangent_lt hf hd0 (hpos r (Ioo_subset_Icc_self hr))
        (hpos3 r (Ioo_subset_Icc_self hr))
    rw [e1, e3]
    linarith

/-! ### Curves of admissible trajectories and domination by switching curves -/

private theorem continuous_of_slope {D : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a b, a ≤ b → 0 ≤ D b - D a ∧ D b - D a ≤ c * (b - a)) : Continuous D := by
  refine (LipschitzWith.of_dist_le_mul (K := c.toNNReal) fun a b => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hc]
  rcases le_total a b with hab | hab
  · rw [abs_sub_comm, abs_of_nonneg (h a b hab).1, abs_sub_comm a,
      abs_of_nonneg (sub_nonneg.2 hab)]
    exact (h a b hab).2
  · rw [abs_of_nonneg (h b a hab).1, abs_of_nonneg (sub_nonneg.2 hab)]
    exact (h b a hab).2

private theorem exists_curve {p : Parameters} (hp : Std p) {σ x y : ℝ → ℝ} (h : Facts p σ x y)
    (hpos : ∀ t ∈ Icc 0 p.T, 0 < x t ∧ 0 < y t) :
    ∃ D : ℝ → ℝ, D 0 = Real.log p.x₀ ∧
      (∀ a b, a ≤ b → 0 ≤ D b - D a ∧ D b - D a ≤ (p.σf - p.σs) * (b - a)) ∧
      (∀ t ∈ Icc 0 p.T, jOf p x y t = D (wOf p x y t)) ∧
      Run p.γ (p.x₀ + p.y₀) p.σf p.T D (wOf p x y) := by
  have hδ : 0 < p.σf - p.σs := sub_pos.2 hp.hσ
  have hT := hp.hT
  have hm : StrictMonoOn (wOf p x y) (Icc 0 p.T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 p.T) h.cont fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(h.deriv t ht).deriv]
    exact mul_pos hp.hγ (hpos t (Ioo_subset_Icc_self ht)).2
  have h0T : (0 : ℝ) ∈ Icc 0 p.T := ⟨le_rfl, hT.le⟩
  have hTT : p.T ∈ Icc 0 p.T := ⟨hT.le, le_rfl⟩
  have hW : 0 ≤ wOf p x y p.T := by
    rw [← h.zero]
    exact hm.monotoneOn h0T hTT hT.le
  have hex : ∀ v : ℝ, ∃ t ∈ Icc 0 p.T, wOf p x y t = max 0 (min v (wOf p x y p.T)) := fun v => by
    have := intermediate_value_Icc hT.le h.cont
    rw [h.zero] at this
    exact this ⟨le_max_left _ _, max_le hW (min_le_right _ _)⟩
  choose q hq hqw using hex
  have hkey : ∀ t ∈ Icc 0 p.T, q (wOf p x y t) = t := fun t ht => by
    refine hm.injOn (hq _) ht ?_
    rw [hqw, min_eq_left (hm.monotoneOn ht hTT ht.2), max_eq_right]
    rw [← h.zero]
    exact hm.monotoneOn h0T ht ht.1
  have hj : ∀ t ∈ Icc 0 p.T, jOf p x y t = jOf p x y (q (wOf p x y t)) := fun t ht => by
    rw [hkey t ht]
  refine ⟨fun v => jOf p x y (q v), ?_, fun a b hab => ?_, hj, h.zero, h.cont, fun t ht => ?_,
    fun t ht => ?_⟩
  · have := hkey 0 h0T
    rw [h.zero] at this
    simp only [this, h.init]
  · have hc : max 0 (min a (wOf p x y p.T)) ≤ max 0 (min b (wOf p x y p.T)) :=
      max_le_max_left 0 (min_le_min_right _ hab)
    have hle : q a ≤ q b := by
      rw [← hm.le_iff_le (hq a) (hq b), hqw, hqw]
      exact hc
    have h1 := h.slope _ _ (hq a).1 hle (hq b).2
    refine ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_left ?_ hδ.le)⟩
    rw [hqw, hqw]
    rcases le_total a (wOf p x y p.T) with h1 | h1 <;>
      rcases le_total b (wOf p x y p.T) with h2 | h2 <;>
      simp only [min_eq_left h1, min_eq_left h2, min_eq_right h1, min_eq_right h2] <;>
      rcases le_total 0 a with h3 | h3 <;> rcases le_total 0 b with h4 | h4 <;>
      simp only [max_eq_left, max_eq_right, *] <;> linarith
  · have ht' := Ioo_subset_Icc_self ht
    simp only [← hj t ht']
    rw [yC_wOf p (hpos t ht').1]
    exact h.deriv t ht
  · simp only [← hj t ht]
    rw [yC_wOf p (hpos t ht).1]
    exact (hpos t ht).2

private theorem xC_anti {D : ℝ → ℝ} {f c : ℝ} (hcf : c ≤ f)
    (h : ∀ a b, a ≤ b → 0 ≤ D b - D a ∧ D b - D a ≤ c * (b - a)) {a b : ℝ} (hab : a ≤ b) :
    xC f b (D b) ≤ xC f a (D a) := by
  refine Real.exp_le_exp.2 ?_
  have h1 := (h a b hab).2
  have h2 : c * (b - a) ≤ f * (b - a) := mul_le_mul_of_nonneg_right hcf (sub_nonneg.2 hab)
  linarith

private theorem yC_slope {D : ℝ → ℝ} {s f : ℝ} {a b : ℝ} (hab : a ≤ b) (h : D a ≤ D b) :
    yC s f b (D b) - yC s f a (D a) ≤ f * xC f a (D a) * (b - a) := by
  have h1 : xC f b (D a) ≤ xC f b (D b) := Real.exp_le_exp.2 (by linarith)
  have h2 := yC_shift_le s f a (D a) (b - a)
  rw [add_sub_cancel] at h2
  have h3 : yC s f b (D b) ≤ yC s f b (D a) := by
    unfold yC
    linarith
  linarith [sub_nonneg.2 hab]

/-- A truncated time functional that stays bounded keeps the curve above the truncation. -/
private theorem trunc_pos {g : ℝ → ℝ} {M ε c W : ℝ} (hM : 0 < M) (hε : 0 < ε) (hg : Continuous g)
    (hs : ∀ a b, 0 ≤ a → a ≤ b → g b - g a ≤ M * (b - a))
    (hc : ∫ r in (0 : ℝ)..W, 1 / max (g r) ε ≤ c) (hW : ε * Real.exp (M * c) < g W) :
    ∀ w ∈ Icc 0 W, ε < g w := by
  intro w hw
  by_contra hle
  push Not at hle
  have hmc : Continuous fun r => 1 / max (g r) ε :=
    continuous_const.div (hg.max continuous_const) fun r => (hε.trans_le (le_max_right _ _)).ne'
  have hd : ∀ r ∈ Icc w W, 0 < ε + M * (r - w) := fun r hr => by
    have := mul_nonneg hM.le (sub_nonneg.2 hr.1)
    linarith
  have hlc : Continuous fun r => ε + M * (r - w) := by fun_prop
  have h1 : ∫ r in w..W, 1 / (ε + M * (r - w)) =
      Real.log (ε + M * (W - w)) / M - Real.log (ε + M * (w - w)) / M := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => Real.log (ε + M * (r - w)) / M) (fun r hr => ?_) (inv_int hlc hw.2 hd)
    rw [uIcc_of_le hw.2] at hr
    have h2 : HasDerivAt (fun r => ε + M * (r - w)) M r := by
      simpa using (((hasDerivAt_id' r).sub_const w).const_mul M).const_add ε
    refine ((h2.log (hd r hr).ne').div_const M).congr_deriv ?_
    field_simp
  have h2 : ∫ r in w..W, 1 / (ε + M * (r - w)) ≤ ∫ r in w..W, 1 / max (g r) ε := by
    refine intervalIntegral.integral_mono_on hw.2 (inv_int hlc hw.2 hd)
      (hmc.intervalIntegrable _ _) fun r hr => ?_
    refine one_div_le_one_div_of_le (hε.trans_le (le_max_right _ _)) (max_le ?_ ?_)
    · linarith [hs w r hw.1 hr.1]
    · linarith [mul_nonneg hM.le (sub_nonneg.2 hr.1)]
  have h3 : ∫ r in w..W, 1 / max (g r) ε ≤ ∫ r in (0 : ℝ)..W, 1 / max (g r) ε := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hmc.intervalIntegrable 0 w)
      (hmc.intervalIntegrable w W)]
    have : 0 ≤ ∫ r in (0 : ℝ)..w, 1 / max (g r) ε :=
      intervalIntegral.integral_nonneg hw.1 fun r _ =>
        (one_div_pos.2 (hε.trans_le (le_max_right _ _))).le
    linarith
  have h4 : g W ≤ ε + M * (W - w) := by linarith [hs w W hw.1 hw.2]
  have h5 : Real.log (ε * Real.exp (M * c)) < Real.log (ε + M * (W - w)) :=
    Real.log_lt_log (by positivity) (hW.trans_le h4)
  rw [Real.log_mul hε.ne' (Real.exp_pos _).ne', Real.log_exp] at h5
  have h6 : (Real.log (ε + M * (W - w)) - Real.log ε) / M ≤ c := by
    have : Real.log (ε + M * (w - w)) = Real.log ε := by simp
    rw [this] at h1
    calc _ = _ := (sub_div _ _ _).trans h1.symm
      _ ≤ _ := h2.trans (h3.trans hc)
  rw [div_le_iff₀ hM] at h6
  linarith

private theorem lagr_split (S l x : ℝ) : lagr S l x = lagr S 0 x - l * (1 / (S - x)) := by
  unfold lagr
  ring

private theorem lagr_continuousOn {D : ℝ → ℝ} {s f l W : ℝ} (hD : Continuous D)
    (hpos : ∀ w ∈ Icc 0 W, 0 < yC s f w (D w)) :
    ContinuousOn (fun w => lagr (s - w) l (xC f w (D w))) (Icc 0 W) := by
  have h1 : Continuous fun w => xC f w (D w) := (xC_continuous f).comp (continuous_id.prodMk hD)
  have h2 : ∀ w ∈ Icc 0 W, s - w - xC f w (D w) ≠ 0 := fun w hw => (hpos w hw).ne'
  have h3 : ∀ w ∈ Icc 0 W, s - w ≠ 0 := fun w hw => by
    have := hpos w hw
    have := xC_pos f w (D w)
    unfold yC at *
    linarith
  have h4 : ContinuousOn (fun w => s - w) (Icc 0 W) := (by fun_prop : Continuous _).continuousOn
  have h5 : ContinuousOn (fun w => s - w - xC f w (D w)) (Icc 0 W) := h4.sub h1.continuousOn
  exact ((continuousOn_const.div (h4.mul h5) fun w hw => mul_ne_zero (h3 w hw) (h2 w hw)).add
    (((h1.continuousOn.log fun w _ => (xC_pos _ _ _).ne').sub (h5.log h2)).div (h4.pow 2)
      fun w hw => pow_ne_zero 2 (h3 w hw))).sub (continuousOn_const.div h5 h2)

/-- A switching curve with the same end point and the same duration keeps a larger budget. -/
private theorem lagr_compare {p : Parameters} (hp : Std p) {E e : ℝ → ℝ} {B : Set ℝ}
    (hE : Barrier p E e B) {D : ℝ → ℝ} {W u v : ℝ} (hD0 : D 0 = Real.log p.x₀)
    (hDs : ∀ a b, a ≤ b → 0 ≤ D b - D a ∧ D b - D a ≤ (p.σf - p.σs) * (b - a))
    (hDE : ∀ w ∈ Icc 0 W, E w ≤ D w)
    (hpos : ∀ w ∈ Icc 0 W, 0 < yC (p.x₀ + p.y₀) p.σf w (D w)) (hu : 0 ≤ u) (huv : u ≤ v)
    (hvW : v ≤ W) (hL : E u + (p.σf - p.σs) * (v - u) = D W)
    (hpos' : ∀ w ∈ Icc 0 W, 0 < yC (p.x₀ + p.y₀) p.σf w (crv E (p.σf - p.σs) u v w))
    (ht : ∫ w in (0 : ℝ)..W, 1 / yC (p.x₀ + p.y₀) p.σf w (crv E (p.σf - p.σs) u v w) =
      ∫ w in (0 : ℝ)..W, 1 / yC (p.x₀ + p.y₀) p.σf w (D w))
    (hne : ¬ ∀ w ∈ Icc 0 W, D w = crv E (p.σf - p.σs) u v w) :
    v < W ∧ ∫ w in (0 : ℝ)..W, lagr (p.x₀ + p.y₀ - w) 0 (xC p.σf w (D w)) <
      ∫ w in (0 : ℝ)..W, lagr (p.x₀ + p.y₀ - w) 0
        (xC p.σf w (crv E (p.σf - p.σs) u v w)) := by
  set δ := p.σf - p.σs with hδ'
  set s := p.x₀ + p.y₀ with hs
  set f := p.σf with hf
  set C := crv E δ u v with hC
  have hδ : 0 < δ := sub_pos.2 hp.hσ
  have hδf : δ ≤ f := by linarith [hp.hσs]
  have hW : 0 ≤ W := hu.trans (huv.trans hvW)
  have hDc : Continuous D := continuous_of_slope hδ.le hDs
  have hCc : Continuous C := hE.crv_continuous hp.hσ δ u v
  have hCs : ∀ a b, a ≤ b → 0 ≤ C b - C a ∧ C b - C a ≤ δ * (b - a) := fun a b hab =>
    hE.crv_slope hp.hσ huv hab
  have hYD : Continuous fun w => yC s f w (D w) := (yC_continuous s f).comp
    (continuous_id.prodMk hDc)
  have hYC : Continuous fun w => yC s f w (C w) := (yC_continuous s f).comp
    (continuous_id.prodMk hCc)
  have hW0 : 0 < W := by
    rcases hW.eq_or_lt with h | h
    · refine absurd (fun w hw => ?_) hne
      have : w = 0 := le_antisymm (h ▸ hw.2) hw.1
      rw [this, hD0, hC, hE.crv_zero hu]
    · exact h
  -- the curve crosses strictly below the switching curve
  obtain ⟨w₁, hw₁, hlt⟩ : ∃ w₁ ∈ Icc 0 W, D w₁ < C w₁ := by
    by_contra hall
    push Not at hall hne
    obtain ⟨w₂, hw₂, hne₂⟩ := hne
    have : ∫ w in (0 : ℝ)..W, 1 / yC s f w (C w) < ∫ w in (0 : ℝ)..W, 1 / yC s f w (D w) := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hW0
        (inv_cont hYC hpos') (inv_cont hYD hpos) (fun w hw => ?_) ⟨w₂, hw₂, ?_⟩
      · exact one_div_le_one_div_of_le (hpos w (Ioc_subset_Icc_self hw))
          ((yC_strictAnti s f w).antitone (hall w (Ioc_subset_Icc_self hw)))
      · exact one_div_lt_one_div_of_lt (hpos w₂ hw₂)
          (yC_strictAnti s f w₂ (lt_of_le_of_ne (hall w₂ hw₂) hne₂.symm))
    exact absurd ht this.ne
  have hvW' : v < W := by
    refine lt_of_le_of_ne hvW fun h => ?_
    rcases le_total w₁ u with h1 | h1
    · rw [hC, crv_of_le h1] at hlt
      exact absurd (hDE w₁ hw₁) (not_le.2 hlt)
    · rw [hC, crv_of_mem h1 (h ▸ hw₁.2)] at hlt
      have := (hDs w₁ W hw₁.2).2
      rw [← hL, h] at this
      nlinarith
  refine ⟨hvW', ?_⟩
  -- the last crossing before `w₁`
  obtain ⟨a, ha, hmax⟩ : ∃ a, IsGreatest {w | w ∈ Icc 0 w₁ ∧ C w ≤ D w} a := by
    refine IsCompact.exists_isGreatest ?_ ⟨0, ⟨le_rfl, hw₁.1⟩, ?_⟩
    · exact isCompact_Icc.inter_right (isClosed_le hCc hDc)
    · rw [hD0, hC, hE.crv_zero hu]
  have haw : a < w₁ := lt_of_le_of_ne ha.1.2 fun h => absurd ha.2 (not_le.2 (h ▸ hlt))
  have haeq : D a = C a := by
    refine le_antisymm ?_ ha.2
    by_contra hgt
    push Not at hgt
    have := intermediate_value_Ioo' haw.le ((hDc.sub hCc).continuousOn (s := Icc a w₁))
    obtain ⟨z, hz, hz0⟩ := this ⟨sub_neg.2 hlt, sub_pos.2 hgt⟩
    have h1 : C z ≤ D z := by
      have : D z - C z = 0 := hz0
      linarith
    exact absurd (hmax ⟨⟨ha.1.1.trans hz.1.le, hz.2.le⟩, h1⟩) (not_le.2 hz.1)
  have huw : u < w₁ := by
    by_contra h
    rw [hC, crv_of_le (not_lt.1 h)] at hlt
    exact absurd (hDE w₁ hw₁) (not_le.2 hlt)
  have hua : u ≤ a := hmax ⟨⟨hu, huw.le⟩, by
    rw [hC, crv_of_le le_rfl]
    exact hDE u ⟨hu, huv.trans hvW⟩⟩
  have hCL : ∀ w, v ≤ w → C w = D W := fun w hw => by rw [hC, crv_of_ge huv hw, hL]
  have hav : a < v := by
    by_contra h
    have h1 := hCL a (not_lt.1 h)
    have h2 := hCL w₁ ((not_lt.1 h).trans haw.le)
    have := (hDs a w₁ haw.le).1
    linarith
  have hR : ∀ w ∈ Icc a W, D w ≤ C w := fun w hw => by
    rcases le_total w v with h | h
    · have h1 := (hDs a w hw.1).2
      have h2 : C w - C a = δ * (w - a) := by
        rw [hC, crv_of_mem (hua.trans hw.1) h, crv_of_mem hua hav.le]
        ring
      linarith
    · rw [hCL w h]
      linarith [(hDs w W hw.2).1]
  have hLe : ∀ w ∈ Icc 0 a, C w ≤ D w := fun w hw => by
    rcases le_total w u with h | h
    · rw [hC, crv_of_le h]
      exact hDE w ⟨hw.1, hw.2.trans (haw.le.trans hw₁.2)⟩
    · have h1 := (hDs w a hw.2).2
      have h2 : C a - C w = δ * (a - w) := by
        rw [hC, crv_of_mem hua hav.le, crv_of_mem h (hw.2.trans hav.le)]
        ring
      linarith
  have hx : ∀ w {J J' : ℝ}, J ≤ J' → xC f w J ≤ xC f w J' := fun w J J' h =>
    Real.exp_le_exp.2 (by linarith)
  set q := xC f a (C a) with hq
  have hq0 : 0 < q := xC_pos _ _ _
  have hpt : ∀ w ∈ Icc 0 W, lagr (s - w) q⁻¹ (xC f w (D w)) ≤ lagr (s - w) q⁻¹ (xC f w (C w)) ∧
      (D w < C w → lagr (s - w) q⁻¹ (xC f w (D w)) < lagr (s - w) q⁻¹ (xC f w (C w))) := by
    intro w hw
    have hd := hpos w hw
    have hc := hpos' w hw
    unfold yC at hd hc
    rcases le_total w a with h | h
    · have h1 := hLe w ⟨hw.1, h⟩
      refine ⟨?_, fun h2 => absurd h1 (not_le.2 h2)⟩
      rcases (hx w h1).eq_or_lt with h3 | h3
      · rw [h3]
      · refine (lagr_strictAnti (xC_pos _ _ _) h3 (by linarith) ?_).le
        rw [inv_mul_eq_div, one_le_div hq0]
        exact xC_anti hδf hCs h
    · have h1 := hR w ⟨h, hw.2⟩
      have h4 : q⁻¹ * xC f w (C w) ≤ 1 := by
        rw [inv_mul_eq_div, div_le_one hq0]
        exact xC_anti hδf hCs h
      have h5 : D w < C w → lagr (s - w) q⁻¹ (xC f w (D w)) <
          lagr (s - w) q⁻¹ (xC f w (C w)) := fun h2 =>
        lagr_strictMono (xC_pos _ _ _) (Real.exp_lt_exp.2 (by linarith)) (by linarith) h4
      rcases h1.eq_or_lt with h3 | h3
      · exact ⟨by rw [h3], h5⟩
      · exact ⟨(h5 h3).le, h5⟩
  have hstrict : ∫ w in (0 : ℝ)..W, lagr (s - w) q⁻¹ (xC f w (D w)) <
      ∫ w in (0 : ℝ)..W, lagr (s - w) q⁻¹ (xC f w (C w)) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hW0
      (lagr_continuousOn hDc hpos) (lagr_continuousOn hCc hpos')
      (fun w hw => (hpt w (Ioc_subset_Icc_self hw)).1) ⟨w₁, hw₁, (hpt w₁ hw₁).2 hlt⟩
  have hsplit : ∀ G : ℝ → ℝ, Continuous G → (∀ w ∈ Icc 0 W, 0 < yC s f w (G w)) →
      ∫ w in (0 : ℝ)..W, lagr (s - w) q⁻¹ (xC f w (G w)) =
        (∫ w in (0 : ℝ)..W, lagr (s - w) 0 (xC f w (G w))) -
          q⁻¹ * ∫ w in (0 : ℝ)..W, 1 / yC s f w (G w) := fun G hG hGp => by
    have h1 : Continuous fun w => yC s f w (G w) := (yC_continuous s f).comp
      (continuous_id.prodMk hG)
    have h2 : IntervalIntegrable (fun w => lagr (s - w) 0 (xC f w (G w))) volume 0 W :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hW]
        exact lagr_continuousOn hG hGp)
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub h2 ((inv_int h1 hW hGp).const_mul _)]
    exact intervalIntegral.integral_congr fun w _ => lagr_split _ _ _
  rw [hsplit D hDc hpos, hsplit C hCc hpos', ht] at hstrict
  linarith

/-- Every curve above the barrier has the end point and duration of some switching curve. -/
private theorem exists_switching {p : Parameters} (hp : Std p) {E e : ℝ → ℝ} {B : Set ℝ}
    (hE : Barrier p E e B) {D : ℝ → ℝ} {W : ℝ} (hW : 0 ≤ W) (hD0 : D 0 = Real.log p.x₀)
    (hDs : ∀ a b, a ≤ b → 0 ≤ D b - D a ∧ D b - D a ≤ (p.σf - p.σs) * (b - a))
    (hDE : ∀ w ∈ Icc 0 W, E w ≤ D w)
    (hpos : ∀ w ∈ Icc 0 W, 0 < yC (p.x₀ + p.y₀) p.σf w (D w)) :
    ∃ u v, 0 ≤ u ∧ u ≤ v ∧ v ≤ W ∧ E u + (p.σf - p.σs) * (v - u) = D W ∧
      (∀ w ∈ Icc 0 W, 0 < yC (p.x₀ + p.y₀) p.σf w (crv E (p.σf - p.σs) u v w)) ∧
      ∫ w in (0 : ℝ)..W, 1 / yC (p.x₀ + p.y₀) p.σf w (crv E (p.σf - p.σs) u v w) =
        ∫ w in (0 : ℝ)..W, 1 / yC (p.x₀ + p.y₀) p.σf w (D w) := by
  set δ := p.σf - p.σs with hδ'
  set s := p.x₀ + p.y₀ with hs
  set f := p.σf with hf
  have hδ : 0 < δ := sub_pos.2 hp.hσ
  have hf0 : 0 < f := hp.hσs.trans_lt hp.hσ
  have hEc := hE.continuous hp.hσ
  have hDc : Continuous D := continuous_of_slope hδ.le hDs
  set L := D W with hL
  set V : ℝ → ℝ := fun u => u + (L - E u) / δ with hV
  have hVc : Continuous V := by fun_prop
  have hVL : ∀ u, E u + δ * (V u - u) = L := fun u => by
    simp only [hV]
    field_simp
    ring
  have hVm : Monotone V := fun a b hab => by
    have := hE.lip a b hab
    simp only [hV]
    have h1 : (E b - E a) / δ ≤ b - a := by
      rw [div_le_iff₀ hδ]
      linarith
    have h2 : (L - E a) / δ - (L - E b) / δ = (E b - E a) / δ := by ring
    linarith
  have h0V : V 0 ≤ W := by
    have h1 := (hDs 0 W hW).2
    simp only [hV, zero_add, hE.init, ← hD0]
    rw [div_le_iff₀ hδ]
    linarith
  have hWV : W ≤ V W := by
    have := div_nonneg (sub_nonneg.2 (hDE W ⟨hW, le_rfl⟩)) hδ.le
    simp only [hV]
    linarith
  obtain ⟨m, hm, hmW⟩ := intermediate_value_Icc hW hVc.continuousOn ⟨h0V, hWV⟩
  have huV : ∀ u ≤ W, u ≤ V u := fun u hu => by
    have h1 := (hE.mono hu).trans (hDE W ⟨hW, le_rfl⟩)
    have := div_nonneg (sub_nonneg.2 h1) hδ.le
    simp only [hV]
    linarith
  -- truncation level
  have hYD : Continuous fun w => yC s f w (D w) := (yC_continuous s f).comp
    (continuous_id.prodMk hDc)
  obtain ⟨w₀, hw₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hW)
    (hYD.continuousOn (s := Icc 0 W))
  set c := ∫ w in (0 : ℝ)..W, 1 / yC s f w (D w) with hc
  set M := f * Real.exp L with hM
  have hM0 : 0 < M := by positivity
  set ε := min (yC s f w₀ (D w₀)) (yC s f W L * Real.exp (-(M * c))) / 2 with hε
  have hy0 := hpos w₀ hw₀
  have hyW := hpos W ⟨hW, le_rfl⟩
  have hmp : 0 < min (yC s f w₀ (D w₀)) (yC s f W L * Real.exp (-(M * c))) :=
    lt_min hy0 (mul_pos hyW (Real.exp_pos _))
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < yC s f w₀ (D w₀) := lt_of_lt_of_le (by linarith) (min_le_left _ _)
  have hε2 : ε * Real.exp (M * c) < yC s f W L := by
    have h1 : ε < yC s f W L * Real.exp (-(M * c)) :=
      lt_of_lt_of_le (by linarith) (min_le_right _ _)
    calc _ < yC s f W L * Real.exp (-(M * c)) * Real.exp (M * c) :=
          mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
      _ = _ := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hcD : ∫ w in (0 : ℝ)..W, 1 / max (yC s f w (D w)) ε = c :=
    intervalIntegral.integral_congr fun w hw => by
      rw [uIcc_of_le hW] at hw
      have : yC s f w₀ (D w₀) ≤ yC s f w (D w) := hmin hw
      simp only [max_eq_left (hε1.le.trans this)]
  set Φ : ℝ → ℝ := fun u =>
    ∫ w in (0 : ℝ)..W, 1 / max (yC s f w (crv E δ u (V u) w)) ε with hΦ
  have hjc : Continuous fun q : ℝ × ℝ => yC s f q.2 (crv E δ q.1 (V q.1) q.2) := by
    refine (yC_continuous s f).comp (continuous_snd.prodMk ?_)
    fun_prop
  have hjc' : Continuous fun q : ℝ × ℝ => 1 / max (yC s f q.2 (crv E δ q.1 (V q.1) q.2)) ε :=
    continuous_const.div (hjc.max continuous_const) fun r =>
      (hε0.trans_le (le_max_right _ _)).ne'
  have hΦc : Continuous Φ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjc' 0 W
  have hgi : ∀ g : ℝ → ℝ, Continuous g →
      IntervalIntegrable (fun w => 1 / max (yC s f w (g w)) ε) volume 0 W := fun g hg =>
    (continuous_const.div (((yC_continuous s f).comp
      (continuous_id.prodMk hg)).max continuous_const) fun r =>
      (hε0.trans_le (le_max_right _ _)).ne').intervalIntegrable _ _
  have hcomp : ∀ g h : ℝ → ℝ, Continuous g → Continuous h → (∀ w ∈ Icc 0 W, g w ≤ h w) →
      ∫ w in (0 : ℝ)..W, 1 / max (yC s f w (g w)) ε ≤
        ∫ w in (0 : ℝ)..W, 1 / max (yC s f w (h w)) ε := fun g h hg hh hgh =>
    intervalIntegral.integral_mono_on hW (hgi g hg) (hgi h hh) fun w hw =>
      one_div_le_one_div_of_le (hε0.trans_le (le_max_right _ _))
        (max_le_max_right ε ((yC_strictAnti s f w).antitone (hgh w hw)))
  have hCc : ∀ u, Continuous (crv E δ u (V u)) := fun u => hE.crv_continuous hp.hσ δ u (V u)
  have hΦ0 : c ≤ Φ 0 := by
    rw [← hcD]
    refine hcomp D _ hDc (hCc 0) fun w hw => ?_
    rcases le_total w (V 0) with h | h
    · rw [crv_of_mem hw.1 h, hE.init, ← hD0]
      linarith [(hDs 0 w hw.1).2]
    · rw [crv_of_ge (huV 0 hW) h, hVL]
      linarith [(hDs w W hw.2).1]
  have hΦm : Φ m ≤ c := by
    rw [← hcD]
    refine hcomp _ D (hCc m) hDc fun w hw => ?_
    rcases le_total w m with h | h
    · rw [crv_of_le h]
      exact hDE w hw
    · rw [crv_of_mem h (by rw [hmW]; exact hw.2)]
      have h1 := hVL m
      rw [hmW] at h1
      have h2 := (hDs w W hw.2).2
      nlinarith
  obtain ⟨u, hu, huc⟩ := intermediate_value_Icc' hm.1 hΦc.continuousOn ⟨hΦm, hΦ0⟩
  have huW : u ≤ W := hu.2.trans hm.2
  have hVW : V u ≤ W := by
    rw [← hmW]
    exact hVm hu.2
  have hcg : Continuous fun w => yC s f w (crv E δ u (V u) w) := (yC_continuous s f).comp
    (continuous_id.prodMk (hCc u))
  have hbig : ∀ w ∈ Icc 0 W, ε < yC s f w (crv E δ u (V u) w) := by
    refine trunc_pos hM0 hε0 hcg (fun a b ha hab => ?_) (c := c) huc.le ?_
    · refine (yC_slope hab (by linarith [(hE.crv_slope hp.hσ (huV u huW) hab).1])).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 hab)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hf0.le
      have h1 : crv E δ u (V u) a ≤ L := by
        rw [← hVL u]
        rcases le_total a (V u) with h | h
        · have := (hE.crv_slope hp.hσ (huV u huW) h).1
          rw [crv_of_ge (huV u huW) le_rfl] at this
          linarith
        · rw [crv_of_ge (huV u huW) h]
      nlinarith [mul_nonneg hf0.le ha]
    · rw [crv_of_ge (huV u huW) hVW, hVL]
      exact hε2
  refine ⟨u, V u, hu.1, huV u huW, hVW, hVL u, fun w hw => hε0.trans (hbig w hw), ?_⟩
  rw [← huc]
  refine intervalIntegral.integral_congr fun w hw => ?_
  rw [uIcc_of_le hW] at hw
  simp only [max_eq_left (hbig w hw).le]

/-! ### Switching interventions -/

private theorem Run.end_eq {γ s f T : ℝ} {D w : ℝ → ℝ} (h : Run γ s f T D w) (hγ : 0 < γ)
    (hT : 0 ≤ T) (hD : Continuous D) {q : ℝ} (hq0 : 0 ≤ q)
    (hpos : ∀ v ∈ Icc 0 q, 0 < yC s f v (D v))
    (hq : ∫ v in (0 : ℝ)..q, 1 / yC s f v (D v) = γ * T) : w T = q := by
  have h1 := h.le_of_time_le hγ hT hD hpos hq.le
  have h2 := h.time_eq hγ hD le_rfl hT le_rfl
  rw [h.zero, sub_zero] at h2
  by_contra hne
  have hlt : q < w T := lt_of_le_of_ne h1 (Ne.symm hne)
  have hYc : Continuous fun v => yC s f v (D v) := (yC_continuous s f).comp
    (continuous_id.prodMk hD)
  have hp1 : ∀ v ∈ Icc q (w T), 0 < yC s f v (D v) := fun v hv =>
    h.pos_curve hT ⟨hq0.trans hv.1, hv.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (inv_int hYc hq0 hpos)
    (inv_int hYc hlt.le hp1), hq] at h2
  have := intervalIntegral.intervalIntegral_pos_of_pos_on (inv_int hYc hlt.le hp1)
    (fun v hv => one_div_pos.2 (hp1 v (Ioo_subset_Icc_self hv))) hlt
  linarith

/-- Rescaled strict-measure allowance used by a switching curve. -/
private noncomputable def bud (p : Parameters) (E : ℝ → ℝ) (u v : ℝ) : ℝ :=
  (E u - Real.log p.x₀) / p.K +
    (p.σf - p.σs) * lP (p.x₀ + p.y₀) p.σf (p.σf - p.σs) u (E u) (v - u)

private theorem lP_crv (E : ℝ → ℝ) (s f δ : ℝ) {u v q : ℝ} (hq : u ≤ q) (hqv : q ≤ v) :
    ∫ w in u..q, 1 / yC s f w (crv E δ u v w) = lP s f δ u (E u) (q - u) := by
  have h1 := intervalIntegral.integral_comp_add_left (a := 0) (b := q - u)
    (fun w => 1 / yC s f w (crv E δ u v w)) u
  rw [add_zero, add_sub_cancel] at h1
  rw [← h1, lP]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le (sub_nonneg.2 hq)] at hr
  simp only [lY]
  rw [crv_of_mem (by linarith [hr.1]) (by linarith [hr.2]), add_sub_cancel_left]

namespace CurveRun

variable {p : Parameters} {E e : ℝ → ℝ} {B : Set ℝ} {u v : ℝ} {w : ℝ → ℝ}

private theorem wOf_eq (t : ℝ) : wOf p (cx p E u v w) (cy p E u v w) t = w t := by
  simp only [wOf, cx, cy, yC]
  ring

private theorem jOf_eq (t : ℝ) : jOf p (cx p E u v w) (cy p E u v w) t =
    crv E (p.σf - p.σs) u v (w t) := by
  rw [jOf, wOf_eq]
  simp only [cx, xC, Real.log_exp]
  ring

private theorem facts (h : CurveRun p E e u v w) (hE : Barrier p E e B) (hp : Std p)
    (hu : 0 ≤ u) (huv : u ≤ v) : Facts p (cσ p e u v w) (cx p E u v w) (cy p E u v w) :=
  facts_of_trajectory hp.hγ hp.hT (h.cσ_integrable hE hp _ _)
    (Eventually.of_forall fun t => cσ_bounds hE hp t) (h.controlled hE hp hu huv) fun _ ht =>
      ⟨(h.positive hp ht).1, (h.positive hp ht).2.1⟩

private theorem integral_eq (h : CurveRun p E e u v w) (hE : Barrier p E e B) (hp : Std p)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ w p.T) :
    ∫ t in (0 : ℝ)..p.T, cσ p e u v w t = p.σf * p.T - bud p E u v / p.γ := by
  have hγ := hp.hγ
  have hT := hp.hT
  have hK : 0 < p.K := hp.hy₀.trans hp.hK
  have hDc := hE.crv_continuous hp.hσ (p.σf - p.σs) u v
  obtain ⟨a, ha, hau⟩ := h.run.exists_time hT.le ⟨hu, huv.trans hv⟩
  obtain ⟨b, hb, hbv⟩ := h.run.exists_time hT.le ⟨hu.trans huv, hv⟩
  have hab : a ≤ b := by rw [← h.strictMono.le_iff_le, hau, hbv]; exact huv
  have hi := h.cσ_integrable hE hp
  have hnb : ∀ c : ℝ, ∀ᵐ t : ℝ, t ≠ c := fun c => by simp [ae_iff, measure_singleton]
  have e1 : ∫ t in (0 : ℝ)..a, cσ p e u v w t =
      p.σf * a - (E u - Real.log p.x₀) / (p.γ * p.K) := by
    have hEc := hE.continuous hp.hσ
    have hNc : (w ⁻¹' B).Countable := hE.countable.preimage h.strictMono.injective
    have := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
      (fun t => p.σf * t - E (w t) / (p.γ * p.K)) (cσ p e u v w) ha.1 hNc
      ((by fun_prop : Continuous fun t => p.σf * t).sub
        ((hEc.comp h.cont).div_const _)).continuousOn (fun t ht => ?_) (hi 0 a)
    · rw [this, hau, h.run.zero, hE.init]
      ring
    · have hwt : w t ≤ u := hau ▸ (h.strictMono.monotone ht.1.2.le)
      have ht0 : 0 ≤ w t := h.run.zero ▸ (h.strictMono.monotone ht.1.1.le)
      have h1 := h.run.deriv t ⟨ht.1.1, ht.1.2.trans_le ha.2⟩
      have h2 := (hE.deriv (w t) ht.2).comp t h1
      refine (((hasDerivAt_id' t).const_mul p.σf).sub (h2.div_const (p.γ * p.K))).congr_deriv ?_
      rw [crv_of_le hwt]
      simp only [cσ, rate, ite_eq_left hwt]
      by_cases he : e (w t) = 0
      · simp [he]
      · rw [hE.touch _ ht0 he]
        field_simp
  have e2 : ∫ t in a..b, cσ p e u v w t = p.σs * (b - a) := by
    rw [show p.σs * (b - a) = ∫ _ in a..b, p.σs by simp [mul_comm]]
    refine intervalIntegral.integral_congr_ae ?_
    refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le hab] at ht
    have h1 : ¬ w t ≤ u := not_le.2 (hau ▸ h.strictMono ht.1)
    have h2 : w t ≤ v := hbv ▸ h.strictMono.monotone ht.2
    simp only [cσ, rate, ite_eq_right h1, ite_eq_left h2]
    ring
  have e3 : ∫ t in b..p.T, cσ p e u v w t = p.σf * (p.T - b) := by
    rw [show p.σf * (p.T - b) = ∫ _ in b..p.T, p.σf by simp [mul_comm]]
    refine intervalIntegral.integral_congr_ae ?_
    refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le hb.2] at ht
    have h2 : ¬ w t ≤ v := not_le.2 (hbv ▸ h.strictMono ht.1)
    have h1 : ¬ w t ≤ u := fun h3 => h2 (h3.trans huv)
    simp only [cσ, rate, ite_eq_right h1, ite_eq_right h2]
    ring
  have e4 := h.run.time_eq hγ hDc ha.1 hab hb.2
  rw [hau, hbv, lP_crv E _ _ _ huv le_rfl] at e4
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a p.T),
    ← intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b p.T), e1, e2, e3, bud, e4]
  field_simp
  ring

/-- The intervention that follows a switching curve. -/
private noncomputable def toIntervention (p : Parameters) (E e : ℝ → ℝ) (u v : ℝ) (w : ℝ → ℝ) :
    Intervention :=
  ⟨cσ p e u v w, cx p E u v w, cy p E u v w,
    finalSusceptible p.σf
      (cx p E u v w p.T) (cy p E u v w p.T)⟩

private theorem admissible (h : CurveRun p E e u v w) (hE : Barrier p E e B) (hp : Std p)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ w p.T)
    (hb : bud p E u v ≤ p.γ * (p.σf - p.σs) * p.τ) (hosp : Bool)
    (hh : hosp = true → ∀ t ∈ Icc 0 p.T, cy p E u v w t ≤ p.K) :
    Admissible p hosp (toIntervention p E e u v w) := by
  have hT : p.T ∈ Icc 0 p.T := ⟨hp.hT.le, le_rfl⟩
  refine ⟨h.cσ_integrable hE hp _ _, Eventually.of_forall fun t => cσ_bounds hE hp t,
    h.controlled hE hp hu huv, fun t ht => h.positive hp ht, ?_, hh, ?_⟩
  · change _ ≤ ∫ t in (0 : ℝ)..p.T, cσ p e u v w t
    rw [h.integral_eq hE hp hu huv hv]
    have : bud p E u v / p.γ ≤ (p.σf - p.σs) * p.τ := by
      rw [div_le_iff₀ hp.hγ]
      linarith
    linarith
  · have h1 := h.positive hp hT
    exact final_exists hp h1.1 h1.2.1 h1.2.2

end CurveRun

/-- The final level decides which admissible intervention is better. -/
private theorem level_le {p : Parameters} (hp : Std p) {ha hb : Bool} {a b : Intervention}
    (h1 : Admissible p ha a) (h2 : Admissible p hb b) :
    a.finalSusceptible ≤ b.finalSusceptible ↔ jOf p a.x a.y p.T ≤ jOf p b.x b.y p.T := by
  have hT : p.T ∈ Icc 0 p.T := ⟨hp.hT.le, le_rfl⟩
  obtain ⟨-, -, -, h3, -, -, h4⟩ := h1
  obtain ⟨-, -, -, h5, -, -, h6⟩ := h2
  rw [final_eq hp (h3 _ hT).1 (h3 _ hT).2.1 (h3 _ hT).2.2 h4,
    final_eq hp (h5 _ hT).1 (h5 _ hT).2.1 (h5 _ hT).2.2 h6]
  exact final_le_iff (hp.hσs.trans_lt hp.hσ) (h3 _ hT).1 (h3 _ hT).2.1 (h5 _ hT).1 (h5 _ hT).2.1

private theorem Admissible.facts {p : Parameters} (hp : Std p) {h : Bool} {a : Intervention}
    (ha : Admissible p h a) : Facts p a.σ a.x a.y :=
  facts_of_trajectory hp.hγ hp.hT ha.1 ha.2.1 ha.2.2.1 fun t ht =>
    ⟨(ha.2.2.2.1 t ht).1, (ha.2.2.2.1 t ht).2.1⟩

/-- The budget of a trajectory as an integral along its curve. -/
private theorem run_budget {p : Parameters} (hp : Std p) {σ x y D : ℝ → ℝ} (h : Facts p σ x y)
    (hpos : ∀ t ∈ Icc 0 p.T, 0 < x t ∧ 0 < y t) (hD : Continuous D)
    (hj : ∀ t ∈ Icc 0 p.T, jOf p x y t = D (wOf p x y t))
    (hr : Run p.γ (p.x₀ + p.y₀) p.σf p.T D (wOf p x y)) :
    p.γ * ∫ t in (0 : ℝ)..p.T, σ t =
      (∫ w in (0 : ℝ)..wOf p x y p.T, lagr (p.x₀ + p.y₀ - w) 0 (xC p.σf w (D w))) -
        (bdry (x p.T) (y p.T) - bdry (x 0) (y 0)) := by
  have hγ := hp.hγ
  have h1 := hr.integral_comp hγ hD le_rfl hp.hT.le le_rfl
    (G := fun w => lagr (p.x₀ + p.y₀ - w) 0 (xC p.σf w (D w))) (by
      rw [hr.zero]
      exact lagr_continuousOn hD fun w hw => hr.pos_curve hp.hT.le hw)
  rw [hr.zero] at h1
  rw [h.budget, ← h1]
  have h2 : ∫ t in (0 : ℝ)..p.T, lagr (p.x₀ + p.y₀ - wOf p x y t) 0
      (xC p.σf (wOf p x y t) (D (wOf p x y t))) *
        (p.γ * yC (p.x₀ + p.y₀) p.σf (wOf p x y t) (D (wOf p x y t))) =
      p.γ * ∫ t in (0 : ℝ)..p.T, dens (x t) (y t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hp.hT.le] at ht
    obtain ⟨h3, h4⟩ := hpos t ht
    rw [← hj t ht, yC_wOf p h3, xC_wOf p h3]
    have h5 : p.x₀ + p.y₀ - wOf p x y t = x t + y t := by unfold wOf; ring
    rw [h5, lagr, dens, add_sub_cancel_left]
    have h6 : x t + y t ≠ 0 := (add_pos h3 h4).ne'
    field_simp
    ring
  rw [h2]
  field_simp

/-- Each admissible intervention above a barrier matches a switching curve at the same final level
and removal, either following it or leaving strict room in the budget and horizon. -/
private theorem dominate {p : Parameters} (hp : Std p) {E e : ℝ → ℝ} {B : Set ℝ}
    (hE : Barrier p E e B) {h : Bool} {a : Intervention} (ha : Admissible p h a)
    (hEa : ∀ t ∈ Icc 0 p.T, E (wOf p a.x a.y t) ≤ jOf p a.x a.y t) :
    ∃ u v w, CurveRun p E e u v w ∧ 0 ≤ u ∧ u ≤ v ∧ v ≤ w p.T ∧
      bud p E u v ≤ p.γ * (p.σf - p.σs) * p.τ ∧
      E u + (p.σf - p.σs) * (v - u) = jOf p a.x a.y p.T ∧ w p.T = wOf p a.x a.y p.T ∧
      (((∀ t ∈ Icc 0 p.T, a.x t = cx p E u v w t ∧ a.y t = cy p E u v w t) ∧
        a.σ =ᵐ[volume.restrict (Icc 0 p.T)] cσ p e u v w) ∨
        (v < w p.T ∧ bud p E u v < p.γ * (p.σf - p.σs) * p.τ)) := by
  have hγ := hp.hγ
  have hT := hp.hT
  have hδ : 0 < p.σf - p.σs := sub_pos.2 hp.hσ
  have h0T : (0 : ℝ) ∈ Icc 0 p.T := ⟨le_rfl, hT.le⟩
  have hTT : p.T ∈ Icc 0 p.T := ⟨hT.le, le_rfl⟩
  have hF := ha.facts hp
  have hpos : ∀ t ∈ Icc 0 p.T, 0 < a.x t ∧ 0 < a.y t := fun t ht =>
    ⟨(ha.2.2.2.1 t ht).1, (ha.2.2.2.1 t ht).2.1⟩
  obtain ⟨D, hD0, hDs, hDj, hDr⟩ := exists_curve hp hF hpos
  have hDc := continuous_of_slope hδ.le hDs
  set W := wOf p a.x a.y p.T with hW
  have hW0 : 0 ≤ W := hDr.nonneg hγ hTT
  have hDE : ∀ w ∈ Icc 0 W, E w ≤ D w := fun w hw => by
    obtain ⟨t, ht, rfl⟩ := hDr.exists_time hT.le hw
    rw [← hDj t ht]
    exact hEa t ht
  have hDp : ∀ w ∈ Icc 0 W, 0 < yC (p.x₀ + p.y₀) p.σf w (D w) := fun w hw =>
    hDr.pos_curve hT.le hw
  have hDt := hDr.time_eq hγ hDc le_rfl hT.le le_rfl
  rw [hDr.zero, sub_zero] at hDt
  obtain ⟨u, v, hu, huv, hvW, hL, hCp, hCt⟩ := exists_switching hp hE hW0 hD0 hDs hDE hDp
  obtain ⟨w, hw⟩ := hE.exists_curveRun hp hu huv
  have hCc := hE.crv_continuous hp.hσ (p.σf - p.σs) u v
  have hwT : w p.T = W := hw.run.end_eq hγ hT.le hCc hW0 hCp (hCt.trans hDt)
  have hCF := hw.facts hE hp hu huv
  have hCpos : ∀ t ∈ Icc 0 p.T, 0 < cx p E u v w t ∧ 0 < cy p E u v w t := fun t ht =>
    ⟨(hw.positive hp ht).1, (hw.positive hp ht).2.1⟩
  have hwo : wOf p (cx p E u v w) (cy p E u v w) = w := funext fun t => CurveRun.wOf_eq t
  have b1 := run_budget hp hF hpos hDc hDj hDr
  have b2 := run_budget hp hCF hCpos hCc
    (fun t _ => by rw [CurveRun.jOf_eq, CurveRun.wOf_eq]) (by rw [hwo]; exact hw.run)
  rw [hwo, hwT] at b2
  have hend : crv E (p.σf - p.σs) u v W = D W := by rw [crv_of_ge huv hvW, hL]
  have hxT : cx p E u v w p.T = a.x p.T := by
    rw [cx, hwT, hend, hW, ← hDj _ hTT, xC_wOf p (hpos _ hTT).1]
  have hyT : cy p E u v w p.T = a.y p.T := by
    rw [cy, hwT, hend, hW, ← hDj _ hTT, yC_wOf p (hpos _ hTT).1]
  have hinit : ∀ {σ x y : ℝ → ℝ}, ControlledTrajectory p σ x y → x 0 = p.x₀ ∧ y 0 = p.y₀ :=
    fun h => by simpa using h.2.2.2.2 0 h0T
  have hx0 : cx p E u v w 0 = a.x 0 := by
    rw [(hinit (hw.controlled hE hp hu huv)).1, (hinit ha.2.2.1).1]
  have hy0 : cy p E u v w 0 = a.y 0 := by
    rw [(hinit (hw.controlled hE hp hu huv)).2, (hinit ha.2.2.1).2]
  rw [hxT, hyT, hx0, hy0, hw.integral_eq hE hp hu huv (hvW.trans_eq hwT.symm)] at b2
  have hba := ha.2.2.2.2.1
  have hba' : p.γ * (p.σs * p.τ + p.σf * (p.T - p.τ)) ≤ p.γ * ∫ t in (0 : ℝ)..p.T, a.σ t :=
    mul_le_mul_of_nonneg_left hba hγ.le
  have hb2 : p.γ * (p.σf * p.T - bud p E u v / p.γ) = p.γ * p.σf * p.T - bud p E u v := by
    field_simp
  rw [hb2] at b2
  by_cases heq : ∀ q ∈ Icc 0 W, D q = crv E (p.σf - p.σs) u v q
  · have hint : ∫ q in (0 : ℝ)..W, lagr (p.x₀ + p.y₀ - q) 0 (xC p.σf q (D q)) =
        ∫ q in (0 : ℝ)..W, lagr (p.x₀ + p.y₀ - q) 0
          (xC p.σf q (crv E (p.σf - p.σs) u v q)) :=
      intervalIntegral.integral_congr fun q hq => by
        rw [uIcc_of_le hW0] at hq
        simp only [heq q hq]
    have hwt : ∀ t ∈ Icc 0 p.T, wOf p a.x a.y t = w t := fun t ht => by
      refine hDr.eq_of_eqOn hw.run hγ hDc hCc ht fun q hq => heq q ⟨hq.1, hq.2.trans ?_⟩
      exact (hDr.strictMonoOn hγ).monotoneOn ht hTT ht.2
    have hjt : ∀ t ∈ Icc 0 p.T, jOf p a.x a.y t = crv E (p.σf - p.σs) u v (w t) := fun t ht => by
      rw [hDj t ht, hwt t ht]
      refine heq _ ⟨?_, ?_⟩
      · rw [← hwt t ht]
        exact hDr.nonneg hγ ht
      · rw [← hwT]
        exact hw.strictMono.monotone ht.2
    have hxy : ∀ t ∈ Icc 0 p.T, a.x t = cx p E u v w t ∧ a.y t = cy p E u v w t := fun t ht => by
      constructor
      · rw [cx, ← hjt t ht, ← hwt t ht, xC_wOf p (hpos t ht).1]
      · rw [cy, ← hjt t ht, ← hwt t ht, yC_wOf p (hpos t ht).1]
    refine ⟨u, v, w, hw, hu, huv, hvW.trans_eq hwT.symm, by linarith, hL.trans (hDj _ hTT).symm,
      hwT, Or.inl ⟨hxy, ?_⟩⟩
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    have hn : ∀ c : ℝ, ∀ᵐ t : ℝ, t ≠ c := fun c => by simp [ae_iff, measure_singleton]
    filter_upwards [hF.derivJ, hCF.derivJ, hn 0, hn p.T] with t h1 h2 h3 h4 ht
    have ht' : t ∈ Ioo 0 p.T := ⟨lt_of_le_of_ne ht.1 (Ne.symm h3), lt_of_le_of_ne ht.2 h4⟩
    have h5 : jOf p a.x a.y =ᶠ[𝓝 t] jOf p (cx p E u v w) (cy p E u v w) := by
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with r hr
      rw [hjt r (Ioo_subset_Icc_self hr), CurveRun.jOf_eq]
    have h6 := (h1 ht').unique ((h2 ht').congr_of_eventuallyEq h5)
    rw [← (hxy t ht).2] at h6
    have h7 := mul_right_cancel₀ (hpos t ht).2.ne' h6
    have h8 := mul_left_cancel₀ hγ.ne' h7
    linarith
  · obtain ⟨h1, h2⟩ := lagr_compare hp hE hD0 hDs hDE hDp hu huv hvW hL hCp hCt heq
    refine ⟨u, v, w, hw, hu, huv, hvW.trans_eq hwT.symm, by linarith, hL.trans (hDj _ hTT).symm,
      hwT, Or.inr ⟨h1.trans_eq hwT.symm, by linarith⟩⟩

/-! ### Perturbation of switching curves -/

/-- Local positivity of the denominator `Y` and continuity of the parametric integral
`z ↦ ∫ r in 0..b z, N z r / Y z r ^ n` with a moving upper endpoint. -/
private theorem param {Y N : ℝ → ℝ → ℝ} {b : ℝ → ℝ} (hY : Continuous fun q : ℝ × ℝ => Y q.1 q.2)
    (hN : Continuous fun q : ℝ × ℝ => N q.1 q.2) (hb : Continuous b) {z₀ : ℝ} (hb0 : 0 ≤ b z₀)
    (hpos : ∀ r ∈ Icc 0 (b z₀), 0 < Y z₀ r) (n : ℕ) :
    (∀ᶠ z in 𝓝 z₀, ∀ r ∈ Icc 0 (b z), 0 < Y z r) ∧
      ContinuousAt (fun z => ∫ r in (0 : ℝ)..b z, N z r / Y z r ^ n) z₀ := by
  have hYc : Continuous fun q : ℝ × ℝ => Y q.1 (b q.1 * q.2) :=
    hY.comp (continuous_fst.prodMk ((hb.comp continuous_fst).mul continuous_snd))
  have hNc : Continuous fun q : ℝ × ℝ => N q.1 (b q.1 * q.2) :=
    hN.comp (continuous_fst.prodMk ((hb.comp continuous_fst).mul continuous_snd))
  have hY0 : ∀ θ ∈ Icc (0 : ℝ) 1, 0 < Y z₀ (b z₀ * θ) := fun θ hθ =>
    hpos _ ⟨mul_nonneg hb0 hθ.1, mul_le_of_le_one_right hb0 hθ.2⟩
  obtain ⟨θ₀, hθ₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    ((hYc.comp (Continuous.prodMk_right z₀)).continuousOn (s := Icc (0 : ℝ) 1))
  set ε := Y z₀ (b z₀ * θ₀) / 2 with hε
  have hε0 : 0 < ε := half_pos (hY0 θ₀ hθ₀)
  have hev : ∀ᶠ z in 𝓝 z₀, ∀ θ ∈ Icc (0 : ℝ) 1, ε < Y z (b z * θ) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ => ?_
    have h1 : ε < Y z₀ (b z₀ * θ) := by
      have : Y z₀ (b z₀ * θ₀) ≤ Y z₀ (b z₀ * θ) := hmin hθ
      linarith
    exact hYc.continuousAt.eventually (lt_mem_nhds h1)
  have hθ : ∀ z, ∀ r ∈ Icc 0 (b z), ∃ θ ∈ Icc (0 : ℝ) 1, r = b z * θ := fun z r hr => by
    rcases (hr.1.trans hr.2).eq_or_lt with h | h
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith [hr.1, hr.2]⟩
    · exact ⟨r / b z, ⟨div_nonneg hr.1 h.le, (div_le_one h).2 hr.2⟩, by field_simp⟩
  refine ⟨hev.mono fun z hz r hr => ?_, ?_⟩
  · obtain ⟨θ, h1, rfl⟩ := hθ z r hr
    exact hε0.trans (hz θ h1)
  · have hc : Continuous fun q : ℝ × ℝ =>
        N q.1 (b q.1 * q.2) / max (Y q.1 (b q.1 * q.2)) ε ^ n :=
      hNc.div ((hYc.max continuous_const).pow n) fun q =>
        (pow_pos (hε0.trans_le (le_max_right _ _)) n).ne'
    have h1 : Continuous fun z => b z *
        ∫ θ in (0 : ℝ)..1, N z (b z * θ) / max (Y z (b z * θ)) ε ^ n :=
      hb.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1)
    refine h1.continuousAt.congr ?_
    filter_upwards [hev] with z hz
    have h2 := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
      (f := fun r => N z r / Y z r ^ n) (b z)
    rw [mul_zero, mul_one] at h2
    rw [← h2]
    congr 1
    refine intervalIntegral.integral_congr fun θ h3 => ?_
    rw [uIcc_of_le zero_le_one] at h3
    simp only [max_eq_left (hz θ h3).le]

/-- Time functional integrated up to an arbitrary removal coordinate `q`. -/
private noncomputable def tim (p : Parameters) (E : ℝ → ℝ) (u v q : ℝ) : ℝ :=
  ∫ w in (0 : ℝ)..q, 1 / yC (p.x₀ + p.y₀) p.σf w (crv E (p.σf - p.σs) u v w)

/-- Room for the hospital constraint after the climb of a switching curve. -/
private def Room (p : Parameters) (E : ℝ → ℝ) (u v L : ℝ) : Prop :=
  (∀ w, E w ≤ L) ∨ ∃ q, v < q ∧ (∀ w ∈ Icc 0 q, E w ≤ L) ∧
    (∀ w ∈ Icc 0 q, 0 < yC (p.x₀ + p.y₀) p.σf w (crv E (p.σf - p.σs) u v w)) ∧
    p.γ * p.T < tim p E u v q

private theorem optimal_level {p : Parameters} (hp : Std p) {h : Bool} {a b : Intervention}
    (ha : Optimal p h a) (hb : Admissible p h b) : jOf p b.x b.y p.T ≤ jOf p a.x a.y p.T :=
  (level_le hp hb ha.1).1 (ha.2 b hb)

/-- A switching curve with room in the budget and in the horizon is not optimal. -/
private theorem improve {p : Parameters} (hp : Std p) {E e : ℝ → ℝ} {B : Set ℝ}
    (hE : Barrier p E e B) {h : Bool} {a : Intervention} (ha : Optimal p h a)
    (hcap : h = true → ∀ w, 0 ≤ w → yC (p.x₀ + p.y₀) p.σf w (E w) ≤ p.K) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u ≤ v) (hlev : jOf p a.x a.y p.T ≤ E u + (p.σf - p.σs) * (v - u))
    (hpos : ∀ w ∈ Icc 0 v, 0 < yC (p.x₀ + p.y₀) p.σf w (crv E (p.σf - p.σs) u v w))
    (hb : bud p E u v < p.γ * (p.σf - p.σs) * p.τ) (ht : tim p E u v v < p.γ * p.T)
    (hr : h = true → Room p E u v (E u + (p.σf - p.σs) * (v - u))) : False := by
  set δ := p.σf - p.σs with hδ'
  set s := p.x₀ + p.y₀ with hs
  have hδ : 0 < δ := sub_pos.2 hp.hσ
  have hEc := hE.continuous hp.hσ
  have hjc : Continuous fun q : ℝ × ℝ => yC s p.σf q.2 (crv E δ u q.1 q.2) := by
    refine (yC_continuous s p.σf).comp (continuous_snd.prodMk ?_)
    fun_prop
  have h1c : Continuous fun _ : ℝ × ℝ => (1 : ℝ) := continuous_const
  have P1 := param (Y := fun z w => yC s p.σf w (crv E δ u z w)) (N := fun _ _ => 1) hjc h1c
    continuous_id (z₀ := v) (hu.trans huv) hpos 1
  have hLp : ∀ r ∈ Icc 0 (v - u), 0 < lY s p.σf δ u (E u) r := fun r hr => by
    have := hpos (u + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rwa [crv_of_mem (by linarith [hr.1]) (by linarith [hr.2]), add_sub_cancel_left] at this
  have P2 := param (Y := fun _ => lY s p.σf δ u (E u)) (N := fun _ _ => 1) (b := fun z => z - u)
    ((lY_continuous_r _ _ _ _ _).comp continuous_snd) h1c (by fun_prop) (z₀ := v)
    (sub_nonneg.2 huv) hLp 1
  have ev1 : ∀ᶠ z in 𝓝 v, tim p E u z z < p.γ * p.T := by
    have := P1.2.eventually (gt_mem_nhds (a := p.γ * p.T) (by simpa [tim] using ht))
    simpa [tim] using this
  have ev2 : ∀ᶠ z in 𝓝 v, bud p E u z < p.γ * δ * p.τ := by
    have hc : ContinuousAt (fun z => bud p E u z) v := by
      have h3 : ContinuousAt (fun z => lP s p.σf δ u (E u) (z - u)) v := by
        simpa [lP] using P2.2
      exact continuousAt_const.add (continuousAt_const.mul h3)
    exact hc.eventually (gt_mem_nhds hb)
  have ev3 : ∀ᶠ z in 𝓝 v, h = true → (∀ w, E w ≤ E u + δ * (v - u)) ∨ ∃ q, z ≤ q ∧
      (∀ w ∈ Icc 0 q, E w ≤ E u + δ * (v - u)) ∧ p.γ * p.T < tim p E u z q ∧
      (∀ w ∈ Icc 0 q, 0 < yC s p.σf w (crv E δ u z w)) := by
    by_cases hh : h = true
    · rcases hr hh with h1 | ⟨q, hvq, h2, h3, h4⟩
      · exact Eventually.of_forall fun _ _ => Or.inl h1
      · have P3 := param (Y := fun z w => yC s p.σf w (crv E δ u z w)) (N := fun _ _ => 1)
          (b := fun _ => q) hjc h1c continuous_const (z₀ := v) (hu.trans (huv.trans hvq.le)) h3 1
        have e1 : ∀ᶠ z in 𝓝 v, p.γ * p.T < tim p E u z q := by
          have := P3.2.eventually (lt_mem_nhds (a := p.γ * p.T) (by simpa [tim] using h4))
          simpa [tim] using this
        filter_upwards [e1, P3.1, gt_mem_nhds hvq] with z h5 h6 h7 _
        exact Or.inr ⟨q, h7.le, h2, h5, h6⟩
    · exact Eventually.of_forall fun _ h1 => absurd h1 hh
  have ev : ∀ᶠ z in 𝓝[>] v, v < z ∧ tim p E u z z < p.γ * p.T ∧ bud p E u z < p.γ * δ * p.τ ∧
      (∀ r ∈ Icc 0 z, 0 < yC s p.σf r (crv E δ u z r)) ∧ (h = true →
      (∀ w, E w ≤ E u + δ * (v - u)) ∨ ∃ q, z ≤ q ∧
      (∀ w ∈ Icc 0 q, E w ≤ E u + δ * (v - u)) ∧ p.γ * p.T < tim p E u z q ∧
      (∀ w ∈ Icc 0 q, 0 < yC s p.σf w (crv E δ u z w))) := by
    filter_upwards [self_mem_nhdsWithin, ev1.filter_mono nhdsWithin_le_nhds,
      ev2.filter_mono nhdsWithin_le_nhds, P1.1.filter_mono nhdsWithin_le_nhds,
      ev3.filter_mono nhdsWithin_le_nhds] with z h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨z, hz, h1, h2, h3, h4⟩ := ev.exists
  have huz : u ≤ z := huv.trans hz.le
  obtain ⟨w, hw⟩ := hE.exists_curveRun hp hu huz
  have hCc := hE.crv_continuous hp.hσ δ u z
  have hT := hp.hT
  have hzT : z ≤ w p.T := hw.run.le_of_time_le hp.hγ hT.le hCc h3 h1.le
  have hTT : p.T ∈ Icc 0 p.T := ⟨hT.le, le_rfl⟩
  have hadm := hw.admissible hE hp hu huz hzT h2.le h fun hh t ht => by
    have hw0 := hw.run.nonneg hp.hγ ht
    have hge : E (w t) ≤ crv E δ u z (w t) := by
      refine hE.crv_ge huz fun _ => ?_
      have hL : E u + δ * (v - u) ≤ E u + δ * (z - u) := by nlinarith
      refine le_trans ?_ hL
      rcases h4 hh with h5 | ⟨q, hzq, h6, h7, h8⟩
      · exact h5 _
      · refine h6 _ ⟨hw0, ?_⟩
        by_contra hlt
        have hlt' : q < w p.T := (not_le.1 hlt).trans_le (hw.strictMono.monotone ht.2)
        exact absurd (hw.run.le_of_time_le hp.hγ hT.le hCc (q := q) h8) (by
          intro h9
          have h10 := hw.run.time_eq hp.hγ hCc le_rfl hT.le le_rfl
          rw [hw.run.zero, sub_zero] at h10
          have h11 : tim p E u z q ≤ ∫ v in (0 : ℝ)..w p.T, 1 / yC s p.σf v (crv E δ u z v) := by
            have hq0 : 0 ≤ q := hu.trans (huz.trans hzq)
            have hYc : Continuous fun v => yC s p.σf v (crv E δ u z v) :=
              (yC_continuous s p.σf).comp (continuous_id.prodMk hCc)
            have hp2 : ∀ v ∈ Icc q (w p.T), 0 < yC s p.σf v (crv E δ u z v) := fun v hv =>
              hw.run.pos_curve hT.le ⟨hq0.trans hv.1, hv.2⟩
            rw [← intervalIntegral.integral_add_adjacent_intervals (inv_int hYc hq0 h8)
              (inv_int hYc hlt'.le hp2), tim]
            have := intervalIntegral.integral_nonneg (μ := volume) hlt'.le fun v hv =>
              (one_div_pos.2 (hp2 v hv)).le
            linarith
          linarith)
    exact ((yC_strictAnti s p.σf (w t)).antitone hge).trans (hcap hh _ hw0)
  have hle := optimal_level hp ha hadm
  have h5 : jOf p (CurveRun.toIntervention p E e u z w).x (CurveRun.toIntervention p E e u z w).y
      p.T = E u + δ * (z - u) := by
    change jOf p (cx p E u z w) (cy p E u z w) p.T = _
    rw [CurveRun.jOf_eq, crv_of_ge huz hzT]
  rw [h5] at hle
  nlinarith

/-- End of the climb that starts at `z` and reaches the level `L`. -/
private noncomputable def endOf (p : Parameters) (E : ℝ → ℝ) (L z : ℝ) : ℝ :=
  z + (L - E z) / (p.σf - p.σs)

private theorem endOf_level {p : Parameters} (hp : Std p) (E : ℝ → ℝ) (L z : ℝ) :
    E z + (p.σf - p.σs) * (endOf p E L z - z) = L := by
  have : p.σf - p.σs ≠ 0 := (sub_pos.2 hp.hσ).ne'
  unfold endOf
  field_simp
  ring

private theorem endOf_eq {p : Parameters} (hp : Std p) {E : ℝ → ℝ} {L u v : ℝ}
    (h : E u + (p.σf - p.σs) * (v - u) = L) : endOf p E L u = v := by
  have h0 : p.σf - p.σs ≠ 0 := (sub_pos.2 hp.hσ).ne'
  unfold endOf
  rw [← h]
  field_simp
  ring

/-- Eventual behaviour of the budget, the duration and the room near a switching curve. -/
private theorem near {p : Parameters} (hp : Std p) {E e : ℝ → ℝ} {B : Set ℝ}
    (hE : Barrier p E e B) {u v L : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hL : E u + (p.σf - p.σs) * (v - u) = L)
    (hpos : ∀ w ∈ Icc 0 v, 0 < yC (p.x₀ + p.y₀) p.σf w (crv E (p.σf - p.σs) u v w)) :
    ContinuousAt (fun z => bud p E z (endOf p E L z)) u ∧
      ContinuousAt (fun z => tim p E z (endOf p E L z) (endOf p E L z)) u ∧
      ContinuousAt (fun z => lW (p.x₀ + p.y₀) p.σf (p.σf - p.σs) z (E z) (endOf p E L z - z)) u ∧
      (∀ᶠ z in 𝓝 u, z < endOf p E L z ∧
        ∀ w ∈ Icc 0 (endOf p E L z),
          0 < yC (p.x₀ + p.y₀) p.σf w (crv E (p.σf - p.σs) z (endOf p E L z) w)) ∧
      (Room p E u v L → ∀ᶠ z in 𝓝 u, Room p E z (endOf p E L z) L) := by
  set δ := p.σf - p.σs with hδ'
  set s := p.x₀ + p.y₀ with hs
  set V := endOf p E L with hV
  have hVu : V u = v := endOf_eq hp hL
  have hδ : 0 < δ := sub_pos.2 hp.hσ
  have hEc := hE.continuous hp.hσ
  have hVc : Continuous V := by
    unfold V endOf
    fun_prop
  have hjc : Continuous fun q : ℝ × ℝ => yC s p.σf q.2 (crv E δ q.1 (V q.1) q.2) := by
    refine (yC_continuous s p.σf).comp (continuous_snd.prodMk ?_)
    fun_prop
  have h1c : Continuous fun _ : ℝ × ℝ => (1 : ℝ) := continuous_const
  have P1 := param (Y := fun z w => yC s p.σf w (crv E δ z (V z) w)) (N := fun _ _ => 1) hjc h1c
    hVc (z₀ := u) (by rw [hVu]; linarith) (by rw [hVu]; exact hpos) 1
  have hlyc : Continuous fun q : ℝ × ℝ => lY s p.σf δ q.1 (E q.1) q.2 :=
    (lY_continuous s p.σf δ).comp (continuous_fst.prodMk
      ((hEc.comp continuous_fst).prodMk continuous_snd))
  have hlxc : Continuous fun q : ℝ × ℝ => p.σf * lX p.σf δ q.1 (E q.1) q.2 - 1 :=
    (continuous_const.mul ((lX_continuous p.σf δ).comp (continuous_fst.prodMk
      ((hEc.comp continuous_fst).prodMk continuous_snd)))).sub continuous_const
  have hLp : ∀ r ∈ Icc 0 (V u - u), 0 < lY s p.σf δ u (E u) r := fun r hr => by
    rw [hVu] at hr
    have := hpos (u + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rwa [crv_of_mem (by linarith [hr.1]) (by linarith [hr.2]), add_sub_cancel_left] at this
  have hl0 : 0 ≤ V u - u := by rw [hVu]; linarith
  have P2 := param (Y := fun z => lY s p.σf δ z (E z)) (N := fun _ _ => 1) hlyc h1c
    (hVc.sub continuous_id) (z₀ := u) hl0 hLp 1
  have P3 := param (Y := fun z => lY s p.σf δ z (E z))
    (N := fun z r => p.σf * lX p.σf δ z (E z) r - 1) hlyc hlxc (hVc.sub continuous_id)
    (z₀ := u) hl0 hLp 2
  refine ⟨?_, ?_, P3.2, ?_, fun hr => ?_⟩
  · have h3 : ContinuousAt (fun z => lP s p.σf δ z (E z) (V z - z)) u := by
      simpa [lP] using P2.2
    have h4 : ContinuousAt (fun z => (E z - Real.log p.x₀) / p.K) u :=
      ((hEc.sub continuous_const).div_const _).continuousAt
    exact h4.add (continuousAt_const.mul h3)
  · simpa [tim] using P1.2
  · have : ∀ᶠ z in 𝓝 u, z < V z :=
      continuousAt_id.eventually_lt hVc.continuousAt (by rw [hVu]; exact huv)
    filter_upwards [this, P1.1] with z h1 h2 using ⟨h1, h2⟩
  · rcases hr with h1 | ⟨q, hvq, h2, h3, h4⟩
    · exact Eventually.of_forall fun _ => Or.inl h1
    · have P4 := param (Y := fun z w => yC s p.σf w (crv E δ z (V z) w)) (N := fun _ _ => 1)
        (b := fun _ => q) hjc h1c continuous_const (z₀ := u) (hu.trans (huv.le.trans hvq.le))
        (by rw [hVu]; exact h3) 1
      have e1 : ∀ᶠ z in 𝓝 u, p.γ * p.T < tim p E z (V z) q := by
        have := P4.2.eventually (lt_mem_nhds (a := p.γ * p.T) (by simpa [tim, hVu] using h4))
        simpa [tim] using this
      have e2 : ∀ᶠ z in 𝓝 u, V z < q :=
        hVc.continuousAt.eventually_lt continuousAt_const (by rwa [hVu])
      filter_upwards [e1, P4.1, e2] with z h5 h6 h7
      exact Or.inr ⟨q, h7, h2, h6, h5⟩

/-! ### The barrier of the hospital constraint -/

/-- The barrier `E`: level until removals `b`, on the capacity line until `m`, then level. -/
private structure Arc (p : Parameters) (E e : ℝ → ℝ) (B : Set ℝ) (b m : ℝ) : Prop where
  bar : Barrier p E e B
  hb : 0 < b
  hbm : b < m
  low : ∀ w ≤ b, E w = Real.log p.x₀
  high : ∀ w, m ≤ w → E w = E m
  on : ∀ w ∈ Icc b m, yC (p.x₀ + p.y₀) p.σf w (E w) = p.K
  hm : p.σf * (p.x₀ + p.y₀ - m - p.K) = 1
  slope : ∀ w ∈ Icc b m, ∀ z ∈ Icc b m, w < z →
    0 < E z - E w ∧ E z - E w < (p.σf - p.σs) * (z - w)
  rate_eq : ∀ w, b < w → w < m → e w = p.σf - 1 / (p.x₀ + p.y₀ - w - p.K)
  rate_low : ∀ w ≤ b, e w = 0
  rate_high : ∀ w, m ≤ w → e w = 0

private theorem clamp_le (b m : ℝ) {a z : ℝ} (haz : a ≤ z) :
    max b (min z m) - max b (min a m) ≤ z - a := by
  rcases min_cases z m with h1 | h1 <;> rcases min_cases a m with h2 | h2 <;>
    rcases max_cases b (min z m) with h3 | h3 <;> rcases max_cases b (min a m) with h4 | h4 <;>
    linarith

private theorem exists_arc {p : Parameters} (hp : Std p) {b : ℝ} (hb : 0 < b)
    (hbK : yC (p.x₀ + p.y₀) p.σf b (Real.log p.x₀) = p.K)
    (hbx : 1 < p.σf * xC p.σf b (Real.log p.x₀)) :
    ∃ E e B, Arc p E e B b (p.x₀ + p.y₀ - p.K - 1 / p.σf) := by
  set s := p.x₀ + p.y₀ with hs
  set f := p.σf with hf
  have hf0 : 0 < f := hp.hσs.trans_lt hp.hσ
  have hK : 0 < p.K := hp.hy₀.trans hp.hK
  set m := s - p.K - 1 / f with hm
  have hxb : xC f b (Real.log p.x₀) = s - b - p.K := by
    unfold yC at hbK
    linarith
  rw [hxb] at hbx
  have hbm : b < m := by
    have : 1 / f < s - b - p.K := by
      rw [div_lt_iff₀ hf0]
      linarith
    linarith
  set Ψ : ℝ → ℝ := fun w => Real.log (s - w - p.K) + f * w with hΨ
  have hx : ∀ w ≤ m, 0 < s - w - p.K := fun w hw => by
    have := one_div_pos.2 hf0
    linarith
  have hΨd : ∀ w ≤ m, HasDerivAt Ψ (f - 1 / (s - w - p.K)) w := fun w hw => by
    have h1 : HasDerivAt (fun w => s - w - p.K) (-1) w := by
      simpa using ((hasDerivAt_id' w).const_sub s).sub_const p.K
    refine ((h1.log (hx w hw).ne').add ((hasDerivAt_id' w).const_mul f)).congr_deriv ?_
    ring
  have hrate : ∀ w, b < w → w < m → 0 < f - 1 / (s - w - p.K) ∧
      f - 1 / (s - w - p.K) < f - p.σs := fun w h1 h2 => by
    have h3 := hx w h2.le
    constructor
    · rw [sub_pos, div_lt_iff₀ h3]
      have : f * (1 / f) = 1 := by field_simp
      nlinarith
    · have h4 : p.σs < 1 / (s - w - p.K) := by
        rw [lt_div_iff₀ h3]
        have h5 : s - w - p.K < 1 := by linarith [hp.hpop]
        nlinarith [hp.hσs, hp.hσs₁]
      linarith
  have hsl : ∀ w ∈ Icc b m, ∀ z ∈ Icc b m, w < z →
      0 < Ψ z - Ψ w ∧ Ψ z - Ψ w < (f - p.σs) * (z - w) := fun w hw z hz hwz => by
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope Ψ (fun w => f - 1 / (s - w - p.K)) hwz
      (fun r hr => (hΨd r (hr.2.trans hz.2)).continuousAt.continuousWithinAt)
      fun r hr => hΨd r (hr.2.le.trans hz.2)
    have h1 := hrate c (hw.1.trans_lt hc.1) (hc.2.trans_le hz.2)
    have h2 : 0 < z - w := sub_pos.2 hwz
    rw [he] at h1
    rw [lt_div_iff₀ h2, zero_mul, div_lt_iff₀ h2] at h1
    exact h1
  set c : ℝ → ℝ := fun w => max b (min w m) with hc
  have hcmem : ∀ w, c w ∈ Icc b m := fun w =>
    ⟨le_max_left _ _, max_le hbm.le (min_le_right _ _)⟩
  have hcm : ∀ a z, a ≤ z → c a ≤ c z ∧ c z - c a ≤ z - a := fun a z haz => by
    refine ⟨max_le_max_left _ (min_le_min_right _ haz), ?_⟩
    exact clamp_le b m haz
  have hcl : ∀ w ≤ b, c w = b := fun w hw => by
    simp only [hc, min_eq_left (hw.trans hbm.le), max_eq_left hw]
  have hcr : ∀ w, m ≤ w → c w = m := fun w hw => by
    simp only [hc, min_eq_right hw, max_eq_right hbm.le]
  have hci : ∀ w ∈ Icc b m, c w = w := fun w hw => by
    simp only [hc, min_eq_left hw.2, max_eq_right hw.1]
  have hΨb : Ψ b = Real.log p.x₀ := by
    simp only [hΨ]
    rw [← hxb, xC, Real.log_exp]
    ring
  have hδ : 0 < f - p.σs := sub_pos.2 hp.hσ
  have hEs : ∀ a z, a ≤ z → 0 ≤ Ψ (c z) - Ψ (c a) ∧
      Ψ (c z) - Ψ (c a) ≤ (f - p.σs) * (z - a) := fun a z haz => by
    obtain ⟨h1, h2⟩ := hcm a z haz
    rcases h1.eq_or_lt with h3 | h3
    · rw [h3, sub_self]
      exact ⟨le_rfl, mul_nonneg hδ.le (sub_nonneg.2 haz)⟩
    · have h4 := hsl _ (hcmem a) _ (hcmem z) h3
      exact ⟨h4.1.le, h4.2.le.trans (mul_le_mul_of_nonneg_left h2 hδ.le)⟩
  have hon : ∀ w ∈ Icc b m, yC s f w (Ψ (c w)) = p.K := fun w hw => by
    rw [hci w hw]
    simp only [yC, xC, hΨ, add_sub_cancel_right]
    rw [Real.exp_log (hx w hw.2)]
    ring
  refine ⟨fun w => Ψ (c w), fun w => if b < w ∧ w < m then f - 1 / (s - w - p.K) else 0,
    {b, m}, ⟨?_, fun a z haz => sub_nonneg.1 (hEs a z haz).1, fun a z haz => (hEs a z haz).2,
      (Set.toFinite _).countable, fun w hw => ?_, ?_, fun w => ?_, fun w _ h1 => ?_⟩, hb, hbm,
    fun w hw => ?_, fun w hw => ?_, hon, ?_, fun w hw z hz hwz => ?_, fun w h1 h2 => ?_,
    fun w hw => ite_eq_right fun h => absurd h.1 (not_lt.2 hw),
    fun w hw => ite_eq_right fun h => absurd h.2 (not_lt.2 hw)⟩
  · simp only [hcl 0 hb.le, hΨb]
  · simp only [mem_insert_iff, mem_singleton_iff, not_or] at hw
    rcases lt_or_gt_of_ne hw.1 with h1 | h1
    · rw [ite_eq_right fun h => lt_asymm h.1 h1]
      refine (hasDerivAt_const w (Ψ b)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h1] with z hz
      rw [hcl z (le_of_lt hz)]
    · rcases lt_or_gt_of_ne hw.2 with h2 | h2
      · rw [ite_eq_left ⟨h1, h2⟩]
        refine (hΨd w h2.le).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds h1 h2] with z hz
        rw [hci z ⟨hz.1.le, hz.2.le⟩]
      · rw [ite_eq_right fun h => lt_asymm h.2 h2]
        refine (hasDerivAt_const w (Ψ m)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds h2] with z hz
        rw [hcr z (le_of_lt hz)]
  · refine Measurable.ite (measurableSet_Ioi.inter measurableSet_Iio) ?_ measurable_const
    fun_prop
  · split_ifs with h
    · have := hrate w h.1 h.2
      exact ⟨this.1.le, this.2.le⟩
    · exact ⟨le_rfl, hδ.le⟩
  · by_cases h : b < w ∧ w < m
    · exact hon w ⟨h.1.le, h.2.le⟩
    · exact absurd (ite_eq_right h) h1
  · simp only [hcl w hw, hΨb]
  · simp only [hcr w hw, hci m ⟨hbm.le, le_rfl⟩]
  · rw [hm]
    field_simp
    ring
  · simp only [hci w hw, hci z hz]
    exact hsl w hw z hz hwz
  · exact ite_eq_left ⟨h1, h2⟩

/-- The trivial barrier. -/
private theorem const_barrier {p : Parameters} (hp : Std p) :
    Barrier p (fun _ => Real.log p.x₀) (fun _ => 0) ∅ :=
  ⟨rfl, monotone_const, fun a b hab => by
    rw [sub_self]
    exact mul_nonneg (sub_pos.2 hp.hσ).le (sub_nonneg.2 hab), countable_empty,
    fun w _ => hasDerivAt_const w _, measurable_const, fun _ => ⟨le_rfl, (sub_pos.2 hp.hσ).le⟩,
    fun _ _ h => absurd rfl h⟩

namespace Arc

variable {p : Parameters} {E e : ℝ → ℝ} {B : Set ℝ} {b m : ℝ}

private theorem x_eq (h : Arc p E e B b m) {w : ℝ} (hw : w ∈ Icc b m) :
    xC p.σf w (E w) = p.x₀ + p.y₀ - w - p.K := by
  have := h.on w hw
  unfold yC at this
  linarith

private theorem fx_ge (h : Arc p E e B b m) (hp : Std p) {w : ℝ} (hw : w ∈ Icc b m) :
    1 ≤ p.σf * xC p.σf w (E w) := by
  rw [h.x_eq hw, ← h.hm]
  have := hw.2
  exact mul_le_mul_of_nonneg_left (by linarith) (hp.hσs.trans hp.hσ.le)

private theorem cap (h : Arc p E e B b m) (hp : Std p) (w : ℝ) :
    yC (p.x₀ + p.y₀) p.σf w (E w) ≤ p.K := by
  rcases le_total w b with h1 | h1
  · have hb : b ∈ Icc b m := ⟨le_rfl, h.hbm.le⟩
    have h2 := yC_shift_le (p.x₀ + p.y₀) p.σf b (E b) (w - b)
    rw [add_sub_cancel, h.on b hb] at h2
    rw [h.low w h1, ← h.low b le_rfl]
    nlinarith [h.fx_ge hp hb]
  · rcases le_total w m with h2 | h2
    · exact (h.on w ⟨h1, h2⟩).le
    · have hm : m ∈ Icc b m := ⟨h.hbm.le, le_rfl⟩
      have h3 := yC_shift_le (p.x₀ + p.y₀) p.σf m (E m) (w - m)
      rw [add_sub_cancel, h.on m hm, h.x_eq hm, h.hm, sub_self, mul_zero, add_zero] at h3
      rwa [h.high w h2]

/-- The capacity constraint keeps the level of a trajectory above the barrier. -/
private theorem le_level (h : Arc p E e B b m) (hp : Std p) {a : Intervention}
    (ha : Admissible p true a) :
    ∀ t ∈ Icc 0 p.T, E (wOf p a.x a.y t) ≤ jOf p a.x a.y t := by
  intro t ht
  have hpos : ∀ t ∈ Icc 0 p.T, 0 < a.x t ∧ 0 < a.y t := fun t ht =>
    ⟨(ha.2.2.2.1 t ht).1, (ha.2.2.2.1 t ht).2.1⟩
  obtain ⟨D, hD0, hDs, hDj, hDr⟩ := exists_curve hp (ha.facts hp) hpos
  have hK := ha.2.2.2.2.2.1 rfl
  have hw0 := hDr.nonneg hp.hγ ht
  set w := wOf p a.x a.y t with hw
  rw [hDj t ht, ← hw]
  have key : ∀ z ∈ Icc b m, z ≤ w → E z ≤ D z := fun z hz hzw => by
    have hTT : p.T ∈ Icc 0 p.T := ⟨hp.hT.le, le_rfl⟩
    obtain ⟨r, hr, hrz⟩ := hDr.exists_time hp.hT.le (v := z) ⟨h.hb.le.trans hz.1, hzw.trans
      ((hDr.strictMonoOn hp.hγ).monotoneOn ht hTT ht.2)⟩
    have h1 := hK r hr
    rw [← yC_wOf p (y := a.y) (hpos r hr).1, hDj r hr, hrz, ← h.on z hz] at h1
    exact (yC_strictAnti _ _ z).le_iff_ge.1 h1
  rcases le_total w b with h1 | h1
  · rw [h.low w h1, ← hD0]
    linarith [(hDs 0 w hw0).1]
  · rcases le_total w m with h2 | h2
    · exact key w ⟨h1, h2⟩ le_rfl
    · rw [h.high w h2]
      have := key m ⟨h.hbm.le, le_rfl⟩ h2
      linarith [(hDs m w h2).1]

end Arc

/-! ### Lines and their positivity -/

/-- Along a climb that starts below susceptible fraction one, `y` decreases. -/
private theorem lY_anti {s f δ u j : ℝ} (hδ : δ ≤ f) (hσ : f - δ < 1) {r q : ℝ} (hrq : r ≤ q)
    (hx : lX f δ u j r ≤ 1) : lY s f δ u j q ≤ lY s f δ u j r := by
  have h1 : lX f δ u j q = lX f δ u j r * Real.exp (-((f - δ) * (q - r))) := by
    unfold lX xC
    rw [← Real.exp_add]
    ring_nf
  have h2 := Real.add_one_le_exp (-((f - δ) * (q - r)))
  have h3 := lX_pos f δ u j r
  rw [lY_eq, lY_eq, h1]
  have h4 : 0 ≤ q - r := sub_nonneg.2 hrq
  have h5 : (f - δ) * (q - r) * lX f δ u j r ≤ 1 * (q - r) := by
    have : (f - δ) * lX f δ u j r ≤ 1 := by nlinarith
    nlinarith
  nlinarith

/-- `y` is concave in the removals at a fixed level: positivity passes to intermediate points. -/
private theorem yC_concave_pos {s f J u v w : ℝ} (hu : 0 < yC s f u J) (hv : 0 < yC s f v J)
    (huw : u ≤ w) (hwv : w ≤ v) : 0 < yC s f w J := by
  have h1 := yC_shift_le s f w J (u - w)
  have h2 := yC_shift_le s f w J (v - w)
  rw [add_sub_cancel] at h1 h2
  rcases le_total 0 (f * xC f w J - 1) with h | h
  · nlinarith
  · nlinarith

private theorem lP_mono {s f δ u j l l' : ℝ} (hl : 0 ≤ l) (hll : l ≤ l')
    (hpos : ∀ r ∈ Icc 0 l', 0 < lY s f δ u j r) : lP s f δ u j l ≤ lP s f δ u j l' ∧
      (l < l' → lP s f δ u j l < lP s f δ u j l') := by
  have hc := lY_continuous_r s f δ u j
  have hp1 : ∀ r ∈ Icc l l', 0 < lY s f δ u j r := fun r hr => hpos r ⟨hl.trans hr.1, hr.2⟩
  have e : lP s f δ u j l' = lP s f δ u j l + ∫ r in l..l', 1 / lY s f δ u j r :=
    (intervalIntegral.integral_add_adjacent_intervals
      (inv_int hc hl fun r hr => hpos r ⟨hr.1, hr.2.trans hll⟩) (inv_int hc hll hp1)).symm
  constructor
  · rw [e]
    have : 0 ≤ ∫ r in l..l', 1 / lY s f δ u j r :=
      intervalIntegral.integral_nonneg hll fun r hr => (one_div_pos.2 (hp1 r hr)).le
    linarith
  · intro h
    have := intervalIntegral.intervalIntegral_pos_of_pos_on (inv_int hc hll hp1)
      (fun r hr => one_div_pos.2 (hp1 r (Ioo_subset_Icc_self hr))) h
    linarith

/-- The time functional is the time along the barrier plus the time of the climb. -/
private theorem tim_split {p : Parameters} (hp : Std p) {E e : ℝ → ℝ} {B : Set ℝ}
    (hE : Barrier p E e B) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hpos : ∀ w ∈ Icc 0 v, 0 < yC (p.x₀ + p.y₀) p.σf w (crv E (p.σf - p.σs) u v w)) :
    tim p E u v v = (∫ w in (0 : ℝ)..u, 1 / yC (p.x₀ + p.y₀) p.σf w (E w)) +
      lP (p.x₀ + p.y₀) p.σf (p.σf - p.σs) u (E u) (v - u) := by
  have hc : Continuous fun w => yC (p.x₀ + p.y₀) p.σf w (crv E (p.σf - p.σs) u v w) :=
    (yC_continuous _ _).comp (continuous_id.prodMk (hE.crv_continuous hp.hσ _ _ _))
  rw [tim, ← intervalIntegral.integral_add_adjacent_intervals
    (inv_int hc hu fun w hw => hpos w ⟨hw.1, hw.2.trans huv⟩)
    (inv_int hc huv fun w hw => hpos w ⟨hu.trans hw.1, hw.2⟩), lP_crv E _ _ _ huv le_rfl]
  congr 1
  refine intervalIntegral.integral_congr fun w hw => ?_
  rw [uIcc_of_le hu] at hw
  simp only [crv_of_le hw.2]

/-- Positivity of a switching curve splits into the barrier and the climb. -/
private theorem pos_split {p : Parameters} {E : ℝ → ℝ} {u v : ℝ} :
    (∀ w ∈ Icc 0 v, 0 < yC (p.x₀ + p.y₀) p.σf w (crv E (p.σf - p.σs) u v w)) → 0 ≤ u → u ≤ v →
      (∀ w ∈ Icc 0 u, 0 < yC (p.x₀ + p.y₀) p.σf w (E w)) ∧
        ∀ r ∈ Icc 0 (v - u), 0 < lY (p.x₀ + p.y₀) p.σf (p.σf - p.σs) u (E u) r := by
  intro h hu huv
  constructor
  · intro w hw
    have := h w ⟨hw.1, hw.2.trans huv⟩
    rwa [crv_of_le hw.2] at this
  · intro r hr
    have := h (u + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rwa [crv_of_mem (by linarith [hr.1]) (by linarith [hr.2]), add_sub_cancel_left] at this

private theorem pos_join {p : Parameters} {E : ℝ → ℝ} {u v : ℝ}
    (h1 : ∀ w ∈ Icc 0 u, 0 < yC (p.x₀ + p.y₀) p.σf w (E w))
    (h2 : ∀ r ∈ Icc 0 (v - u), 0 < lY (p.x₀ + p.y₀) p.σf (p.σf - p.σs) u (E u) r) :
    ∀ w ∈ Icc 0 v, 0 < yC (p.x₀ + p.y₀) p.σf w (crv E (p.σf - p.σs) u v w) := by
  intro w hw
  rcases le_total w u with h | h
  · rw [crv_of_le h]
    exact h1 w ⟨hw.1, h⟩
  · rw [crv_of_mem h hw.2]
    have := h2 (w - u) ⟨sub_nonneg.2 h, by linarith [hw.2]⟩
    simpa [lY] using this

/-! ### Climbs from a constant level -/

private theorem shift_le {s f δ u z j l : ℝ} (hl : 0 ≤ l)
    (hu : ∀ r ∈ Icc 0 l, 0 < lY s f δ u j r) (hz : ∀ r ∈ Icc 0 l, 0 < lY s f δ z j r) :
    lP s f δ u j l - (z - u) * lW s f δ u j l ≤ lP s f δ z j l ∧
      (0 < f → 0 < l → z ≠ u →
        lP s f δ u j l - (z - u) * lW s f δ u j l < lP s f δ z j l) := by
  have h0 := hz 0 ⟨le_rfl, hl⟩
  have h := climb_le (K := lY s f δ z j 0) (l' := l) h0 hl rfl hu hz
    (fun r hr => by rw [sub_self] at hr; rw [le_antisymm hr.2 hr.1])
    (fun r hr => by rw [sub_self] at hr; rw [le_antisymm hr.2 hr.1])
  rw [sub_self, zero_div, add_zero, add_sub_right_comm, add_sub_cancel_right] at h
  exact ⟨h.1, fun h1 h2 h3 => h.2 h1 h2 fun h4 => h3 (add_right_cancel h4)⟩

private theorem primitive_hasDerivAt {g : ℝ → ℝ} {a c r : ℝ} (hg : ContinuousOn g (Icc a c))
    (hr : r ∈ Ioo a c) : HasDerivAt (fun r => ∫ q in a..r, g q) (g r) r := by
  have hsub : uIcc a r ⊆ Icc a c := by
    rw [uIcc_of_le hr.1.le]
    exact Icc_subset_Icc le_rfl hr.2.le
  exact intervalIntegral.integral_hasDerivAt_right ((hg.mono hsub).intervalIntegrable)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Ioo_subset_Icc_self) r hr)
    (hg.continuousAt (Icc_mem_nhds hr.1 hr.2))

private theorem primitive_continuousOn {g : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c)
    (hg : ContinuousOn g (Icc a c)) : ContinuousOn (fun r => ∫ q in a..r, g q) (Icc a c) := by
  have := intervalIntegral.continuousOn_primitive_interval (a := a) (b := c) (f := g) (μ := volume)
    (by rw [uIcc_of_le hac]; exact hg.integrableOn_Icc)
  rwa [uIcc_of_le hac] at this

private theorem lX_hasDerivAt (f δ u j r : ℝ) :
    HasDerivAt (lX f δ u j) (-((f - δ) * lX f δ u j r)) r := by
  have h : HasDerivAt (fun r => j + δ * r - f * (u + r)) (δ * 1 - f * 1) r :=
    (((hasDerivAt_id' r).const_mul δ).const_add j).sub
      (((hasDerivAt_id' r).const_add u).const_mul f)
  refine h.exp.congr_deriv ?_
  unfold lX xC
  ring

private theorem lY_hasDerivAt (s f δ u j r : ℝ) :
    HasDerivAt (lY s f δ u j) (-(1 - (f - δ) * lX f δ u j r)) r := by
  have h : HasDerivAt (fun r => s - (u + r) - lX f δ u j r)
      (-1 - -((f - δ) * lX f δ u j r)) r := by
    refine HasDerivAt.sub ?_ (lX_hasDerivAt f δ u j r)
    simpa using ((hasDerivAt_id' r).const_add u).const_sub s
  exact h.congr_deriv (by ring)

private theorem lX_antitone {f δ u j : ℝ} (hδ : δ ≤ f) : Antitone (lX f δ u j) := fun r q h => by
  unfold lX xC
  refine Real.exp_le_exp.2 ?_
  nlinarith

/-- An earlier climb has the larger integrand in the switching function. -/
private theorem lW_integrand_le {s f δ u z j r : ℝ} (hf : 0 < f) (huz : u < z)
    (hu : 0 < lY s f δ u j r) (hz : 0 < lY s f δ z j r) :
    (f * lX f δ z j r - 1) / lY s f δ z j r ^ 2 ≤ (f * lX f δ u j r - 1) / lY s f δ u j r ^ 2 := by
  have hX : lX f δ z j r < lX f δ u j r := Real.exp_lt_exp.2 (by nlinarith)
  have h1 := yC_shift_le s f (z + r) (j + δ * r) (u - z)
  rw [show z + r + (u - z) = u + r by ring] at h1
  have h2 := yC_shift_le s f (u + r) (j + δ * r) (z - u)
  rw [show u + r + (z - u) = z + r by ring] at h2
  change lY s f δ u j r ≤ lY s f δ z j r + (u - z) * (f * lX f δ z j r - 1) at h1
  change lY s f δ z j r ≤ lY s f δ u j r + (z - u) * (f * lX f δ u j r - 1) at h2
  have hg : f * lX f δ z j r - 1 < f * lX f δ u j r - 1 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rcases le_total 0 (f * lX f δ z j r - 1) with h | h
  · have h3 : lY s f δ u j r ≤ lY s f δ z j r := by nlinarith
    have h4 : lY s f δ u j r ^ 2 ≤ lY s f δ z j r ^ 2 := pow_le_pow_left₀ hu.le h3 2
    exact mul_le_mul hg.le h4 (by positivity) (by linarith)
  · rcases le_total 0 (f * lX f δ u j r - 1) with h' | h'
    · have h5 : 0 ≤ (f * lX f δ u j r - 1) * lY s f δ z j r ^ 2 := mul_nonneg h' (by positivity)
      have h6 : (f * lX f δ z j r - 1) * lY s f δ u j r ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    · have h3 : lY s f δ z j r ≤ lY s f δ u j r := by nlinarith
      have h4 : lY s f δ z j r ^ 2 ≤ lY s f δ u j r ^ 2 := pow_le_pow_left₀ hz.le h3 2
      have h5 : (1 - f * lX f δ u j r) * lY s f δ z j r ^ 2 ≤
          (1 - f * lX f δ z j r) * lY s f δ u j r ^ 2 :=
        mul_le_mul (by linarith) h4 (by positivity) (by linarith)
      linarith

/-- Single crossing: if a later climb already loses time, an earlier climb loses more. -/
private theorem cross {s f δ u z j l : ℝ} (hδ : 0 < δ) (hδf : δ ≤ f) (hl : 0 ≤ l) (huz : u < z)
    (hu : ∀ r ∈ Icc 0 l, 0 < lY s f δ u j r) (hz : ∀ r ∈ Icc 0 l, 0 < lY s f δ z j r)
    (h : 1 / lY s f δ z j 0 ≤ lW s f δ z j l) : 1 / lY s f δ u j 0 < lW s f δ u j l := by
  have hf : 0 < f := hδ.trans_le hδf
  have hc : ∀ {v : ℝ}, (∀ r ∈ Icc 0 l, 0 < lY s f δ v j r) →
      ContinuousOn (fun r => (f * lX f δ v j r - 1) / lY s f δ v j r ^ 2) (Icc 0 l) :=
    fun {v} hv => ((continuous_const.mul (lX_continuous_r f δ v j)).sub
      continuous_const).continuousOn.div ((lY_continuous_r s f δ v j).pow 2).continuousOn
        fun r hr => (pow_pos (hv r hr) 2).ne'
  set A : ℝ → ℝ → ℝ := fun v r => ∫ q in (0 : ℝ)..r,
    (f * lX f δ v j q - 1) / lY s f δ v j q ^ 2 with hA
  have hAc : ∀ {v : ℝ}, (∀ r ∈ Icc 0 l, 0 < lY s f δ v j r) → ContinuousOn (A v) (Icc 0 l) :=
    fun hv => primitive_continuousOn hl (hc hv)
  have hAd : ∀ {v : ℝ}, (∀ r ∈ Icc 0 l, 0 < lY s f δ v j r) → ∀ r ∈ Ioo 0 l,
      HasDerivAt (A v) ((f * lX f δ v j r - 1) / lY s f δ v j r ^ 2) r :=
    fun hv r hr => primitive_hasDerivAt (hc hv) hr
  have hA0 : ∀ v, A v 0 = 0 := fun v => intervalIntegral.integral_same
  have h00 : (0 : ℝ) ∈ Icc 0 l := ⟨le_rfl, hl⟩
  have hz0 : 0 < 1 / lY s f δ z j 0 := one_div_pos.2 (hz 0 h00)
  -- first time at which the later climb breaks even
  obtain ⟨q, hq, hqmin⟩ : ∃ q, IsLeast {r | r ∈ Icc 0 l ∧ 1 / lY s f δ z j 0 ≤ A z r} q := by
    have hcl : IsClosed {r | r ∈ Icc 0 l ∧ 1 / lY s f δ z j 0 ≤ A z r} :=
      (hAc hz).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    exact (isCompact_Icc.of_isClosed_subset hcl fun r hr => hr.1).exists_isLeast
      ⟨l, ⟨hl, le_rfl⟩, h⟩
  have hq0 : 0 < q := by
    refine lt_of_le_of_ne hq.1.1 fun h1 => ?_
    have := hq.2
    rw [← h1, hA0] at this
    linarith
  have hlt : ∀ r ∈ Ico 0 q, A z r < 1 / lY s f δ z j 0 := fun r hr => by
    by_contra h1
    exact absurd (hqmin ⟨⟨hr.1, hr.2.le.trans hq.1.2⟩, not_lt.1 h1⟩) (not_le.2 hr.2)
  have hsub : Icc 0 q ⊆ Icc 0 l := Icc_subset_Icc le_rfl hq.1.2
  have hgz : ∀ r ∈ Ico 0 q, 0 ≤ f * lX f δ z j r - 1 := fun r hr => by
    by_contra h1
    push Not at h1
    have h2 : A z q = A z r + ∫ q in r..q, (f * lX f δ z j q - 1) / lY s f δ z j q ^ 2 :=
      (intervalIntegral.integral_add_adjacent_intervals
        (lW_int hr.1 fun w hw => hz w ⟨hw.1, hw.2.trans (hr.2.le.trans hq.1.2)⟩)
        (lW_int hr.2.le fun w hw => hz w ⟨hr.1.trans hw.1, hw.2.trans hq.1.2⟩)).symm
    have h3 : ∫ q in r..q, (f * lX f δ z j q - 1) / lY s f δ z j q ^ 2 ≤ 0 := by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hr.2.le fun w hw => neg_nonneg.2 ?_
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      have := lX_antitone (u := z) (j := j) hδf hw.1
      nlinarith
    linarith [hlt r hr, hq.2]
  -- the comparison function
  have hinv : ∀ {v : ℝ}, (∀ r ∈ Icc 0 l, 0 < lY s f δ v j r) → ∀ r ∈ Icc 0 l,
      HasDerivAt (fun r => (lY s f δ v j r)⁻¹)
        ((1 - (f - δ) * lX f δ v j r) / lY s f δ v j r ^ 2) r := fun {v} hv r hr => by
    refine ((lY_hasDerivAt s f δ v j r).inv (hv r hr).ne').congr_deriv ?_
    rw [neg_neg]
  set M : ℝ → ℝ → ℝ := fun v r => (lY s f δ v j r)⁻¹ - (lY s f δ v j 0)⁻¹ + A v r with hM
  have hMd : ∀ {v : ℝ}, (∀ r ∈ Icc 0 l, 0 < lY s f δ v j r) → ∀ r ∈ Ioo 0 l,
      HasDerivAt (M v) (δ * lX f δ v j r / lY s f δ v j r ^ 2) r := fun {v} hv r hr => by
    refine (((hinv hv r (Ioo_subset_Icc_self hr)).sub_const _).add (hAd hv r hr)).congr_deriv ?_
    rw [← add_div]
    congr 1
    ring
  have hMc : ∀ {v : ℝ}, (∀ r ∈ Icc 0 l, 0 < lY s f δ v j r) → ContinuousOn (M v) (Icc 0 l) :=
    fun {v} hv => by
      have h1 : ContinuousOn (fun r => (lY s f δ v j r)⁻¹) (Icc 0 l) := fun r hr =>
        (hinv hv r hr).continuousAt.continuousWithinAt
      exact (h1.sub continuousOn_const).add (hAc hv)
  have hM0 : ∀ v, M v 0 = 0 := fun v => by simp only [hM, hA0, sub_self, add_zero]
  have hMnn : ∀ r ∈ Icc 0 l, 0 ≤ M z r := fun r hr => by
    have : MonotoneOn (M z) (Icc 0 l) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 l) (hMc hz) (fun w hw => ?_) fun w hw => ?_
      · rw [interior_Icc] at hw
        exact (hMd hz w hw).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hw
        rw [(hMd hz w hw).deriv]
        have := lX_pos f δ z j w
        positivity
    rw [← hM0 z]
    exact this h00 hr hr.1
  have hY1 : ContinuousOn (fun r => lY s f δ z j r * (lY s f δ u j r)⁻¹) (Icc 0 l) :=
    (lY_continuous_r s f δ z j).continuousOn.mul
      fun r hr => (hinv hu r hr).continuousAt.continuousWithinAt
  have hΩ : StrictMonoOn (fun r => M u r - M z r * (lY s f δ z j r * (lY s f δ u j r)⁻¹))
      (Icc 0 q) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 q)
      (((hMc hu).sub ((hMc hz).mul hY1)).mono hsub) fun r hr => ?_
    rw [interior_Icc] at hr
    have hr' : r ∈ Ioo 0 l := ⟨hr.1, hr.2.trans_le hq.1.2⟩
    have hrc := Ioo_subset_Icc_self hr'
    have hd := (hMd hu r hr').sub ((hMd hz r hr').mul
      ((lY_hasDerivAt s f δ z j r).mul (hinv hu r hrc)))
    change 0 < deriv (M u - M z * (lY s f δ z j * fun r => (lY s f δ u j r)⁻¹)) r
    rw [HasDerivAt.deriv hd, Pi.mul_apply]
    have hy0 := hu r hrc
    have hy1 := hz r hrc
    have hX0 := lX_pos f δ z j r
    have hX : lX f δ z j r < lX f δ u j r := Real.exp_lt_exp.2 (by nlinarith)
    have hg := hgz r ⟨hr.1.le, hr.2⟩
    have hyy : lY s f δ u j r ≤ lY s f δ z j r := by
      have h1 := yC_shift_le s f (z + r) (j + δ * r) (u - z)
      rw [show z + r + (u - z) = u + r by ring] at h1
      change lY s f δ u j r ≤ lY s f δ z j r + (u - z) * (f * lX f δ z j r - 1) at h1
      nlinarith
    have hm0 : 0 ≤ M z r * lY s f δ z j r := mul_nonneg (hMnn r hrc) hy1.le
    have hm1 : M z r * lY s f δ z j r ≤ 1 := by
      have h1 := hlt r ⟨hr.1.le, hr.2⟩
      rw [one_div] at h1
      have h2 : M z r ≤ (lY s f δ z j r)⁻¹ := by
        simp only [hM]
        linarith
      calc _ ≤ (lY s f δ z j r)⁻¹ * lY s f δ z j r := mul_le_mul_of_nonneg_right h2 hy1.le
        _ = 1 := inv_mul_cancel₀ hy1.ne'
    set y0 := lY s f δ u j r
    set y1 := lY s f δ z j r
    set X0 := lX f δ u j r
    set X1 := lX f δ z j r
    set k := M z r with hk
    have hσ : 0 ≤ f - δ := sub_nonneg.2 hδf
    have e : δ * X0 / y0 ^ 2 - (δ * X1 / y1 ^ 2 * (y1 * y0⁻¹) + k * (-(1 - (f - δ) * X1) * y0⁻¹ +
        y1 * ((1 - (f - δ) * X0) / y0 ^ 2))) =
        (y1 * (δ * X0 - k * y1 * (1 - (f - δ) * X0)) -
          y0 * (δ * X1 - k * y1 * (1 - (f - δ) * X1))) / (y1 * y0 ^ 2) := by
      field_simp
      ring
    refine lt_of_lt_of_eq (div_pos ?_ (by positivity : 0 < y1 * y0 ^ 2)) e.symm
    set n := k * y1 with hn
    have h1 : 0 ≤ δ * X1 - n * (1 - (f - δ) * X1) := by
      have h2 : 0 ≤ (f - δ) * X1 * n := by positivity
      rcases le_total 0 (1 - (f - δ) * X1) with h3 | h3
      · nlinarith
      · nlinarith [mul_pos hδ hX0]
    have h2 : δ * X1 - n * (1 - (f - δ) * X1) < δ * X0 - n * (1 - (f - δ) * X0) := by
      have : 0 ≤ n * (f - δ) * (X0 - X1) :=
        mul_nonneg (mul_nonneg hm0 hσ) (sub_nonneg.2 hX.le)
      nlinarith
    have h3 : y0 * (δ * X1 - n * (1 - (f - δ) * X1)) ≤
        y1 * (δ * X1 - n * (1 - (f - δ) * X1)) := mul_le_mul_of_nonneg_right hyy h1
    have h4 := mul_lt_mul_of_pos_left h2 hy1
    linarith
  have hqq : q ∈ Icc 0 q := ⟨hq0.le, le_rfl⟩
  have h1 := hΩ ⟨le_rfl, hq0.le⟩ hqq hq0
  have hAq : 1 / lY s f δ z j 0 ≤ A z q := hq.2
  have hyq0 := hu q hq.1
  have hyq1 := hz q hq.1
  have h2 : (lY s f δ u j 0)⁻¹ < A u q := by
    simp only [hM0, zero_mul, sub_zero] at h1
    have h3 : (lY s f δ u j q)⁻¹ ≤ M z q * (lY s f δ z j q * (lY s f δ u j q)⁻¹) := by
      have h4 : (lY s f δ z j q)⁻¹ ≤ M z q := by
        rw [one_div] at hAq
        simp only [hM]
        linarith
      calc (lY s f δ u j q)⁻¹ = (lY s f δ z j q)⁻¹ * (lY s f δ z j q * (lY s f δ u j q)⁻¹) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
    have h5 : M u q = (lY s f δ u j q)⁻¹ - (lY s f δ u j 0)⁻¹ + A u q := rfl
    linarith
  have hsp : ∀ {v : ℝ}, (∀ r ∈ Icc 0 l, 0 < lY s f δ v j r) → lW s f δ v j l =
      A v q + ∫ r in q..l, (f * lX f δ v j r - 1) / lY s f δ v j r ^ 2 := fun {v} hv =>
    (intervalIntegral.integral_add_adjacent_intervals
      (lW_int hq.1.1 fun w hw => hv w ⟨hw.1, hw.2.trans hq.1.2⟩)
      (lW_int hq.1.2 fun w hw => hv w ⟨hq.1.1.trans hw.1, hw.2⟩)).symm
  have h6 : ∫ r in q..l, (f * lX f δ z j r - 1) / lY s f δ z j r ^ 2 ≤
      ∫ r in q..l, (f * lX f δ u j r - 1) / lY s f δ u j r ^ 2 :=
    intervalIntegral.integral_mono_on hq.1.2
      (lW_int hq.1.2 fun w hw => hz w ⟨hq.1.1.trans hw.1, hw.2⟩)
      (lW_int hq.1.2 fun w hw => hu w ⟨hq.1.1.trans hw.1, hw.2⟩) fun r hr =>
        lW_integrand_le hf huz (hu r ⟨hq.1.1.trans hr.1, hr.2⟩) (hz r ⟨hq.1.1.trans hr.1, hr.2⟩)
  have h7 : A z q = 1 / lY s f δ z j 0 := by
    refine le_antisymm ?_ hAq
    refine ContinuousWithinAt.closure_le (s := Ico 0 q) (f := A z)
      (g := fun _ => 1 / lY s f δ z j 0) ?_ ?_ continuousWithinAt_const fun r hr => (hlt r hr).le
    · rw [closure_Ico hq0.ne]
      exact hqq
    · exact ((hAc hz) q hq.1).mono (Ico_subset_Icc_self.trans hsub)
  rw [hsp hz] at h
  rw [hsp hu, one_div]
  linarith

/-- The duration of a level phase from `c` to `z` followed by a climb of length `l`. -/
private noncomputable def dur (s f δ j l c z : ℝ) : ℝ :=
  (∫ w in c..z, 1 / yC s f w j) + lP s f δ z j l

private theorem lP_hasDerivAt {s f δ u j l : ℝ} (hl : 0 ≤ l)
    (hu : ∀ r ∈ Icc 0 l, 0 < lY s f δ u j r) :
    HasDerivAt (fun z => lP s f δ z j l) (-lW s f δ u j l) u := by
  have hY : Continuous fun q : ℝ × ℝ => lY s f δ q.1 j q.2 :=
    (lY_continuous s f δ).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hN : Continuous fun q : ℝ × ℝ => f * lX f δ q.1 j q.2 - 1 :=
    (continuous_const.mul ((lX_continuous f δ).comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))).sub continuous_const
  have P := param (Y := fun z => lY s f δ z j) (N := fun z r => f * lX f δ z j r - 1)
    (b := fun _ => l) hY hN continuous_const (z₀ := u) hl hu 2
  have hW : ContinuousAt (fun z => lW s f δ z j l) u := P.2
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have h1 := Metric.continuousAt_iff.1 hW c hc
  obtain ⟨ε, hε, h1⟩ := h1
  filter_upwards [P.1, Metric.ball_mem_nhds u hε] with z hz hzu
  have h2 := (shift_le hl hu hz).1
  have h3 := (shift_le hl hz hu).1
  have h4 := h1 hzu
  rw [Real.dist_eq] at h4
  rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  calc _ ≤ (z - u) * (lW s f δ u j l - lW s f δ z j l) := by linarith
    _ ≤ |z - u| * |lW s f δ u j l - lW s f δ z j l| := by
      rw [← abs_mul]
      exact le_abs_self _
    _ ≤ c * |z - u| := by
      rw [mul_comm, abs_sub_comm (lW s f δ u j l)]
      exact mul_le_mul_of_nonneg_right h4.le (abs_nonneg _)

section Quasi

variable {s f δ j l c α β : ℝ}

private theorem lY_between (hα : ∀ r ∈ Icc 0 l, 0 < lY s f δ α j r)
    (hβ : ∀ r ∈ Icc 0 l, 0 < lY s f δ β j r) {z : ℝ} (hz : z ∈ Icc α β) :
    ∀ r ∈ Icc 0 l, 0 < lY s f δ z j r := fun r hr =>
  yC_concave_pos (hα r hr) (hβ r hr) (by linarith [hz.1]) (by linarith [hz.2])

private theorem dur_continuousOn (hα0 : c ≤ α) (hαβ : α ≤ β) (hl : 0 ≤ l)
    (hα : ∀ r ∈ Icc 0 l, 0 < lY s f δ α j r) (hβ : ∀ r ∈ Icc 0 l, 0 < lY s f δ β j r)
    (h0 : ∀ w ∈ Icc c β, 0 < yC s f w j) : ContinuousOn (dur s f δ j l c) (Icc α β) := by
  have hcc : ContinuousOn (fun w => 1 / yC s f w j) (Icc c β) :=
    inv_cont ((yC_continuous s f).comp (continuous_id.prodMk continuous_const)) h0
  exact ((primitive_continuousOn (hα0.trans hαβ) hcc).mono (Icc_subset_Icc hα0 le_rfl)).add
    fun z hz => (lP_hasDerivAt hl (lY_between hα hβ hz)).continuousAt.continuousWithinAt

private theorem dur_hasDerivAt (hα0 : c ≤ α) (hl : 0 ≤ l)
    (hα : ∀ r ∈ Icc 0 l, 0 < lY s f δ α j r) (hβ : ∀ r ∈ Icc 0 l, 0 < lY s f δ β j r)
    (h0 : ∀ w ∈ Icc c β, 0 < yC s f w j) {z : ℝ} (hz : z ∈ Ioo α β) :
    HasDerivAt (dur s f δ j l c) (1 / lY s f δ z j 0 - lW s f δ z j l) z := by
  have hcc : ContinuousOn (fun w => 1 / yC s f w j) (Icc c β) :=
    inv_cont ((yC_continuous s f).comp (continuous_id.prodMk continuous_const)) h0
  have h1 : lY s f δ z j 0 = yC s f z j := by simp [lY]
  rw [h1, sub_eq_add_neg]
  exact (primitive_hasDerivAt hcc ⟨hα0.trans_lt hz.1, hz.2⟩).add
    (lP_hasDerivAt hl (lY_between hα hβ (Ioo_subset_Icc_self hz)))

/-- If a later start is no slower, the duration decreases at the earlier start. -/
private theorem dur_slope (hδ : 0 < δ) (hδf : δ ≤ f) (hα0 : c ≤ α) (hαβ : α < β) (hl : 0 ≤ l)
    (hα : ∀ r ∈ Icc 0 l, 0 < lY s f δ α j r) (hβ : ∀ r ∈ Icc 0 l, 0 < lY s f δ β j r)
    (h0 : ∀ w ∈ Icc c β, 0 < yC s f w j) (h : dur s f δ j l c β ≤ dur s f δ j l c α) :
    1 / lY s f δ α j 0 < lW s f δ α j l := by
  by_contra hge
  push Not at hge
  have : StrictMonoOn (dur s f δ j l c) (Icc α β) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc α β)
      (dur_continuousOn hα0 hαβ.le hl hα hβ h0) fun z hz => ?_
    rw [interior_Icc] at hz
    rw [(dur_hasDerivAt hα0 hl hα hβ h0 hz).deriv, sub_pos]
    by_contra h1
    exact absurd (cross hδ hδf hl hz.1 hα (lY_between hα hβ (Ioo_subset_Icc_self hz))
      (not_lt.1 h1)) (not_lt.2 hge)
  exact absurd (this ⟨le_rfl, hαβ.le⟩ ⟨hαβ.le, le_rfl⟩ hαβ) (not_lt.2 h)

/-- If the duration decreases at the later start, it is smaller there than at the earlier one. -/
private theorem dur_lt (hδ : 0 < δ) (hδf : δ ≤ f) (hα0 : c ≤ α) (hαβ : α < β) (hl : 0 ≤ l)
    (hα : ∀ r ∈ Icc 0 l, 0 < lY s f δ α j r) (hβ : ∀ r ∈ Icc 0 l, 0 < lY s f δ β j r)
    (h0 : ∀ w ∈ Icc c β, 0 < yC s f w j) (h : 1 / lY s f δ β j 0 ≤ lW s f δ β j l) :
    dur s f δ j l c β < dur s f δ j l c α := by
  have : StrictAntiOn (dur s f δ j l c) (Icc α β) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc α β)
      (dur_continuousOn hα0 hαβ.le hl hα hβ h0) fun z hz => ?_
    rw [interior_Icc] at hz
    rw [(dur_hasDerivAt hα0 hl hα hβ h0 hz).deriv, sub_neg]
    exact cross hδ hδf hl hz.2 (lY_between hα hβ (Ioo_subset_Icc_self hz)) hβ h
  exact this ⟨le_rfl, hαβ.le⟩ ⟨hαβ.le, le_rfl⟩ hαβ

end Quasi

/-! ### Comparison of switching curves with a common final level -/

/-- Positivity of a switching curve up to the end of its climb. -/
private def Pos (p : Parameters) (E : ℝ → ℝ) (u v : ℝ) : Prop :=
  ∀ w ∈ Icc 0 v, 0 < yC (p.x₀ + p.y₀) p.σf w (crv E (p.σf - p.σs) u v w)

/-- Rescaled switching function of the climb of a switching curve. -/
private noncomputable def wL (p : Parameters) (E : ℝ → ℝ) (u v : ℝ) : ℝ :=
  lW (p.x₀ + p.y₀) p.σf (p.σf - p.σs) u (E u) (v - u)

/-- Infected fraction on the barrier. -/
private noncomputable def yE (p : Parameters) (E : ℝ → ℝ) (w : ℝ) : ℝ :=
  yC (p.x₀ + p.y₀) p.σf w (E w)

/-- Signs of the switching function decide how the budget and the duration of an earlier curve
`(z, v)` compare with those of a later curve `(z', v')`. -/
private structure Cmp (p : Parameters) (E : ℝ → ℝ) (z v z' v' : ℝ) : Prop where
  bl : 0 ≤ wL p E z' v' → bud p E z' v' < bud p E z v
  tl : 1 / yE p E z' ≤ wL p E z' v' → tim p E z' v' v' < tim p E z v v
  br : wL p E z v ≤ 0 → bud p E z v < bud p E z' v'
  tr : wL p E z v ≤ 1 / yE p E z → tim p E z v v < tim p E z' v' v'

private theorem Cmp.trans {p : Parameters} {E : ℝ → ℝ} {z v z' v' z'' v'' : ℝ}
    (h : Cmp p E z v z' v') (h' : Cmp p E z' v' z'' v'') : Cmp p E z v z'' v'' := by
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · have h2 := h'.bl h1
    exact h2.trans (h.bl (le_of_not_gt fun h3 => lt_asymm h2 (h'.br h3.le)))
  · have h2 := h'.tl h1
    exact h2.trans (h.tl (le_of_not_gt fun h3 => lt_asymm h2 (h'.tr h3.le)))
  · have h2 := h.br h1
    exact h2.trans (h'.br (le_of_not_gt fun h3 => lt_asymm h2 (h.bl h3.le)))
  · have h2 := h.tr h1
    exact h2.trans (h'.tr (le_of_not_gt fun h3 => lt_asymm h2 (h.tl h3.le)))

/-- Rescaled time spent on the barrier until removals `u`. -/
private noncomputable def tE (p : Parameters) (E : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ w in (0 : ℝ)..u, 1 / yE p E w

section Curves

variable {p : Parameters} {E e : ℝ → ℝ} {B : Set ℝ}

private theorem tim_eq (hp : Std p) (hE : Barrier p E e B) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hP : Pos p E u v) : tim p E u v v = tE p E u +
      lP (p.x₀ + p.y₀) p.σf (p.σf - p.σs) u (E u) (v - u) :=
  tim_split hp hE hu huv hP

/-- Shorter climbs from the same point use less budget and less time. -/
private theorem mono_v (hp : Std p) (hE : Barrier p E e B) {u v v' : ℝ} (hu : 0 ≤ u)
    (huv : u ≤ v) (hvv : v ≤ v') (hP : Pos p E u v') : Pos p E u v ∧
      bud p E u v ≤ bud p E u v' ∧ tim p E u v v ≤ tim p E u v' v' ∧
      (v < v' → bud p E u v < bud p E u v' ∧ tim p E u v v < tim p E u v' v') := by
  have hδ : 0 < p.σf - p.σs := sub_pos.2 hp.hσ
  obtain ⟨h1, h2⟩ := pos_split hP hu (huv.trans hvv)
  have hP' : Pos p E u v := pos_join h1 fun r hr => h2 r ⟨hr.1, by linarith [hr.2]⟩
  have h3 := lP_mono (s := p.x₀ + p.y₀) (f := p.σf) (δ := p.σf - p.σs) (u := u) (j := E u)
    (sub_nonneg.2 huv) (sub_le_sub_right hvv u) h2
  rw [tim_eq hp hE hu huv hP', tim_eq hp hE hu (huv.trans hvv) hP]
  unfold bud
  refine ⟨hP', ?_, ?_, fun h => ⟨?_, ?_⟩⟩
  · have := mul_le_mul_of_nonneg_left h3.1 hδ.le
    linarith
  · linarith [h3.1]
  · have := mul_lt_mul_of_pos_left (h3.2 (sub_lt_sub_right h u)) hδ
    linarith
  · linarith [h3.2 (sub_lt_sub_right h u)]

/-- Positivity passes to intermediate switching curves with the same final level. -/
private theorem pos_mid (hp : Std p) (hE : Barrier p E e B) {z v z₁ v₁ z₂ v₂ L : ℝ} (h0 : 0 ≤ z)
    (h1 : z ≤ z₁) (h2 : z₁ ≤ z₂) (hv₂ : z₂ ≤ v₂)
    (hl : E z + (p.σf - p.σs) * (v - z) = L) (hl₁ : E z₁ + (p.σf - p.σs) * (v₁ - z₁) = L)
    (hl₂ : E z₂ + (p.σf - p.σs) * (v₂ - z₂) = L) (hP : Pos p E z v) (hP₂ : Pos p E z₂ v₂) :
    Pos p E z₁ v₁ := by
  have hδ : 0 < p.σf - p.σs := sub_pos.2 hp.hσ
  have hEc := hE.continuous hp.hσ
  intro w hw
  rcases le_total w z₁ with h | h
  · rw [crv_of_le h]
    have := hP₂ w ⟨hw.1, h.trans (h2.trans hv₂)⟩
    rwa [crv_of_le (h.trans h2)] at this
  rw [crv_of_mem h hw.2]
  set δ := p.σf - p.σs with hδ'
  set J := E z₁ + δ * (w - z₁) with hJ
  have hJ1 : E z₁ ≤ J := by
    have := mul_nonneg hδ.le (sub_nonneg.2 h)
    linarith
  have hJL : J ≤ L := by
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right hw.2 z₁) hδ.le
    linarith
  -- the earlier curve reaches the level first
  have hleft : ∃ w₁ ≤ w, 0 < yC (p.x₀ + p.y₀) p.σf w₁ J := by
    have e1 : δ * ((J - E z) / δ) = J - E z := by field_simp
    have h3 : 0 ≤ (J - E z) / δ := div_nonneg (by linarith [hE.mono h1]) hδ.le
    refine ⟨z + (J - E z) / δ, ?_, ?_⟩
    · have h4 := hE.lip z z₁ h1
      refine le_of_mul_le_mul_left ?_ hδ
      linarith
    · have h4 : z + (J - E z) / δ ≤ v := by
        refine le_of_mul_le_mul_left ?_ hδ
        linarith
      have := hP (z + (J - E z) / δ) ⟨by linarith, h4⟩
      rw [crv_of_mem (by linarith) h4, add_sub_cancel_left] at this
      rwa [show E z + (p.σf - p.σs) * ((J - E z) / δ) = J by linarith] at this
  have hright : ∃ w₂, w ≤ w₂ ∧ 0 < yC (p.x₀ + p.y₀) p.σf w₂ J := by
    rcases le_total (E z₂) J with h3 | h3
    · have e1 : δ * ((J - E z₂) / δ) = J - E z₂ := by field_simp
      have h5 : 0 ≤ (J - E z₂) / δ := div_nonneg (by linarith) hδ.le
      refine ⟨z₂ + (J - E z₂) / δ, ?_, ?_⟩
      · have h4 := hE.lip z₁ z₂ h2
        refine le_of_mul_le_mul_left ?_ hδ
        linarith
      · have h4 : z₂ + (J - E z₂) / δ ≤ v₂ := by
          refine le_of_mul_le_mul_left ?_ hδ
          linarith
        have := hP₂ (z₂ + (J - E z₂) / δ) ⟨by linarith, h4⟩
        rw [crv_of_mem (by linarith) h4, add_sub_cancel_left] at this
        rwa [show E z₂ + (p.σf - p.σs) * ((J - E z₂) / δ) = J by linarith] at this
    · obtain ⟨w₂, hw₂, he⟩ := intermediate_value_Icc h2 hEc.continuousOn ⟨hJ1, h3⟩
      refine ⟨w₂, ?_, ?_⟩
      · have h4 := hE.lip z₁ w₂ hw₂.1
        refine le_of_mul_le_mul_left ?_ hδ
        linarith
      · have := hP₂ w₂ ⟨by linarith [hw₂.1], hw₂.2.trans hv₂⟩
        rwa [crv_of_le hw₂.2, he] at this
  obtain ⟨w₁, h3, h4⟩ := hleft
  obtain ⟨w₂, h5, h6⟩ := hright
  exact yC_concave_pos h4 h6 h3 h5

end Curves

namespace Arc

variable {p : Parameters} {E e : ℝ → ℝ} {B : Set ℝ} {b m : ℝ}

/-- Beyond `b` the barrier stays strictly below the climbing lines that start on it. -/
private theorem lt_line (h : Arc p E e B b m) (hp : Std p) {z w : ℝ} (hz : b ≤ z)
    (hzw : z < w) : E w < E z + (p.σf - p.σs) * (w - z) := by
  have hδ : 0 < p.σf - p.σs := sub_pos.2 hp.hσ
  rcases le_total w m with h1 | h1
  · linarith [(h.slope z ⟨hz, hzw.le.trans h1⟩ w ⟨hz.trans hzw.le, h1⟩ hzw).2]
  · rcases lt_or_ge z m with h2 | h2
    · have h3 := (h.slope z ⟨hz, h2.le⟩ m ⟨h.hbm.le, le_rfl⟩ h2).2
      have h4 := mul_le_mul_of_nonneg_left (sub_le_sub_right h1 z) hδ.le
      rw [h.high w h1]
      linarith
    · rw [h.high w h1, h.high z h2]
      have := mul_pos hδ (sub_pos.2 hzw)
      linarith

private theorem lY_le (h : Arc p E e B b m) (hp : Std p) {z r : ℝ} (hz : b ≤ z) (hr : 0 ≤ r) :
    lY (p.x₀ + p.y₀) p.σf (p.σf - p.σs) z (E z) r ≤ p.K ∧
      (0 < r → lY (p.x₀ + p.y₀) p.σf (p.σf - p.σs) z (E z) r < p.K) := by
  have h1 : 0 < r → lY (p.x₀ + p.y₀) p.σf (p.σf - p.σs) z (E z) r < p.K := fun hr' => by
    have h2 := h.lt_line hp hz (w := z + r) (by linarith)
    rw [add_sub_cancel_left] at h2
    exact (yC_strictAnti _ _ _ h2).trans_le (h.cap hp _)
  refine ⟨?_, h1⟩
  rcases hr.eq_or_lt with h2 | h2
  · rw [← h2, lY, mul_zero, add_zero, add_zero]
    exact h.cap hp z
  · exact (h1 h2).le

private theorem lt_lP (h : Arc p E e B b m) (hp : Std p) {z l : ℝ} (hz : b ≤ z) (hl : 0 < l)
    (hpos : ∀ r ∈ Icc 0 l, 0 < lY (p.x₀ + p.y₀) p.σf (p.σf - p.σs) z (E z) r) :
    l / p.K < lP (p.x₀ + p.y₀) p.σf (p.σf - p.σs) z (E z) l := by
  have h1 : ∫ _ in (0 : ℝ)..l, 1 / p.K = l / p.K := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [← h1, lP]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hl
    continuousOn_const (inv_cont (lY_continuous_r _ _ _ _ _) hpos) (fun r hr => ?_)
    ⟨l, ⟨hl.le, le_rfl⟩, ?_⟩
  · exact one_div_le_one_div_of_le (hpos r (Ioc_subset_Icc_self hr)) (h.lY_le hp hz hr.1.le).1
  · exact one_div_lt_one_div_of_lt (hpos l ⟨hl.le, le_rfl⟩) ((h.lY_le hp hz hl.le).2 hl)

private theorem yE_eq (h : Arc p E e B b m) {w : ℝ} (hw : w ∈ Icc b m) : yE p E w = p.K :=
  h.on w hw

private theorem yE_pos (h : Arc p E e B b m) (hp : Std p) {w : ℝ} (hw : w ∈ Icc 0 m) :
    0 < yE p E w := by
  have hK : 0 < p.K := hp.hy₀.trans hp.hK
  rcases le_total w b with h1 | h1
  · have h2 : 0 < yC (p.x₀ + p.y₀) p.σf 0 (E 0) := by
      rw [h.bar.init]
      simp only [yC, xC, mul_zero, sub_zero, Real.exp_log hp.hx₀]
      linarith [hp.hy₀]
    have h3 : 0 < yC (p.x₀ + p.y₀) p.σf b (E b) := by
      rw [h.on b ⟨le_rfl, h.hbm.le⟩]
      exact hK
    rw [h.low 0 h.hb.le] at h2
    rw [h.low b le_rfl] at h3
    rw [yE, h.low w h1]
    exact yC_concave_pos h2 h3 hw.1 h1
  · rw [h.yE_eq ⟨h1, hw.2⟩]
    exact hK

private theorem tE_sub (h : Arc p E e B b m) (hp : Std p) {z z' : ℝ} (hz : z ∈ Icc b m)
    (hz' : z' ∈ Icc b m) (hzz : z ≤ z') : tE p E z' = tE p E z + (z' - z) / p.K := by
  have hYc : Continuous (yE p E) := (yC_continuous _ _).comp
    (continuous_id.prodMk (h.bar.continuous hp.hσ))
  have hz0 : 0 ≤ z := h.hb.le.trans hz.1
  have h1 : ∫ w in z..z', 1 / yE p E w = (z' - z) / p.K := by
    rw [show (z' - z) / p.K = ∫ _ in z..z', 1 / p.K by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
    refine intervalIntegral.integral_congr fun w hw => ?_
    rw [uIcc_of_le hzz] at hw
    simp only [h.yE_eq ⟨hz.1.trans hw.1, hw.2.trans hz'.2⟩]
  rw [← h1, tE, tE, intervalIntegral.integral_add_adjacent_intervals]
  · exact inv_int hYc hz0 fun w hw => h.yE_pos hp ⟨hw.1, hw.2.trans hz.2⟩
  · exact inv_int hYc hzz fun w hw => h.yE_pos hp ⟨hz0.trans hw.1, hw.2.trans hz'.2⟩

/-- Comparison of two switching curves that leave the capacity line. -/
private theorem cmp (h : Arc p E e B b m) (hp : Std p) {z v z' v' : ℝ} (hz : z ∈ Icc b m)
    (hz' : z' ∈ Icc b m) (hzz : z < z') (hv : z ≤ v) (hv' : z' ≤ v')
    (hL : E z + (p.σf - p.σs) * (v - z) = E z' + (p.σf - p.σs) * (v' - z'))
    (hP : Pos p E z v) (hP' : Pos p E z' v') : Cmp p E z v z' v' := by
  have hδ : 0 < p.σf - p.σs := sub_pos.2 hp.hσ
  have hf : 0 < p.σf := hp.hσs.trans_lt hp.hσ
  have hK : 0 < p.K := hp.hy₀.trans hp.hK
  have hz0 : 0 ≤ z := h.hb.le.trans hz.1
  obtain ⟨hq, hq'⟩ := h.slope z hz z' hz' hzz
  have hT := h.tE_sub hp hz hz' hzz.le
  have e1 := tim_eq hp h.bar hz0 hv hP
  have e2 := tim_eq hp h.bar (hz0.trans hzz.le) hv' hP'
  obtain ⟨-, hp1⟩ := pos_split hP hz0 hv
  obtain ⟨-, hp2⟩ := pos_split hP' (hz0.trans hzz.le) hv'
  set δ := p.σf - p.σs with hδ'
  set s := p.x₀ + p.y₀ with hs
  have hll : v' - z' < v - z := lt_of_mul_lt_mul_left (by linarith) hδ.le
  have hd : v < v' := lt_of_mul_lt_mul_left (by linarith) hδ.le
  have c1 := (climb_le (s := s) (f := p.σf) (δ := δ) (K := p.K) hK (sub_nonneg.2 hv) hL hp1 hp2
    (fun r hr => absurd (hr.1.trans hr.2) (by linarith)) fun r hr => by
      have h1 : z' + r ∈ Icc b m := ⟨by linarith [hr.1, hz.1], by linarith [hr.2, hz'.2]⟩
      rw [← h.on _ h1]
      refine (yC_strictAnti _ _ _).antitone ?_
      have := h.bar.lip (z' + r) z' (by linarith [hr.2])
      linarith).2 hf (by linarith) (by linarith)
  have c2 := climb_le (s := s) (f := p.σf) (δ := δ) (K := p.K) hK (sub_nonneg.2 hv') hL.symm hp2
    hp1 (fun r hr => (h.lY_le hp hz.1 hr.1).1) fun r hr => absurd (hr.1.trans hr.2) (by linarith)
  have hk : 0 < 1 / p.K := one_div_pos.2 hK
  have k1 : (v' - z' - (v - z)) / p.K = (v' - z' - (v - z)) * (1 / p.K) := by ring
  have k2 : (v - z - (v' - z')) / p.K = (v - z - (v' - z')) * (1 / p.K) := by ring
  have k3 : (z' - z) / p.K = (z' - z) * (1 / p.K) := by ring
  have k4 : (E z' - Real.log p.x₀) / p.K = (E z - Real.log p.x₀) / p.K +
      δ * ((v - z - (v' - z')) * (1 / p.K)) := by
    rw [show E z' = E z + δ * (v - z - (v' - z')) by linarith]
    ring
  set P := lP s p.σf δ z (E z) (v - z) with hPd
  set P' := lP s p.σf δ z' (E z') (v' - z') with hPd'
  have hWd : wL p E z v = lW s p.σf δ z (E z) (v - z) := rfl
  have hWd' : wL p E z' v' = lW s p.σf δ z' (E z') (v' - z') := rfl
  have b1 : bud p E z v = (E z - Real.log p.x₀) / p.K + δ * P := rfl
  have b2 : bud p E z' v' = (E z' - Real.log p.x₀) / p.K + δ * P' := rfl
  rw [← hWd, k1, show z' + (v' - z') - z - (v - z) = v' - v by ring] at c1
  rw [← hWd', k2, show z + (v - z) - z' - (v' - z') = v - v' by ring] at c2
  rw [k3] at hT
  have hy1 : yE p E z = p.K := h.yE_eq hz
  have hy2 : yE p E z' = p.K := h.yE_eq hz'
  set k := 1 / p.K with hkd
  have hdd : 0 < v' - v := sub_pos.2 hd
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · rw [b1, b2, k4]
    have h2 : (v - z - (v' - z')) * k < P - P' := by
      rcases hv'.eq_or_lt with h3 | h3
      · have h4 := h.lt_lP hp hz.1 (l := v - z) (by linarith) hp1
        have h5 : P' = 0 := by
          rw [hPd', ← h3, sub_self, lP, intervalIntegral.integral_same]
        rw [h5, ← h3, sub_self, sub_zero, sub_zero, hkd, mul_one_div]
        exact h4
      · have h4 := c2.2 hf (sub_pos.2 h3) (by linarith)
        have h5 := mul_nonneg hdd.le h1
        linarith
    have := mul_lt_mul_of_pos_left h2 hδ
    linarith
  · rw [hy2] at h1
    have h0 : z' < v' := by
      refine lt_of_le_of_ne hv' fun h3 => ?_
      rw [hWd', ← h3, sub_self, lW, intervalIntegral.integral_same] at h1
      linarith
    have h4 := c2.2 hf (sub_pos.2 h0) (by linarith)
    have h5 := mul_le_mul_of_nonneg_left h1 hdd.le
    rw [e1, e2, hT]
    linarith
  · rw [b1, b2, k4]
    have h2 : -((v - z - (v' - z')) * k) < P' - P := by
      have h5 := mul_nonneg hdd.le (neg_nonneg.2 h1)
      linarith
    have := mul_lt_mul_of_pos_left h2 hδ
    linarith
  · rw [hy1] at h1
    have h5 := mul_le_mul_of_nonneg_left h1 hdd.le
    rw [e1, e2, hT]
    linarith

/-- For `z < z'` on the capacity line: `wL(z, v) ≤ 0 ≤ wL(z', v')` separates their budgets, and
`wL(z, v) ≤ 1 / K ≤ wL(z', v')` separates their climb end times. -/
private theorem ne_of_sign (h : Arc p E e B b m) (hp : Std p) {z v z' v' : ℝ} (hz : z ∈ Icc b m)
    (hz' : z' ∈ Icc b m) (hzz : z < z') (hv : z ≤ v) (hv' : z' ≤ v') (hP : Pos p E z v)
    (hP' : Pos p E z' v') : (wL p E z v ≤ 0 → 0 ≤ wL p E z' v' → bud p E z v ≠ bud p E z' v') ∧
      (wL p E z v ≤ 1 / p.K → 1 / p.K ≤ wL p E z' v' → tim p E z v v ≠ tim p E z' v' v') := by
  have hδ : 0 < p.σf - p.σs := sub_pos.2 hp.hσ
  have hK : 0 < p.K := hp.hy₀.trans hp.hK
  have hz0 : 0 ≤ z := h.hb.le.trans hz.1
  have hz0' : 0 ≤ z' := hz0.trans hzz.le
  obtain ⟨hq, hq'⟩ := h.slope z hz z' hz' hzz
  have hy1 : yE p E z = p.K := h.yE_eq hz
  have hy2 : yE p E z' = p.K := h.yE_eq hz'
  have hend : ∀ {q : ℝ} (L : ℝ), E q ≤ L → ∃ r, q ≤ r ∧ E q + (p.σf - p.σs) * (r - q) = L :=
    fun {q} L hL => ⟨endOf p E L q, by
      have := div_nonneg (sub_nonneg.2 hL) hδ.le
      unfold endOf
      linarith, endOf_level hp E L q⟩
  rcases le_total (E z' + (p.σf - p.σs) * (v' - z')) (E z + (p.σf - p.σs) * (v - z)) with hL | hL
  · -- cut the climb of the earlier curve
    obtain ⟨r, h1, h2⟩ := hend (q := z) (E z' + (p.σf - p.σs) * (v' - z')) (by
      have := mul_nonneg hδ.le (sub_nonneg.2 hv')
      linarith)
    have h3 : r ≤ v := by
      have : (p.σf - p.σs) * (r - z) ≤ (p.σf - p.σs) * (v - z) := by linarith
      linarith [le_of_mul_le_mul_left this hδ]
    obtain ⟨h4, h5, h6, -⟩ := mono_v hp h.bar hz0 h1 h3 hP
    have h7 := h.cmp hp hz hz' hzz h1 hv' h2 h4 hP'
    rw [← hy2]
    exact ⟨fun _ h8 => ((h7.bl h8).trans_le h5).ne', fun _ h8 => ((h7.tl h8).trans_le h6).ne'⟩
  · set L := E z + (p.σf - p.σs) * (v - z) with hLd
    rcases le_total (E z') L with h0 | h0
    · -- cut the climb of the later curve
      obtain ⟨r, h1, h2⟩ := hend (q := z') L h0
      have h3 : r ≤ v' := by
        have : (p.σf - p.σs) * (r - z') ≤ (p.σf - p.σs) * (v' - z') := by linarith
        linarith [le_of_mul_le_mul_left this hδ]
      obtain ⟨h4, h5, h6, -⟩ := mono_v hp h.bar hz0' h1 h3 hP'
      have h7 := h.cmp hp hz hz' hzz hv h1 h2.symm hP h4
      rw [← hy1]
      exact ⟨fun h8 _ => ((h7.br h8).trans_le h5).ne, fun h8 _ => ((h7.tr h8).trans_le h6).ne⟩
    · -- the later curve starts above the final level of the earlier one
      have hzL : E z ≤ L := by
        have := mul_nonneg hδ.le (sub_nonneg.2 hv)
        linarith
      obtain ⟨q, hqm, hqL⟩ := intermediate_value_Icc hzz.le
        (h.bar.continuous hp.hσ).continuousOn ⟨hzL, h0⟩
      have hqa : q ∈ Icc b m := ⟨hz.1.trans hqm.1, hqm.2.trans hz'.2⟩
      obtain ⟨hs1, hs2⟩ := pos_split hP' hz0' hv'
      have hPq : Pos p E q q := fun w hw => by
        rw [crv_of_le hw.2]
        exact hs1 w ⟨hw.1, hw.2.trans hqm.2⟩
      have hPz : Pos p E z' z' := (mono_v hp h.bar hz0' le_rfl hv' hP').1
      obtain ⟨-, h5, h6, -⟩ := mono_v hp h.bar hz0' le_rfl hv' hP'
      have hb0 : ∀ r, bud p E r r = (E r - Real.log p.x₀) / p.K := fun r => by
        rw [bud, sub_self, lP, intervalIntegral.integral_same, mul_zero, add_zero]
      have ht0 : ∀ r, 0 ≤ r → Pos p E r r → tim p E r r r = tE p E r := fun r hr hPr => by
        rw [tim_eq hp h.bar hr le_rfl hPr, sub_self, lP, intervalIntegral.integral_same, add_zero]
      have hq0 : 0 ≤ q := hz0.trans hqm.1
      have hqz : bud p E q q ≤ bud p E z' z' ∧ tim p E q q q ≤ tim p E z' z' z' := by
        rw [hb0, hb0, ht0 q hq0 hPq, ht0 z' hz0' hPz, h.tE_sub hp hqa hz' hqm.2]
        refine ⟨div_le_div_of_nonneg_right (by linarith) hK.le, ?_⟩
        have := div_nonneg (sub_nonneg.2 hqm.2) hK.le
        linarith
      rcases hqm.1.eq_or_lt with h8 | h8
      · -- the earlier curve does not climb
        have hvz : v = z := by
          have : (p.σf - p.σs) * (v - z) = 0 := by rw [← h8] at hqL; linarith
          rcases mul_eq_zero.1 this with h9 | h9 <;> linarith
        rw [hvz]
        have h9 : bud p E z z < bud p E z' z' := by
          rw [hb0, hb0]
          exact div_lt_div_of_pos_right (by linarith) hK
        have h10 : tim p E z z z < tim p E z' z' z' := by
          rw [ht0 z hz0 (h8 ▸ hPq), ht0 z' hz0' hPz, h.tE_sub hp hz hz' hzz.le]
          have := div_pos (sub_pos.2 hzz) hK
          linarith
        exact ⟨fun _ _ => (h9.trans_le h5).ne, fun _ _ => (h10.trans_le h6).ne⟩
      · have h7 := h.cmp hp hz hqa h8 hv le_rfl (by rw [hqL, sub_self]; linarith) hP hPq
        rw [← hy1]
        exact ⟨fun h9 _ => ((h7.br h9).trans_le (hqz.1.trans h5)).ne,
          fun h9 _ => ((h7.tr h9).trans_le (hqz.2.trans h6)).ne⟩

end Arc

/-! ### Local optimality conditions -/

section Local

variable {p : Parameters} {E e : ℝ → ℝ} {B : Set ℝ}

private theorem yE_continuous (hp : Std p) (hE : Barrier p E e B) : Continuous (yE p E) :=
  (yC_continuous _ _).comp (continuous_id.prodMk (hE.continuous hp.hσ))

private theorem Pos.yE_pos {u v : ℝ} (hP : Pos p E u v) (hu : 0 ≤ u) (huv : u ≤ v) :
    ∀ w ∈ Icc 0 u, 0 < yE p E w :=
  (pos_split hP hu huv).1

/-- Comparison of two switching curves that leave a level part of the barrier. -/
private theorem cmp_const (hp : Std p) (hE : Barrier p E e B) {j α β z v z' v' : ℝ} (hα : 0 ≤ α)
    (hc : ∀ w ∈ Icc α β, E w = j) (hz : z ∈ Icc α β) (hz' : z' ∈ Icc α β) (hzz : z < z')
    (hv : z < v) (hl : v' - z' = v - z) (hP : Pos p E z v) (hP' : Pos p E z' v') :
    Cmp p E z v z' v' := by
  have hδ : 0 < p.σf - p.σs := sub_pos.2 hp.hσ
  have hf : 0 < p.σf := hp.hσs.trans_lt hp.hσ
  have hδf : p.σf - p.σs ≤ p.σf := by linarith [hp.hσs]
  have hz0 : 0 ≤ z := hα.trans hz.1
  have hz0' : 0 ≤ z' := hz0.trans hzz.le
  have hv' : z' ≤ v' := by linarith
  have e1 := tim_eq hp hE hz0 hv.le hP
  have e2 := tim_eq hp hE hz0' hv' hP'
  obtain ⟨-, hp1⟩ := pos_split hP hz0 hv.le
  obtain ⟨hpE, hp2⟩ := pos_split hP' hz0' hv'
  have hYc := yE_continuous hp hE
  have hj : ∀ w ∈ Icc α z', yE p E w = yC (p.x₀ + p.y₀) p.σf w j := fun w hw => by
    rw [yE, hc w ⟨hw.1, hw.2.trans hz'.2⟩]
  have hT : ∀ q ∈ Icc α z', tE p E q = tE p E α +
      ∫ w in α..q, 1 / yC (p.x₀ + p.y₀) p.σf w j := fun q hq => by
    rw [tE, tE, ← intervalIntegral.integral_add_adjacent_intervals
      (inv_int hYc hα fun w hw => hpE w ⟨hw.1, hw.2.trans (hq.1.trans hq.2)⟩)
      (inv_int hYc hq.1 fun w hw => hpE w ⟨hα.trans hw.1, hw.2.trans hq.2⟩)]
    congr 1
    refine intervalIntegral.integral_congr fun w hw => ?_
    rw [uIcc_of_le hq.1] at hw
    simp only [hj w ⟨hw.1, hw.2.trans hq.2⟩]
  rw [hT z ⟨hz.1, hzz.le⟩, hc z hz] at e1
  rw [hT z' ⟨hz'.1, le_rfl⟩, hc z' hz', hl] at e2
  rw [hc z hz] at hp1
  rw [hc z' hz', hl] at hp2
  have hl0 : 0 < v - z := sub_pos.2 hv
  have h0 : ∀ w ∈ Icc α z', 0 < yC (p.x₀ + p.y₀) p.σf w j := fun w hw => by
    rw [← hj w hw]
    exact hpE w ⟨hα.trans hw.1, hw.2⟩
  have hY : ∀ q ∈ Icc α β, yE p E q = lY (p.x₀ + p.y₀) p.σf (p.σf - p.σs) q j 0 := fun q hq => by
    rw [yE, hc q hq, lY, mul_zero, add_zero, add_zero]
  have hW : wL p E z v = lW (p.x₀ + p.y₀) p.σf (p.σf - p.σs) z j (v - z) := by
    rw [wL, hc z hz]
  have hW' : wL p E z' v' = lW (p.x₀ + p.y₀) p.σf (p.σf - p.σs) z' j (v - z) := by
    rw [wL, hc z' hz', hl]
  have s1 := (shift_le hl0.le hp1 hp2).2 hf hl0 hzz.ne'
  have s2 := (shift_le hl0.le hp2 hp1).2 hf hl0 hzz.ne
  have b1 : bud p E z v = (j - Real.log p.x₀) / p.K + (p.σf - p.σs) *
      lP (p.x₀ + p.y₀) p.σf (p.σf - p.σs) z j (v - z) := by rw [bud, hc z hz]
  have b2 : bud p E z' v' = (j - Real.log p.x₀) / p.K + (p.σf - p.σs) *
      lP (p.x₀ + p.y₀) p.σf (p.σf - p.σs) z' j (v - z) := by rw [bud, hc z' hz', hl]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hW'] at h
    rw [b1, b2]
    have h1 := mul_nonneg (sub_nonneg.2 hzz.le) h
    have := mul_lt_mul_of_pos_left (by linarith :
      lP (p.x₀ + p.y₀) p.σf (p.σf - p.σs) z' j (v - z) <
        lP (p.x₀ + p.y₀) p.σf (p.σf - p.σs) z j (v - z)) hδ
    linarith
  · rw [hW', hY z' hz'] at h
    have := dur_lt (c := α) hδ hδf hz.1 hzz hl0.le hp1 hp2 h0 h
    unfold dur at this
    linarith
  · rw [hW] at h
    rw [b1, b2]
    have h1 := mul_nonneg (sub_nonneg.2 hzz.le) (neg_nonneg.2 h)
    have := mul_lt_mul_of_pos_left (by linarith :
      lP (p.x₀ + p.y₀) p.σf (p.σf - p.σs) z j (v - z) <
        lP (p.x₀ + p.y₀) p.σf (p.σf - p.σs) z' j (v - z)) hδ
    linarith
  · rw [hW, hY z hz] at h
    by_contra h1
    have := dur_slope (c := α) hδ hδf hz.1 hzz hl0.le hp1 hp2 h0 (by unfold dur; linarith)
    linarith

/-- Local optimality conditions for the start `u` of the climb of a switching curve. -/
private structure KKT (p : Parameters) (E : ℝ → ℝ) (u v : ℝ) : Prop where
  r1 : 0 < wL p E u v → p.γ * p.T ≤ tim p E u v v
  r2 : wL p E u v ≤ 1 / yE p E u
  l1 : 0 < u → 0 ≤ wL p E u v
  l2 : 0 < u → wL p E u v < 1 / yE p E u → p.γ * (p.σf - p.σs) * p.τ ≤ bud p E u v
  tight : p.γ * p.T ≤ tim p E u v v ∨ p.γ * (p.σf - p.σs) * p.τ ≤ bud p E u v

/-- The local `KKT` conditions determine the start of the climb among feasible competitors
satisfying the directional `Cmp` hypotheses. -/
private theorem KKT.unique {u v z r : ℝ} (h : KKT p E u v) (hz : 0 ≤ z)
    (hb : bud p E z r ≤ p.γ * (p.σf - p.σs) * p.τ) (ht : tim p E z r r ≤ p.γ * p.T)
    (h1 : u < z → Cmp p E u v z r) (h2 : z < u → Cmp p E z r u v) : z = u := by
  rcases lt_trichotomy z u with h3 | h3 | h3
  · have h0 := hz.trans_lt h3
    have h4 := (h2 h3).bl (h.l1 h0)
    have h5 := (h2 h3).tl (not_lt.1 fun h6 => absurd (h.l2 h0 h6) (by linarith))
    rcases h.tight with h6 | h6 <;> linarith
  · exact h3
  · have h4 := (h1 h3).tr h.r2
    have h5 := (h1 h3).br (not_lt.1 fun h6 => absurd (h.r1 h6) (by linarith))
    rcases h.tight with h6 | h6 <;> linarith

private theorem kkt_of_optimal (hp : Std p) (hE : Barrier p E e B) {h : Bool} {a : Intervention}
    (ha : Optimal p h a)
    (hcap : h = true → ∀ w, 0 ≤ w → yC (p.x₀ + p.y₀) p.σf w (E w) ≤ p.K) {u v L : ℝ} (hu : 0 ≤ u)
    (huv : u < v) (hL : E u + (p.σf - p.σs) * (v - u) = L) (hLa : jOf p a.x a.y p.T = L)
    (hP : Pos p E u v) (hb : bud p E u v ≤ p.γ * (p.σf - p.σs) * p.τ)
    (ht : tim p E u v v ≤ p.γ * p.T) (hr : h = true → Room p E u v L)
    (hright : ∀ᶠ z in 𝓝[>] u, z < endOf p E L z → Pos p E z (endOf p E L z) →
      Cmp p E u v z (endOf p E L z))
    (hleft : 0 < u → ∀ᶠ z in 𝓝[<] u, z < endOf p E L z → Pos p E z (endOf p E L z) →
      Cmp p E z (endOf p E L z) u v) : KKT p E u v := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := near hp hE hu huv hL hP
  have hVu : endOf p E L u = v := endOf_eq hp hL
  have hW : ContinuousAt (fun z => wL p E z (endOf p E L z)) u := n3
  have key : ∀ᶠ z in 𝓝 u, 0 ≤ z →
      bud p E z (endOf p E L z) < p.γ * (p.σf - p.σs) * p.τ →
      tim p E z (endOf p E L z) (endOf p E L z) < p.γ * p.T → False := by
    have hroom : ∀ᶠ z in 𝓝 u, h = true → Room p E z (endOf p E L z) L := by
      by_cases hh : h = true
      · exact (n5 (hr hh)).mono fun z hz _ => hz
      · exact Eventually.of_forall fun z h1 => absurd h1 hh
    filter_upwards [n4, hroom] with z h1 h2 h3 h4 h5
    refine improve hp hE ha hcap h3 h1.1.le ?_ h1.2 h4 h5 ?_
    · rw [hLa, endOf_level hp]
    · rw [endOf_level hp]
      exact h2
  have hy0 : 0 < yE p E u := hP.yE_pos hu huv.le u ⟨hu, le_rfl⟩
  have hyc : ContinuousAt (fun z => 1 / yE p E z) u :=
    continuousAt_const.div (yE_continuous hp hE).continuousAt hy0.ne'
  have hyp : ∀ᶠ z in 𝓝 u, 0 < 1 / yE p E z :=
    hyc.eventually (lt_mem_nhds (one_div_pos.2 hy0))
  have hle : ∀ {s : Set ℝ} {q : ℝ → Prop}, (∀ᶠ z in 𝓝 u, q z) → ∀ᶠ z in 𝓝[s] u, q z :=
    fun h => h.filter_mono nhdsWithin_le_nhds
  refine ⟨fun h1 => ?_, ?_, fun h0 => ?_, fun h0 h1 => ?_, ?_⟩
  · by_contra h2
    push Not at h2
    have e1 : ∀ᶠ z in 𝓝 u, 0 < wL p E z (endOf p E L z) :=
      hW.eventually (lt_mem_nhds (by simpa only [hVu] using h1))
    have e2 := n2.eventually (gt_mem_nhds (a := p.γ * p.T) (by simpa only [hVu] using h2))
    have : ∀ᶠ z in 𝓝[>] u, False := by
      filter_upwards [hright, self_mem_nhdsWithin, hle e1, hle e2, hle key, hle n4]
        with z h3 h4 h5 h6 h7 h8
      exact h7 (hu.trans (le_of_lt h4)) (((h3 h8.1 h8.2).bl h5.le).trans_le hb) h6
    obtain ⟨_, h9⟩ := this.exists
    exact h9
  · by_contra h2
    push Not at h2
    have e1 : ∀ᶠ z in 𝓝 u, 1 / yE p E z < wL p E z (endOf p E L z) :=
      hyc.eventually_lt hW (by simpa only [hVu] using h2)
    have : ∀ᶠ z in 𝓝[>] u, False := by
      filter_upwards [hright, self_mem_nhdsWithin, hle e1, hle hyp, hle key, hle n4]
        with z h3 h4 h5 h6 h7 h8
      have h9 := h3 h8.1 h8.2
      exact h7 (hu.trans (le_of_lt h4)) ((h9.bl (h6.trans h5).le).trans_le hb)
        ((h9.tl h5.le).trans_le ht)
    obtain ⟨_, h9⟩ := this.exists
    exact h9
  · by_contra h2
    push Not at h2
    have e1 : ∀ᶠ z in 𝓝 u, wL p E z (endOf p E L z) < 0 :=
      hW.eventually (gt_mem_nhds (by simpa only [hVu] using h2))
    have : ∀ᶠ z in 𝓝[<] u, False := by
      filter_upwards [hleft h0, hle (lt_mem_nhds h0), hle e1, hle hyp, hle key, hle n4]
        with z h3 h4 h5 h6 h7 h8
      have h9 := h3 h8.1 h8.2
      exact h7 h4.le ((h9.br h5.le).trans_le hb) ((h9.tr (h5.trans h6).le).trans_le ht)
    obtain ⟨_, h9⟩ := this.exists
    exact h9
  · by_contra h2
    push Not at h2
    have e1 : ∀ᶠ z in 𝓝 u, wL p E z (endOf p E L z) < 1 / yE p E z :=
      hW.eventually_lt hyc (by simpa only [hVu] using h1)
    have e2 := n1.eventually (gt_mem_nhds (a := p.γ * (p.σf - p.σs) * p.τ)
      (by simpa only [hVu] using h2))
    have : ∀ᶠ z in 𝓝[<] u, False := by
      filter_upwards [hleft h0, hle (lt_mem_nhds h0), hle e1, hle e2, hle key, hle n4]
        with z h3 h4 h5 h6 h7 h8
      exact h7 h4.le h6 (((h3 h8.1 h8.2).tr h5.le).trans_le ht)
    obtain ⟨_, h9⟩ := this.exists
    exact h9
  · by_contra h1
    push Not at h1
    have := key.self_of_nhds
    rw [hVu] at this
    exact this hu h1.2 h1.1

end Local

/-! ### Optimal interventions follow switching curves -/

namespace CurveRun

variable {p : Parameters} {E e : ℝ → ℝ} {B : Set ℝ} {u v : ℝ} {w : ℝ → ℝ}

private theorem tim_run (h : CurveRun p E e u v w) (hE : Barrier p E e B) (hp : Std p) {t : ℝ}
    (ht : t ∈ Icc 0 p.T) : tim p E u v (w t) = p.γ * t := by
  have := h.run.time_eq hp.hγ (hE.crv_continuous hp.hσ _ u v) le_rfl ht.1 ht.2
  rwa [h.run.zero, sub_zero] at this

private theorem pos (h : CurveRun p E e u v w) (hp : Std p) (hv : v ≤ w p.T) : Pos p E u v :=
  fun _ hq => h.run.pos_curve hp.hT.le ⟨hq.1, hq.2.trans hv⟩

private theorem tim_le (h : CurveRun p E e u v w) (hE : Barrier p E e B) (hp : Std p)
    (hv0 : 0 ≤ v) (hv : v ≤ w p.T) : tim p E u v v ≤ p.γ * p.T ∧
      (v < w p.T → tim p E u v v < p.γ * p.T) := by
  obtain ⟨t, ht, rfl⟩ := h.run.exists_time hp.hT.le ⟨hv0, hv⟩
  rw [h.tim_run hE hp ht]
  exact ⟨mul_le_mul_of_nonneg_left ht.2 hp.hγ.le, fun h1 =>
    mul_lt_mul_of_pos_left (h.strictMono.lt_iff_lt.1 h1) hp.hγ⟩

/-- A trajectory that ends off the barrier leaves room for the hospital constraint. -/
private theorem room (h : CurveRun p E e u v w) (hE : Barrier p E e B) (hp : Std p)
    (hv : v ≤ w p.T) {L q₀ : ℝ} (hq : w p.T < q₀) (hL : E q₀ ≤ L) : Room p E u v L := by
  have hTT : p.T ∈ Icc 0 p.T := ⟨hp.hT.le, le_rfl⟩
  have hYc : Continuous fun q => yC (p.x₀ + p.y₀) p.σf q (crv E (p.σf - p.σs) u v q) :=
    (yC_continuous _ _).comp (continuous_id.prodMk (hE.crv_continuous hp.hσ _ _ _))
  have h0 : 0 < yC (p.x₀ + p.y₀) p.σf (w p.T) (crv E (p.σf - p.σs) u v (w p.T)) :=
    h.run.pos p.T hTT
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1
    (hYc.continuousAt.eventually (lt_mem_nhds h0))
  set q := min q₀ (w p.T + ε / 2) with hqd
  have h2 : w p.T < q := lt_min hq (by linarith)
  have h3 : ∀ r ∈ Icc (w p.T) q, 0 < yC (p.x₀ + p.y₀) p.σf r
      (crv E (p.σf - p.σs) u v r) := fun r hr => h1 (by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr.1)]
    have := hr.2.trans (min_le_right _ _)
    linarith)
  have h4 : ∀ r ∈ Icc 0 (w p.T), 0 < yC (p.x₀ + p.y₀) p.σf r
      (crv E (p.σf - p.σs) u v r) := fun r hr => h.run.pos_curve hp.hT.le hr
  have hw0 := h.run.nonneg hp.hγ hTT
  refine Or.inr ⟨q, hv.trans_lt h2, fun r hr => ?_, fun r hr => ?_, ?_⟩
  · exact (hE.mono (hr.2.trans (min_le_left _ _))).trans hL
  · rcases le_total r (w p.T) with h5 | h5
    · exact h4 r ⟨hr.1, h5⟩
    · exact h3 r ⟨h5, hr.2⟩
  · rw [← h.tim_run hE hp hTT, tim, tim, ← intervalIntegral.integral_add_adjacent_intervals
      (inv_int hYc hw0 h4) (inv_int hYc h2.le h3)]
    have := intervalIntegral.intervalIntegral_pos_of_pos_on (inv_int hYc h2.le h3)
      (fun r hr => one_div_pos.2 (h3 r (Ioo_subset_Icc_self hr))) h2
    linarith

/-- Runs along the same switching curve agree on the horizon. -/
private theorem eq_run {w' : ℝ → ℝ} (h : CurveRun p E e u v w) (h' : CurveRun p E e u v w')
    (hE : Barrier p E e B) (hp : Std p) : ∀ t ∈ Icc 0 p.T, w t = w' t := fun _ ht =>
  h.run.eq_of_eqOn h'.run hp.hγ (hE.crv_continuous hp.hσ _ u v) (hE.crv_continuous hp.hσ _ u v)
    ht fun _ _ => rfl

end CurveRun

section Optimality

variable {p : Parameters} {E e : ℝ → ℝ} {B : Set ℝ}

/-- An optimal intervention above a barrier follows a switching curve that exhausts the budget
or climbs until the end of the horizon. -/
private theorem optimal_curve (hp : Std p) (hE : Barrier p E e B) {h : Bool} {a : Intervention}
    (ha : Optimal p h a)
    (hEa : ∀ t ∈ Icc 0 p.T, E (wOf p a.x a.y t) ≤ jOf p a.x a.y t)
    (hcap : h = true → ∀ w, 0 ≤ w → yC (p.x₀ + p.y₀) p.σf w (E w) ≤ p.K)
    (hq : h = true → ∃ q₀, wOf p a.x a.y p.T < q₀ ∧ E q₀ ≤ jOf p a.x a.y p.T) :
    ∃ u v w, CurveRun p E e u v w ∧ 0 ≤ u ∧ u ≤ v ∧ v ≤ w p.T ∧
      bud p E u v ≤ p.γ * (p.σf - p.σs) * p.τ ∧
      E u + (p.σf - p.σs) * (v - u) = jOf p a.x a.y p.T ∧ w p.T = wOf p a.x a.y p.T ∧
      (∀ t ∈ Icc 0 p.T, a.x t = cx p E u v w t ∧ a.y t = cy p E u v w t) ∧
      a.σ =ᵐ[volume.restrict (Icc 0 p.T)] cσ p e u v w ∧
      (h = true → Room p E u v (jOf p a.x a.y p.T)) ∧
      (p.γ * p.T ≤ tim p E u v v ∨ p.γ * (p.σf - p.σs) * p.τ ≤ bud p E u v) := by
  obtain ⟨u, v, w, hw, hu, huv, hv, hb, hL, hwT, hor⟩ := dominate hp hE ha.1 hEa
  have hroom : h = true → Room p E u v (jOf p a.x a.y p.T) := fun hh => by
    obtain ⟨q₀, h1, h2⟩ := hq hh
    exact hw.room hE hp hv (hwT.trans_lt h1) h2
  have htight : p.γ * p.T ≤ tim p E u v v ∨ p.γ * (p.σf - p.σs) * p.τ ≤ bud p E u v := by
    by_contra h1
    push Not at h1
    exact improve hp hE ha hcap hu huv hL.ge (hw.pos hp hv) h1.2 h1.1 fun hh => by
      rw [hL]
      exact hroom hh
  rcases hor with h1 | h1
  · exact ⟨u, v, w, hw, hu, huv, hv, hb, hL, hwT, h1.1, h1.2, hroom, htight⟩
  · have h2 := (hw.tim_le hE hp (hu.trans huv) hv).2 h1.1
    rcases htight with h3 | h3
    · exact absurd h2 (not_lt.2 h3)
    · exact absurd h1.2 (not_lt.2 h3)

/-- An admissible intervention with the optimal final level follows the same curve, when the
start of the climb is determined by feasibility. -/
private theorem same_curve (hp : Std p) (hE : Barrier p E e B) {h : Bool} {b : Intervention}
    (hb : Admissible p h b)
    (hEb : ∀ t ∈ Icc 0 p.T, E (wOf p b.x b.y t) ≤ jOf p b.x b.y t) {u v : ℝ} {w : ℝ → ℝ}
    (hw : CurveRun p E e u v w)
    (hL : E u + (p.σf - p.σs) * (v - u) = jOf p b.x b.y p.T)
    (ht : p.γ * p.T ≤ tim p E u v v ∨ p.γ * (p.σf - p.σs) * p.τ ≤ bud p E u v)
    (hU : ∀ z r, 0 ≤ z → z ≤ r →
      E z + (p.σf - p.σs) * (r - z) = E u + (p.σf - p.σs) * (v - u) → Pos p E z r →
      bud p E z r ≤ p.γ * (p.σf - p.σs) * p.τ → tim p E z r r ≤ p.γ * p.T → z = u) :
    (∀ t ∈ Icc 0 p.T, b.x t = cx p E u v w t ∧ b.y t = cy p E u v w t) ∧
      b.σ =ᵐ[volume.restrict (Icc 0 p.T)] cσ p e u v w := by
  obtain ⟨u', v', w', hw', hu, huv, hv, hb', hL', -, hor⟩ := dominate hp hE hb hEb
  have h1 := hw'.tim_le hE hp (hu.trans huv) hv
  have h2 := hU u' v' hu huv (hL'.trans hL.symm) (hw'.pos hp hv) hb' h1.1
  have h3 : v' = v := by
    rw [← endOf_eq hp hL', ← endOf_eq hp hL, h2]
  subst h2 h3
  rcases hor with h4 | h4
  · have h5 := hw'.eq_run hw hE hp
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [(h4.1 t ht).1, (h4.1 t ht).2, cx, cy, cx, cy, h5 t ht]
      exact ⟨rfl, rfl⟩
    · refine h4.2.trans ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun t ht => by rw [cσ, cσ, h5 t ht]
  · have h5 := h1.2 h4.1
    rcases ht with h6 | h6
    · exact absurd h5 (not_lt.2 h6)
    · exact absurd h4.2 (not_lt.2 h6)

end Optimality

/-! ### Interventions that respect the capacity without the constraint -/

section Unconstrained

variable {p : Parameters}

private theorem Admissible.weaken {h : Bool} {a : Intervention} (ha : Admissible p h a) :
    Admissible p false a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, fun h => absurd h Bool.false_ne_true,
    ha.2.2.2.2.2.2⟩

private theorem above_const (hp : Std p) {h : Bool} {a : Intervention} (ha : Admissible p h a) :
    ∀ t ∈ Icc 0 p.T, Real.log p.x₀ ≤ jOf p a.x a.y t := fun t ht => by
  have := ((ha.facts hp).slope 0 t le_rfl ht.1 ht.2).1
  rw [(ha.facts hp).init] at this
  linarith

/-- An unconstrained optimal control is free, then strict on one interval, then free. -/
private theorem unconstrained_form (hp : Std p) {a : Intervention} (ha : Optimal p false a) :
    ∃ t₁ μ : ℝ, 0 ≤ t₁ ∧ 0 ≤ μ ∧ t₁ + μ ≤ p.T ∧
      a.σ =ᵐ[volume.restrict (Icc 0 p.T)] fourPhaseControl p a.x t₁ t₁ μ := by
  obtain ⟨u, v, w, hw, hu, huv, hv, -, -, -, -, hσ, -, -⟩ := optimal_curve hp (const_barrier hp)
    ha (above_const hp ha.1) (fun h => absurd h Bool.false_ne_true)
    fun h => absurd h Bool.false_ne_true
  obtain ⟨t₁, ht₁, h1⟩ := hw.run.exists_time hp.hT.le ⟨hu, huv.trans hv⟩
  obtain ⟨t₂, ht₂, h2⟩ := hw.run.exists_time hp.hT.le ⟨hu.trans huv, hv⟩
  have h12 : t₁ ≤ t₂ := by
    rw [← hw.strictMono.le_iff_le, h1, h2]
    exact huv
  refine ⟨t₁, t₂ - t₁, ht₁.1, sub_nonneg.2 h12, by linarith [ht₂.2], hσ.trans ?_⟩
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  refine Eventually.of_forall fun t _ => ?_
  have k1 : w t ≤ u ↔ t ≤ t₁ := by
    rw [← h1]
    exact hw.strictMono.le_iff_le
  have k2 : w t ≤ v ↔ t ≤ t₂ := by
    rw [← h2]
    exact hw.strictMono.le_iff_le
  simp only [cσ, rate, fourPhaseControl, k1, k2, add_sub_cancel]
  split_ifs <;> ring

/-- The constrained problem when the unconstrained optimizer respects the capacity. -/
private theorem inactive_case (hp : Std p) {a₀ a : Intervention} (h₀ : Optimal p false a₀)
    (hunique₀ : ∀ b : Intervention, Optimal p false b → SameControl p b a₀)
    (ha : Optimal p true a) (hin : ∀ t ∈ Icc 0 p.T, a₀.y t ≤ p.K) :
    (∀ b : Intervention, Optimal p true b → SameControl p b a₀) ∧
      ∃ t₁ μ : ℝ, 0 ≤ t₁ ∧ 0 ≤ μ ∧ t₁ + μ ≤ p.T ∧
        a.σ =ᵐ[volume.restrict (Icc 0 p.T)] fourPhaseControl p a.x t₁ t₁ μ := by
  have hadm : Admissible p true a₀ := by
    obtain ⟨h1, h2, h3, h4, h5, -, h6⟩ := h₀.1
    exact ⟨h1, h2, h3, h4, h5, fun _ => hin, h6⟩
  have key : ∀ b : Intervention, Optimal p true b → Optimal p false b := fun b hb =>
    ⟨hb.1.weaken, fun c hc => (h₀.2 c hc).trans (hb.2 a₀ hadm)⟩
  exact ⟨fun b hb => hunique₀ b (key b hb), unconstrained_form hp (key a ha)⟩

end Unconstrained

/-! ### The climb starts on the capacity line -/

namespace Arc

variable {p : Parameters} {E e : ℝ → ℝ} {B : Set ℝ} {b m : ℝ}

private theorem crv_eq_const (h : Arc p E e B b m) {u v : ℝ} (hu : u ≤ b) (δ : ℝ) :
    crv (fun _ => Real.log p.x₀) δ u v = crv E δ u v := by
  funext w
  unfold crv
  rw [h.low _ ((min_le_right _ _).trans hu)]

/-- If the climb of the constrained optimizer starts at or before the capacity line, then the
unconstrained optimizer respects the hospital capacity on `[0, T]`. -/
private theorem early_start (hA : Arc p E e B b m) (hp : Std p) {a₀ a : Intervention}
    (h₀ : Optimal p false a₀) (ha : Optimal p true a) {u v : ℝ} {w : ℝ → ℝ}
    (hw : CurveRun p E e u v w) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ w p.T) (hub : u ≤ b)
    (hb : bud p E u v ≤ p.γ * (p.σf - p.σs) * p.τ)
    (hL : E u + (p.σf - p.σs) * (v - u) = jOf p a.x a.y p.T)
    (hy : ∀ t ∈ Icc 0 p.T, a.y t = cy p E u v w t)
    (hroom : Room p E u v (jOf p a.x a.y p.T))
    (ht : p.γ * p.T ≤ tim p E u v v ∨ p.γ * (p.σf - p.σs) * p.τ ≤ bud p E u v) :
    ∀ t ∈ Icc 0 p.T, a₀.y t ≤ p.K := by
  have hδ : 0 < p.σf - p.σs := sub_pos.2 hp.hσ
  have hE := hA.bar
  have hE₀ := const_barrier hp
  have hv0 := hu.trans huv
  have hEu : E u = Real.log p.x₀ := hA.low u hub
  obtain ⟨u₀, v₀, w₀, hw₀, hu₀, huv₀, hv₀, hb₀, hL₀, -, hor⟩ :=
    dominate hp hE₀ h₀.1 (above_const hp h₀.1)
  have hle : jOf p a.x a.y p.T ≤ jOf p a₀.x a₀.y p.T := optimal_level hp h₀ ha.1.weaken
  have hvv : v - u ≤ v₀ - u₀ := by
    rw [← hL, ← hL₀, hEu] at hle
    exact le_of_mul_le_mul_left (by linarith) hδ
  have hP₀ := hw₀.pos hp hv₀
  have htim₀ := hw₀.tim_le hE₀ hp (hu₀.trans huv₀) hv₀
  -- it suffices to identify the two curves
  have fin : crv (fun _ => Real.log p.x₀) (p.σf - p.σs) u₀ v₀ = crv E (p.σf - p.σs) u v →
      ¬ (v₀ < w₀ p.T ∧ bud p (fun _ => Real.log p.x₀) u₀ v₀ < p.γ * (p.σf - p.σs) * p.τ) →
      ∀ t ∈ Icc 0 p.T, a₀.y t ≤ p.K := fun h1 h2 t ht' => by
    rcases hor with h3 | h3
    · have h4 : w₀ t = w t := hw₀.run.eq_of_eqOn hw.run hp.hγ
        (hE₀.crv_continuous hp.hσ _ _ _) (hE.crv_continuous hp.hσ _ _ _) ht'
        fun q _ => by rw [h1]
      rw [(h3.1 t ht').2, cy, h1, h4]
      have h5 := ha.1.2.2.2.2.2.1 rfl t ht'
      rwa [hy t ht'] at h5
    · exact absurd h3 h2
  rcases huv.eq_or_lt with heq | hlt
  · -- no climb at all
    subst heq
    have hflat : crv E (p.σf - p.σs) 0 0 = crv E (p.σf - p.σs) u u := by
      rw [← hA.crv_eq_const hub, ← hA.crv_eq_const hA.hb.le]
      funext q
      simp only [crv]
      rcases le_total q u with h1 | h1 <;> rcases le_total q 0 with h2 | h2 <;>
        simp only [min_eq_left, min_eq_right, max_eq_left, max_self, sub_self, *]
    have hL' : jOf p a.x a.y p.T = Real.log p.x₀ := by
      rw [← hL, hEu]
      ring
    have hβ : p.γ * (p.σf - p.σs) * p.τ ≤ 0 := by
      by_contra h1
      push Not at h1
      have hb0 : bud p E 0 0 = 0 := by
        rw [bud, hA.low 0 hA.hb.le, sub_self, sub_self, lP, intervalIntegral.integral_same]
        ring
      refine improve hp hE ha (fun _ w _ => hA.cap hp w) le_rfl le_rfl ?_ (fun q hq => ?_)
        (hb0.trans_lt h1) ?_ fun _ => ?_
      · rw [hL', hA.low 0 hA.hb.le]
        linarith
      · rw [hflat]
        exact hw.pos hp hv q ⟨hq.1, hq.2.trans hu⟩
      · rw [tim, intervalIntegral.integral_same]
        exact mul_pos hp.hγ hp.hT
      · rw [hA.low 0 hA.hb.le, sub_self, mul_zero, add_zero, ← hL']
        rcases hroom with h2 | ⟨q, h2, h3, h4, h5⟩
        · exact Or.inl h2
        · refine Or.inr ⟨q, hu.trans_lt h2, h3, ?_, ?_⟩
          · rwa [hflat]
          · rwa [tim, hflat]
    have hvu₀ : v₀ = u₀ := by
      by_contra h1
      have h2 : u₀ < v₀ := lt_of_le_of_ne huv₀ (Ne.symm h1)
      have h3 := ((mono_v hp hE₀ hu₀ le_rfl huv₀ hP₀).2.2.2 h2).1
      have h4 : bud p (fun _ => Real.log p.x₀) u₀ u₀ = 0 := by
        rw [bud, sub_self, sub_self, lP, intervalIntegral.integral_same]
        ring
      linarith
    subst hvu₀
    refine fin ?_ fun h1 => ?_
    · rw [← hA.crv_eq_const hub]
      funext q
      simp only [crv]
      rcases le_total q u with h1 | h1 <;> rcases le_total q v₀ with h2 | h2 <;>
        simp only [min_eq_left, min_eq_right, max_eq_left, sub_self, *]
    · have h4 : bud p (fun _ => Real.log p.x₀) v₀ v₀ = 0 := by
        rw [bud, sub_self, sub_self, lP, intervalIntegral.integral_same]
        ring
      linarith [h1.2]
  · have hP := hw.pos hp hv
    have htim := hw.tim_le hE hp hv0 hv
    set L := jOf p a.x a.y p.T with hLd
    have hlen : ∀ z ≤ b, endOf p E L z - z = v - u := fun z hz => by
      have : p.σf - p.σs ≠ 0 := hδ.ne'
      rw [endOf, hA.low z hz, ← hL, hEu]
      field_simp
      ring
    have hK : KKT p E u v := by
      refine kkt_of_optimal hp hE ha (fun _ w _ => hA.cap hp w) hu hlt hL rfl hP hb htim.1
        (fun _ => hroom) ?_ fun h0 => ?_
      · rcases hub.eq_or_lt with h1 | h1
        · filter_upwards [self_mem_nhdsWithin,
            (gt_mem_nhds (h1.trans_lt hA.hbm)).filter_mono nhdsWithin_le_nhds] with z h2 h3 h4 h5
          have h2' : u < z := h2
          exact hA.cmp hp ⟨h1.ge, (h1.trans_lt hA.hbm).le⟩ ⟨h1.ge.trans h2'.le, h3.le⟩ h2' huv
            h4.le (by rw [endOf_level hp, hL]) hP h5
        · filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds h1).filter_mono nhdsWithin_le_nhds]
            with z h2 h3 h4 h5
          have h2' : u < z := h2
          exact cmp_const hp hE le_rfl (β := b) (fun q hq => hA.low q hq.2) ⟨hu, hub⟩
            ⟨hu.trans h2'.le, h3.le⟩ h2' hlt (hlen z h3.le) hP h5
      · filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds h0).filter_mono nhdsWithin_le_nhds]
          with z h2 h3 h4 h5
        have h2' : z < u := h2
        exact cmp_const hp hE le_rfl (β := b) (fun q hq => hA.low q hq.2)
          ⟨h3.le, h2'.le.trans hub⟩ ⟨hu, hub⟩ h2' h4 (hlen z (h2'.le.trans hub)).symm h5 hP
    -- the same conditions hold for the level barrier
    have e1 : wL p (fun _ => Real.log p.x₀) u v = wL p E u v := by rw [wL, wL, hEu]
    have e2 : yE p (fun _ => Real.log p.x₀) u = yE p E u := by rw [yE, yE, hEu]
    have e3 : bud p (fun _ => Real.log p.x₀) u v = bud p E u v := by rw [bud, bud, hEu]
    have e4 : tim p (fun _ => Real.log p.x₀) u v v = tim p E u v v := by
      rw [tim, tim, hA.crv_eq_const hub]
    have hK₀ : KKT p (fun _ => Real.log p.x₀) u v :=
      ⟨by rw [e1, e4]; exact hK.r1, by rw [e1, e2]; exact hK.r2, by rw [e1]; exact hK.l1,
        by rw [e1, e2, e3]; exact hK.l2, by rw [e3, e4]; exact hK.tight⟩
    have hP' : Pos p (fun _ => Real.log p.x₀) u v := by
      rw [Pos, hA.crv_eq_const hub]
      exact hP
    obtain ⟨h1, h2, h3, h4⟩ := mono_v hp hE₀ hu₀ (v := u₀ + (v - u)) (by linarith) (by linarith)
      hP₀
    have huu : u₀ = u := by
      refine hK₀.unique hu₀ (h2.trans hb₀) (h3.trans htim₀.1) (fun h5 => ?_) fun h5 => ?_
      · exact cmp_const hp hE₀ le_rfl (β := u₀) (fun _ _ => rfl) ⟨hu, h5.le⟩ ⟨hu₀, le_rfl⟩ h5 hlt
          (by ring) hP' h1
      · exact cmp_const hp hE₀ le_rfl (β := u) (fun _ _ => rfl) ⟨hu₀, h5.le⟩ ⟨hu, le_rfl⟩ h5
          (by linarith) (by ring) h1 hP'
    subst huu
    rw [add_sub_cancel] at h2 h3 h4
    have hslack : ¬ (tim p (fun _ => Real.log p.x₀) u₀ v v < p.γ * p.T ∧
        bud p (fun _ => Real.log p.x₀) u₀ v < p.γ * (p.σf - p.σs) * p.τ) := fun h5 => by
      rcases hK₀.tight with h6 | h6
      · exact absurd h5.1 (not_lt.2 h6)
      · exact absurd h5.2 (not_lt.2 h6)
    have hvv' : v = v₀ := by
      refine le_antisymm (by linarith) (not_lt.1 fun h5 => ?_)
      exact hslack ⟨(h4 h5).2.trans_le htim₀.1, (h4 h5).1.trans_le hb₀⟩
    subst hvv'
    exact fin (hA.crv_eq_const hub _) fun h5 => hslack ⟨htim₀.2 h5.1, h5.2⟩

end Arc

/-! ### The optimizer leaves the capacity line at a unique point -/

private theorem wL_self (p : Parameters) (E : ℝ → ℝ) (u : ℝ) : wL p E u u = 0 := by
  rw [wL, sub_self, lW, intervalIntegral.integral_same]

private theorem bud_self (p : Parameters) (E : ℝ → ℝ) (u : ℝ) :
    bud p E u u = (E u - Real.log p.x₀) / p.K := by
  rw [bud, sub_self, lP, intervalIntegral.integral_same, mul_zero, add_zero]

namespace Arc

variable {p : Parameters} {E e : ℝ → ℝ} {B : Set ℝ} {b m : ℝ}

/-- Comparison of a curve that leaves the capacity line with any curve of the same level. -/
private theorem cmp_all (h : Arc p E e B b m) (hp : Std p) {u v z r : ℝ} (hu : u ∈ Ioo b m)
    (huv : u ≤ v) (hz : 0 ≤ z) (hzr : z ≤ r)
    (hL : E z + (p.σf - p.σs) * (r - z) = E u + (p.σf - p.σs) * (v - u)) (hP : Pos p E u v)
    (hP' : Pos p E z r) : (u < z → Cmp p E u v z r) ∧ (z < u → Cmp p E z r u v) := by
  have hδ : 0 < p.σf - p.σs := sub_pos.2 hp.hσ
  have hu' : u ∈ Icc b m := ⟨hu.1.le, hu.2.le⟩
  have hu0 : 0 ≤ u := h.hb.le.trans hu.1.le
  constructor
  · intro h1
    rcases le_or_gt z m with h2 | h2
    · exact h.cmp hp hu' ⟨(hu.1.trans h1).le, h2⟩ h1 huv hzr hL.symm hP hP'
    · have hEz : E z = E m := h.high z h2.le
      have hm : m ∈ Icc b m := ⟨h.hbm.le, le_rfl⟩
      have hm0 : 0 ≤ m := hu0.trans hu.2.le
      have hl : E m + (p.σf - p.σs) * (m + (r - z) - m) = E u + (p.σf - p.σs) * (v - u) := by
        rw [← hL, hEz]
        ring
      have hPm : Pos p E m (m + (r - z)) :=
        pos_mid hp h.bar hu0 hu.2.le h2.le hzr rfl hl hL hP hP'
      have h3 := h.cmp hp hu' hm hu.2 huv (by linarith) hl.symm hP hPm
      rcases hzr.eq_or_lt with h4 | h4
      · subst h4
        rw [sub_self, add_zero] at h3 hPm
        have hy := hP'.yE_pos hz le_rfl
        have hbz : bud p E z z = bud p E m m := by rw [bud_self, bud_self, hEz]
        have hyc := yE_continuous hp h.bar
        have htz : tim p E m m m ≤ tim p E z z z := by
          rw [tim_eq hp h.bar hm0 le_rfl hPm, tim_eq hp h.bar hz le_rfl hP', sub_self, sub_self,
            lP, lP, intervalIntegral.integral_same, intervalIntegral.integral_same, tE, tE,
            ← intervalIntegral.integral_add_adjacent_intervals
              (inv_int hyc hm0 fun q hq => hy q ⟨hq.1, hq.2.trans h2.le⟩)
              (inv_int hyc h2.le fun q hq => hy q ⟨hm0.trans hq.1, hq.2⟩)]
          have : 0 ≤ ∫ q in m..z, 1 / yE p E q := intervalIntegral.integral_nonneg h2.le
            fun q hq => (one_div_pos.2 (hy q ⟨hm0.trans hq.1, hq.2⟩)).le
          linarith
        refine ⟨fun _ => ?_, fun h5 => ?_, fun h5 => ?_, fun h5 => (h3.tr h5).trans_le htz⟩
        · rw [hbz]
          exact h3.bl (wL_self p E m).ge
        · rw [wL_self] at h5
          exact absurd (one_div_pos.2 (hy z ⟨hz, le_rfl⟩)) (not_lt.2 h5)
        · rw [hbz]
          exact h3.br h5
      · exact h3.trans (cmp_const hp h.bar hm0 (β := z) (fun w hw => h.high w hw.1)
          ⟨le_rfl, h2.le⟩ ⟨h2.le, le_rfl⟩ h2 (by linarith) (by ring) hPm hP')
  · intro h1
    rcases le_or_gt b z with h2 | h2
    · exact h.cmp hp ⟨h2, h1.le.trans hu.2.le⟩ hu' h1 hzr huv hL hP' hP
    · have hbI : b ∈ Icc b m := ⟨le_rfl, h.hbm.le⟩
      have hEz : E z = E b := by rw [h.low z h2.le, h.low b le_rfl]
      have h3 := (h.slope b hbI u hu' hu.1).1
      have hzr' : z < r := by
        have h4 := mul_nonneg hδ.le (sub_nonneg.2 huv)
        have h5 : 0 < (p.σf - p.σs) * (r - z) := by linarith
        exact sub_pos.1 (pos_of_mul_pos_right h5 hδ.le)
      have hl : E b + (p.σf - p.σs) * (b + (r - z) - b) = E u + (p.σf - p.σs) * (v - u) := by
        rw [← hL, hEz]
        ring
      have hPb : Pos p E b (b + (r - z)) :=
        pos_mid hp h.bar hz h2.le hu.1.le huv hL hl rfl hP' hP
      exact (cmp_const hp h.bar le_rfl (β := b) (fun w hw => (h.low w hw.2).trans
        (h.low z h2.le).symm) ⟨hz, h2.le⟩ ⟨h.hb.le, le_rfl⟩ h2 hzr' (by ring) hP' hPb).trans
          (h.cmp hp hbI hu' hu.1 (by linarith) huv hl hPb hP)

/-- The constrained optimizer follows the capacity line on a proper interval. -/
private theorem start_mem (hA : Arc p E e B b m) (hp : Std p) {a₀ a : Intervention}
    (h₀ : Optimal p false a₀) (ha : Optimal p true a) (hterminal : a.y p.T < p.K)
    (hcontact : ∀ s : ℝ, ContactOrExit p a.y s → 1 / p.σf < a.x s)
    (hact : ∃ t ∈ Icc 0 p.T, p.K < a₀.y t) :
    ∃ u v w, CurveRun p E e u v w ∧ u ∈ Ioo b m ∧ u ≤ v ∧ v ≤ w p.T ∧ u < w p.T ∧
      bud p E u v ≤ p.γ * (p.σf - p.σs) * p.τ ∧
      E u + (p.σf - p.σs) * (v - u) = jOf p a.x a.y p.T ∧
      (∀ t ∈ Icc 0 p.T, a.x t = cx p E u v w t ∧ a.y t = cy p E u v w t) ∧
      a.σ =ᵐ[volume.restrict (Icc 0 p.T)] cσ p e u v w ∧
      Room p E u v (jOf p a.x a.y p.T) ∧
      (p.γ * p.T ≤ tim p E u v v ∨ p.γ * (p.σf - p.σs) * p.τ ≤ bud p E u v) := by
  have hTT : p.T ∈ Icc 0 p.T := ⟨hp.hT.le, le_rfl⟩
  have hf : 0 < p.σf := hp.hσs.trans_lt hp.hσ
  have hlev := hA.le_level hp ha.1
  have hyT := yC_wOf p (y := a.y) (ha.1.2.2.2.1 p.T hTT).1
  have hq : ∃ q₀, wOf p a.x a.y p.T < q₀ ∧ E q₀ ≤ jOf p a.x a.y p.T := by
    rcases lt_or_ge (wOf p a.x a.y p.T) b with h1 | h1
    · exact ⟨b, h1, by rw [hA.low b le_rfl]; exact above_const hp ha.1 p.T hTT⟩
    · rcases le_or_gt m (wOf p a.x a.y p.T) with h2 | h2
      · refine ⟨wOf p a.x a.y p.T + 1, by linarith, ?_⟩
        rw [hA.high _ (h2.trans (by linarith)), ← hA.high _ h2]
        exact hlev p.T hTT
      · have h3 : E (wOf p a.x a.y p.T) < jOf p a.x a.y p.T := by
          rw [← (yC_strictAnti (p.x₀ + p.y₀) p.σf (wOf p a.x a.y p.T)).lt_iff_gt, hyT,
            hA.on _ ⟨h1, h2.le⟩]
          exact hterminal
        have h4 := (hA.bar.continuous hp.hσ).continuousAt.eventually (gt_mem_nhds h3)
        obtain ⟨q, h5, h6⟩ := ((h4.filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin : Ioi (wOf p a.x a.y p.T) ∈ 𝓝[>] _)).exists
        exact ⟨q, h6, h5.le⟩
  obtain ⟨u, v, w, hw, hu, huv, hv, hb, hL, hwT, hxy, hσ, hroom, ht⟩ :=
    optimal_curve hp hA.bar ha hlev (fun _ w _ => hA.cap hp w) fun _ => hq
  have hbu : b < u := by
    by_contra h1
    obtain ⟨t, h2, h3⟩ := hact
    exact absurd (hA.early_start hp h₀ ha hw hu huv hv (not_lt.1 h1) hb hL
      (fun t ht => (hxy t ht).2) (hroom rfl) ht t h2) (not_le.2 h3)
  -- on the capacity line the infected fraction equals `K`
  have hline : ∀ t ∈ Icc 0 p.T, b ≤ w t → w t ≤ m → w t ≤ u → a.y t = p.K :=
    fun t ht h1 h2 h3 => by
      rw [(hxy t ht).2, cy, crv_of_le h3]
      exact hA.on _ ⟨h1, h2⟩
  have hum : u < m := by
    by_contra h1
    push Not at h1
    have hm0 : 0 < m := hA.hb.trans hA.hbm
    obtain ⟨s, hs, hsm⟩ := hw.run.exists_time hp.hT.le ⟨hm0.le, h1.trans (huv.trans hv)⟩
    obtain ⟨r, hr, hrb⟩ := hw.run.exists_time hp.hT.le
      ⟨hA.hb.le, hbu.le.trans (huv.trans hv)⟩
    have hys : a.y s = p.K := hline s hs (hsm ▸ hA.hbm.le) hsm.le (hsm ▸ h1)
    have hsT : s < p.T := lt_of_le_of_ne hs.2 fun h2 => by
      rw [h2] at hys
      exact absurd hys hterminal.ne
    have hrs : r < s := by
      rw [← hw.strictMono.lt_iff_lt, hrb, hsm]
      exact hA.hbm
    have h2 := hcontact s ⟨⟨hr.1.trans_lt hrs, hsT⟩, hys, Or.inr ⟨r, ⟨hr.1, hrs⟩, fun t ht => by
      have h3 : b ≤ w t := hrb ▸ hw.strictMono.monotone ht.1
      have h4 : w t ≤ m := hsm ▸ hw.strictMono.monotone ht.2
      exact hline t ⟨hr.1.trans ht.1, ht.2.trans hs.2⟩ h3 h4 (h4.trans h1)⟩⟩
    rw [(hxy s hs).1, cx, hsm, crv_of_le h1, hA.x_eq ⟨hA.hbm.le, le_rfl⟩, div_lt_iff₀ hf,
      mul_comm, hA.hm] at h2
    exact lt_irrefl _ h2
  have huT : u < w p.T := lt_of_le_of_ne (huv.trans hv) fun h1 => by
    have := hline p.T hTT (h1 ▸ hbu.le) (h1 ▸ hum.le) h1.ge
    exact absurd this hterminal.ne
  exact ⟨u, v, w, hw, ⟨hbu, hum⟩, huv, hv, huT, hb, hL, hxy, hσ, hroom rfl, ht⟩

private theorem curve_kkt (hA : Arc p E e B b m) (hp : Std p) {a : Intervention}
    (ha : Optimal p true a) {u v : ℝ} {w : ℝ → ℝ} (hw : CurveRun p E e u v w)
    (hu : u ∈ Ioo b m) (huv : u ≤ v) (hv : v ≤ w p.T) (huT : u < w p.T)
    (hb : bud p E u v ≤ p.γ * (p.σf - p.σs) * p.τ)
    (hL : E u + (p.σf - p.σs) * (v - u) = jOf p a.x a.y p.T)
    (hroom : Room p E u v (jOf p a.x a.y p.T))
    (ht : p.γ * p.T ≤ tim p E u v v ∨ p.γ * (p.σf - p.σs) * p.τ ≤ bud p E u v) :
    KKT p E u v := by
  have hu0 : 0 < u := hA.hb.trans hu.1
  have hP := hw.pos hp hv
  have htim := hw.tim_le hA.bar hp (hu0.le.trans huv) hv
  rcases huv.eq_or_lt with h1 | h1
  · subst h1
    have h2 := ht.resolve_left (not_le.2 (htim.2 huT))
    have hy : 0 < 1 / yE p E u := one_div_pos.2 (hP.yE_pos hu0.le le_rfl u ⟨hu0.le, le_rfl⟩)
    exact ⟨fun h => absurd h (by rw [wL_self]; exact lt_irrefl _), by rw [wL_self]; exact hy.le,
      fun _ => (wL_self p E u).ge, fun _ _ => h2, Or.inr h2⟩
  · refine kkt_of_optimal hp hA.bar ha (fun _ w _ => hA.cap hp w) hu0.le h1 hL rfl hP hb htim.1
      (fun _ => hroom) ?_ fun _ => ?_
    · filter_upwards [self_mem_nhdsWithin] with z h2 h3 h4
      have h2' : u < z := h2
      exact (hA.cmp_all hp hu huv (hu0.le.trans h2'.le) h3.le (by rw [endOf_level hp, hL]) hP
        h4).1 h2'
    · filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds hu0).filter_mono nhdsWithin_le_nhds]
        with z h2 h5 h3 h4
      exact (hA.cmp_all hp hu huv h5.le h3.le (by rw [endOf_level hp, hL]) hP h4).2 h2

/-- Uniqueness of the constrained optimal control in the active case. -/
private theorem active_unique (hA : Arc p E e B b m) (hp : Std p) {a c : Intervention}
    (ha : Optimal p true a) (hc : Optimal p true c) {u v : ℝ} {w : ℝ → ℝ}
    (hw : CurveRun p E e u v w) (hu : u ∈ Ioo b m) (huv : u ≤ v) (hv : v ≤ w p.T)
    (hL : E u + (p.σf - p.σs) * (v - u) = jOf p a.x a.y p.T)
    (hσ : a.σ =ᵐ[volume.restrict (Icc 0 p.T)] cσ p e u v w) (hK : KKT p E u v) :
    SameControl p c a := by
  have h1 : jOf p a.x a.y p.T = jOf p c.x c.y p.T :=
    le_antisymm (optimal_level hp hc ha.1) (optimal_level hp ha hc.1)
  refine (same_curve hp hA.bar hc.1 (hA.le_level hp hc.1) hw (hL.trans h1) hK.tight
    fun z r hz hzr hzL hP' hb' ht' => ?_).2.trans hσ.symm
  have h2 := hA.cmp_all hp hu huv hz hzr hzL (hw.pos hp hv) hP'
  exact hK.unique hz hb' ht' h2.1 h2.2

end Arc

/-! ### The free trajectory and its first capacity hit -/

section Free

variable {p : Parameters}

/-- If the unconstrained optimizer exceeds the capacity, so does the free trajectory. -/
private theorem exists_hit (hp : Std p) {a₀ : Intervention} (h₀ : Admissible p false a₀) {t : ℝ}
    (ht : t ∈ Icc 0 p.T) (hK : p.K < a₀.y t) :
    ∃ b, 0 < b ∧ yC (p.x₀ + p.y₀) p.σf b (Real.log p.x₀) = p.K ∧
      1 < p.σf * xC p.σf b (Real.log p.x₀) ∧
      ∀ w < b, yC (p.x₀ + p.y₀) p.σf w (Real.log p.x₀) < p.K := by
  set g : ℝ → ℝ := fun w => yC (p.x₀ + p.y₀) p.σf w (Real.log p.x₀) with hg
  have hgc : Continuous g := (yC_continuous _ _).comp (continuous_id.prodMk continuous_const)
  have h1 : g 0 < p.K := by
    simp only [hg, yC, xC, mul_zero, sub_zero, Real.exp_log hp.hx₀]
    linarith [hp.hK]
  have h2 : p.K < g (wOf p a₀.x a₀.y t) := by
    refine hK.trans_le ?_
    rw [← yC_wOf p (y := a₀.y) (h₀.2.2.2.1 t ht).1]
    exact (yC_strictAnti _ _ _).antitone (above_const hp h₀ t ht)
  have hw0 : 0 ≤ wOf p a₀.x a₀.y t := by
    obtain ⟨D, -, -, -, hr⟩ := exists_curve hp (h₀.facts hp) fun t ht =>
      ⟨(h₀.2.2.2.1 t ht).1, (h₀.2.2.2.1 t ht).2.1⟩
    exact hr.nonneg hp.hγ ht
  obtain ⟨b, hb, hbK⟩ := intermediate_value_Ioo hw0 hgc.continuousOn ⟨h1, h2⟩
  have h3 : ∀ w, g w ≤ p.K + (w - b) * (p.σf * xC p.σf b (Real.log p.x₀) - 1) := fun w => by
    have := yC_shift_le (p.x₀ + p.y₀) p.σf b (Real.log p.x₀) (w - b)
    rw [add_sub_cancel] at this
    rw [← hbK]
    exact this
  have h4 : 0 < p.σf * xC p.σf b (Real.log p.x₀) - 1 := by
    have h5 := h2.trans_le (h3 _)
    have h6 : 0 < wOf p a₀.x a₀.y t - b := sub_pos.2 hb.2
    exact pos_of_mul_pos_right (by linarith) h6.le
  refine ⟨b, hb.1, hbK, by linarith, fun w hw => (h3 w).trans_lt ?_⟩
  have := mul_neg_of_neg_of_pos (sub_neg.2 hw) h4
  linarith

/-- The free solution runs along the initial level. -/
private theorem free_solution (hp : Std p) :
    ∃ S I R : ℝ → ℝ, MathlibExt.Biology.Epidemiology.SIR.IsSolution (p.γ * p.σf) p.γ 1 S I R ∧
      S 0 = p.x₀ ∧ I 0 = p.y₀ ∧ R 0 = 1 - p.x₀ - p.y₀ ∧
      Run p.γ (p.x₀ + p.y₀) p.σf p.T (fun _ => Real.log p.x₀)
        (fun t => p.x₀ + p.y₀ - S t - I t) ∧
      ∀ t, 0 ≤ t → S t = xC p.σf (p.x₀ + p.y₀ - S t - I t) (Real.log p.x₀) ∧
        I t = yC (p.x₀ + p.y₀) p.σf (p.x₀ + p.y₀ - S t - I t) (Real.log p.x₀) := by
  have hγ := hp.hγ
  obtain ⟨S, I, R, hs, h1, h2, h3, -, htot, hpos⟩ :=
    MathlibExt.Biology.Epidemiology.SIR.exists_isSolution_nonneg (β := p.γ * p.σf) (γ := p.γ)
      (N := 1) hγ.le hp.hx₀.le hp.hy₀.le
      (by linarith [hp.hpop] : (0 : ℝ) ≤ 1 - p.x₀ - p.y₀)
  have hS : ∀ t, 0 ≤ t → S t = xC p.σf (p.x₀ + p.y₀ - S t - I t) (Real.log p.x₀) := fun t ht => by
    have h4 := hs.susceptible_mul_exp_eq hγ.ne' ht
    have h5 := htot t ht
    have h6 : p.γ * p.σf / p.γ = p.σf := by field_simp
    rw [h6, h1, h3, div_one, div_one] at h4
    have h7 : p.x₀ + p.y₀ - S t - I t = R t - (1 - p.x₀ - p.y₀) := by linarith
    rw [h7, xC, Real.exp_sub, Real.exp_log hp.hx₀, mul_sub, Real.exp_sub, ← div_mul,
      div_mul_eq_mul_div, eq_div_iff (Real.exp_pos _).ne']
    exact h4
  have hI : ∀ t, 0 ≤ t →
      I t = yC (p.x₀ + p.y₀) p.σf (p.x₀ + p.y₀ - S t - I t) (Real.log p.x₀) := fun t ht => by
    rw [yC, ← hS t ht]
    ring
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun t => p.x₀ + p.y₀ - S t - I t) (p.γ * I t) t :=
    fun t ht => (((hs.hasDerivAt_susceptible t ht).const_sub (p.x₀ + p.y₀)).sub
      (hs.hasDerivAt_infected t ht)).congr_deriv (by ring)
  refine ⟨S, I, R, hs, h1, h2, h3, ⟨?_, fun t ht => (hd t ht.1).continuousAt.continuousWithinAt,
    fun t ht => ?_, fun t ht => ?_⟩, fun t ht => ⟨hS t ht, hI t ht⟩⟩
  · simp only [h1, h2]
    ring
  · rw [← hI t ht.1.le]
    exact hd t ht.1.le
  · rw [← hI t ht.1]
    exact (hpos t ht.1).2.2 hp.hy₀

end Free

private theorem ControlledTrajectory.congr {p : Parameters} (hT : 0 ≤ p.T) {σ σ' x y : ℝ → ℝ}
    (h : ControlledTrajectory p σ x y) (hσ : EqOn σ σ' (Icc 0 p.T)) :
    ControlledTrajectory p σ' x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hsub : uIoc 0 p.T ⊆ Icc 0 p.T := by
    rw [uIoc_of_le hT]
    exact Ioc_subset_Icc_self
  refine ⟨h1, h2, h3.congr fun t ht => ?_, h4.congr fun t ht => ?_, fun t ht => ?_⟩
  · simp only [hσ (hsub ht)]
  · simp only [hσ (hsub ht)]
  · have hs : uIcc 0 t ⊆ Icc 0 p.T := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl ht.2
    obtain ⟨h6, h7⟩ := h5 t ht
    refine ⟨h6.trans ?_, h7.trans ?_⟩
    · congr 1
      exact intervalIntegral.integral_congr fun r hr => by simp only [hσ (hs hr)]
    · congr 1
      exact intervalIntegral.integral_congr fun r hr => by simp only [hσ (hs hr)]

/-! ### Candidate trajectories as functions of time -/

private theorem crv_trunc {E : ℝ → ℝ} {δ z v v' q : ℝ} (hvv : v ≤ v') (hq : q ≤ v) :
    crv E δ z v q = crv E δ z v' q := by
  rcases le_total q z with h | h
  · rw [crv_of_le h, crv_of_le h]
  · rw [crv_of_mem h hq, crv_of_mem h (hq.trans hvv)]

namespace CurveRun

variable {p : Parameters} {E e : ℝ → ℝ} {B : Set ℝ} {z v : ℝ} {w : ℝ → ℝ}

private theorem tim_low {q : ℝ} (hq : 0 ≤ q) (hqz : q ≤ z) : tim p E z v q = tE p E q := by
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hq] at hr
  simp only [crv_of_le (hr.2.trans hqz), yE]

/-- The run reaches each point of the barrier at the time given by the barrier. -/
private theorem reach (h : CurveRun p E e z v w) (hE : Barrier p E e B) (hp : Std p) {q t : ℝ}
    (hq : 0 ≤ q) (hqz : q ≤ z) (hpos : ∀ r ∈ Icc 0 q, 0 < yE p E r) (ht : t ∈ Icc 0 p.T)
    (hqt : tE p E q = p.γ * t) : w t = q := by
  have h1 : q ≤ w p.T := by
    refine h.run.le_of_time_le hp.hγ hp.hT.le (hE.crv_continuous hp.hσ _ _ _) (fun r hr => ?_) ?_
    · rw [crv_of_le (hr.2.trans hqz)]
      exact hpos r hr
    · have : tim p E z v q ≤ p.γ * p.T := by
        rw [tim_low hq hqz, hqt]
        exact mul_le_mul_of_nonneg_left ht.2 hp.hγ.le
      exact this
  obtain ⟨r, hr, hrq⟩ := h.run.exists_time hp.hT.le ⟨hq, h1⟩
  have h2 := h.tim_run hE hp hr
  rw [hrq, tim_low hq hqz, hqt] at h2
  rw [mul_left_cancel₀ hp.hγ.ne' h2, hrq]

/-- Two curves that climb from the same point until the same time are equal. -/
private theorem end_unique {v' τ : ℝ} {w' : ℝ → ℝ} (h : CurveRun p E e z v w)
    (h' : CurveRun p E e z v' w') (hE : Barrier p E e B) (hp : Std p)
    (hτ : τ ∈ Icc 0 p.T) (h1 : w τ = v) (h2 : w' τ = v') : v = v' := by
  rcases le_total v v' with h3 | h3
  · rw [← h1, ← h2]
    refine h.run.eq_of_eqOn h'.run hp.hγ (hE.crv_continuous hp.hσ _ _ _)
      (hE.crv_continuous hp.hσ _ _ _) hτ fun q hq => crv_trunc h3 ?_
    rw [← h1]
    exact hq.2
  · rw [← h1, ← h2]
    refine (h'.run.eq_of_eqOn h.run hp.hγ (hE.crv_continuous hp.hσ _ _ _)
      (hE.crv_continuous hp.hσ _ _ _) hτ fun q hq => crv_trunc h3 ?_).symm
    rw [← h2]
    exact hq.2

/-- The switching function in time is the rescaled switching function of the climb. -/
private theorem switch_int (h : CurveRun p E e z v w) (hE : Barrier p E e B) (hp : Std p)
    {t τ : ℝ} (ht : 0 ≤ t) (htτ : t ≤ τ) (hτ : τ ≤ p.T) (h1 : w t = z) (h2 : w τ = v) :
    ∫ r in t..τ, (p.σf * cx p E z v w r - 1) / cy p E z v w r = wL p E z v / p.γ := by
  have hγ := hp.hγ
  have hDc := hE.crv_continuous hp.hσ (p.σf - p.σs) z v
  have hzv : z ≤ v := by
    rw [← h1, ← h2]
    exact h.strictMono.monotone htτ
  have hz0 : 0 ≤ z := h1 ▸ h.run.nonneg hγ ⟨ht, htτ.trans hτ⟩
  have hvT : v ≤ w p.T := h2 ▸ h.strictMono.monotone hτ
  have hyc : Continuous fun q => yC (p.x₀ + p.y₀) p.σf q (crv E (p.σf - p.σs) z v q) :=
    (yC_continuous _ _).comp (continuous_id.prodMk hDc)
  have hxc : Continuous fun q => xC p.σf q (crv E (p.σf - p.σs) z v q) :=
    (xC_continuous _).comp (continuous_id.prodMk hDc)
  have key := h.run.integral_comp hγ hDc ht htτ hτ
    (G := fun q => (p.σf * xC p.σf q (crv E (p.σf - p.σs) z v q) - 1) /
      yC (p.x₀ + p.y₀) p.σf q (crv E (p.σf - p.σs) z v q) ^ 2) (by
      refine ((continuous_const.mul hxc).sub continuous_const).continuousOn.div
        (hyc.pow 2).continuousOn fun q hq => ?_
      rw [h1, h2] at hq
      exact (pow_pos (h.run.pos_curve hp.hT.le ⟨hz0.trans hq.1, hq.2.trans hvT⟩) 2).ne')
  have e1 : ∫ r in t..τ, (p.σf * cx p E z v w r - 1) / cy p E z v w r = (∫ r in t..τ,
      (p.σf * xC p.σf (w r) (crv E (p.σf - p.σs) z v (w r)) - 1) /
        yC (p.x₀ + p.y₀) p.σf (w r) (crv E (p.σf - p.σs) z v (w r)) ^ 2 *
        (p.γ * yC (p.x₀ + p.y₀) p.σf (w r) (crv E (p.σf - p.σs) z v (w r)))) / p.γ := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le htτ] at hr
    have := h.run.pos r ⟨ht.trans hr.1, hr.2.trans hτ⟩
    simp only [cx, cy]
    field_simp
  have e2 := intervalIntegral.integral_comp_add_left (a := 0) (b := v - z)
    (fun q => (p.σf * xC p.σf q (crv E (p.σf - p.σs) z v q) - 1) /
      yC (p.x₀ + p.y₀) p.σf q (crv E (p.σf - p.σs) z v q) ^ 2) z
  rw [add_zero, add_sub_cancel] at e2
  rw [e1, key, h1, h2, ← e2, wL, lW]
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le (sub_nonneg.2 hzv)] at hr
  simp only [lX, lY]
  rw [crv_of_mem (by linarith [hr.1]) (by linarith [hr.2]), add_sub_cancel_left]

end CurveRun

namespace Arc

variable {p : Parameters} {E e : ℝ → ℝ} {B : Set ℝ} {b m : ℝ}

/-- A climb of prescribed duration from a point of the capacity line. -/
private theorem exists_cand (h : Arc p E e B b m) (hp : Std p) {z t g : ℝ} (hz : z ∈ Icc b m)
    (ht0 : 0 ≤ t) (ht : tE p E z = p.γ * t) (hg : 0 ≤ g) (htg : t + g ≤ p.T) :
    ∃ v w, z ≤ v ∧ v ≤ w p.T ∧ CurveRun p E e z v w ∧ w t = z ∧ w (t + g) = v := by
  have hE := h.bar
  have hγ := hp.hγ
  have hz0 : 0 ≤ z := h.hb.le.trans hz.1
  have hs : 0 < p.x₀ + p.y₀ := add_pos hp.hx₀ hp.hy₀
  have hpos : ∀ r ∈ Icc 0 z, 0 < yE p E r := fun r hr => h.yE_pos hp ⟨hr.1, hr.2.trans hz.2⟩
  have htT : t ∈ Icc 0 p.T := ⟨ht0, by linarith⟩
  have hτ : t + g ∈ Icc 0 p.T := ⟨by linarith, htg⟩
  obtain ⟨w₁, hw₁⟩ := hE.exists_curveRun hp hz0 (v := z + (p.x₀ + p.y₀)) (by linarith)
  have h1 : w₁ t = z := hw₁.reach hE hp hz0 le_rfl hpos htT ht
  set v := w₁ (t + g) with hv
  have hzv : z ≤ v := by
    rw [← h1]
    exact hw₁.strictMono.monotone (by linarith)
  have hvb : v ≤ z + (p.x₀ + p.y₀) := by
    have h2 := hw₁.run.pos (t + g) hτ
    have h3 := xC_pos p.σf (w₁ (t + g)) (crv E (p.σf - p.σs) z (z + (p.x₀ + p.y₀)) (w₁ (t + g)))
    unfold yC at h2
    linarith
  obtain ⟨w, hw⟩ := hE.exists_curveRun hp hz0 hzv
  have h2 : w (t + g) = v := (hw₁.run.eq_of_eqOn hw.run hγ (hE.crv_continuous hp.hσ _ _ _)
    (hE.crv_continuous hp.hσ _ _ _) hτ fun q hq => (crv_trunc hvb hq.2).symm).symm
  exact ⟨v, w, hzv, h2 ▸ hw.strictMono.monotone htg, hw, hw.reach hE hp hz0 le_rfl hpos htT ht, h2⟩

/-- Along a candidate the control has the free–boundary–strict–free form. -/
private theorem control_eq (h : Arc p E e B b m) {z v t₁ t g : ℝ} {w : ℝ → ℝ}
    (hw : CurveRun p E e z v w) (hz : z ∈ Icc b m) (h1 : w t₁ = b) (h2 : w t = z)
    (h3 : w (t + g) = v) (r : ℝ) :
    cσ p e z v w r = fourPhaseControl p (cx p E z v w) t₁ t g r := by
  have k1 : w r ≤ b ↔ r ≤ t₁ := by rw [← h1]; exact hw.strictMono.le_iff_le
  have k2 : w r ≤ z ↔ r ≤ t := by rw [← h2]; exact hw.strictMono.le_iff_le
  have k3 : w r ≤ v ↔ r ≤ t + g := by rw [← h3]; exact hw.strictMono.le_iff_le
  simp only [cσ, rate, fourPhaseControl, ← k1, ← k2, ← k3]
  by_cases h4 : w r ≤ b
  · rw [ite_eq_left (h4.trans hz.1), ite_eq_left h4, h.rate_low _ h4, sub_zero]
  · rw [ite_eq_right h4]
    push Not at h4
    by_cases h5 : w r ≤ z
    · rw [ite_eq_left h5, ite_eq_left h5, cx, crv_of_le h5, h.x_eq ⟨h4.le, h5.trans hz.2⟩]
      rcases (h5.trans hz.2).eq_or_lt with h6 | h6
      · rw [h.rate_high _ h6.ge, h6, sub_zero, eq_div_iff fun h7 => ?_, h.hm]
        have := h.hm
        rw [h7, mul_zero] at this
        exact zero_ne_one this
      · rw [h.rate_eq _ h4 h6]
        ring
    · rw [ite_eq_right h5, ite_eq_right h5]
      split_ifs <;> ring

private theorem level_eq (h : Arc p E e B b m) {z : ℝ} (hz : z ∈ Icc b m) :
    0 < p.x₀ + p.y₀ - z - p.K ∧ E z = Real.log (p.x₀ + p.y₀ - z - p.K) + p.σf * z := by
  have h1 := h.x_eq hz
  have h2 := xC_pos p.σf z (E z)
  rw [h1] at h2
  refine ⟨h2, ?_⟩
  rw [← h1, xC, Real.log_exp]
  ring

/-- The budget formula in terms of the barrier. -/
private theorem budget_eq (h : Arc p E e B b m) (hp : Std p) {t₁ t : ℝ}
    (hz : b + p.γ * p.K * (t - t₁) ∈ Icc b m) :
    boundaryBudget p t₁ (p.x₀ + p.y₀ - b - p.K) t =
        p.τ - (E (b + p.γ * p.K * (t - t₁)) - Real.log p.x₀) / (p.γ * p.K * (p.σf - p.σs)) ∧
      0 < 1 - p.γ * p.K * (t - t₁) / (p.x₀ + p.y₀ - b - p.K) := by
  have hK : 0 < p.K := hp.hy₀.trans hp.hK
  have hδ : p.σf - p.σs ≠ 0 := (sub_pos.2 hp.hσ).ne'
  have hδ' : p.σs - p.σf ≠ 0 := (sub_neg.2 hp.hσ).ne
  have hγ := hp.hγ.ne'
  obtain ⟨h1, h2⟩ := h.level_eq hz
  obtain ⟨h3, h4⟩ := h.level_eq ⟨le_rfl, h.hbm.le⟩
  rw [h.low b le_rfl] at h4
  have h5 : 1 - p.γ * p.K * (t - t₁) / (p.x₀ + p.y₀ - b - p.K) =
      (p.x₀ + p.y₀ - (b + p.γ * p.K * (t - t₁)) - p.K) / (p.x₀ + p.y₀ - b - p.K) := by
    rw [eq_div_iff h3.ne', sub_mul, div_mul_cancel₀ _ h3.ne']
    ring
  rw [boundaryBudget, h5, Real.log_div h1.ne' h3.ne', h2, h4]
  refine ⟨?_, div_pos h1 h3⟩
  rw [show p.σs - p.σf = -(p.σf - p.σs) by ring]
  field_simp
  ring

end Arc

/-! ### The switching time -/

private theorem exists_crossing {T t₁ tf : ℝ} {F : ℝ → ℝ} (h : t₁ ≤ tf)
    (hc : ContinuousOn F (Icc t₁ tf)) (hm : StrictMonoOn (fun t => t + F t) (Icc t₁ tf)) :
    ∃ tc, BudgetCrossing T t₁ tf tc F ∧ (tc < tf → T ≤ tc + F tc) ∧
      (t₁ < tc → tc + F tc ≤ T) := by
  have h1 : t₁ ∈ Icc t₁ tf := ⟨le_rfl, h⟩
  have h2 : tf ∈ Icc t₁ tf := ⟨h, le_rfl⟩
  rcases le_or_gt T (t₁ + F t₁) with h3 | h3
  · refine ⟨t₁, ⟨h1, fun t ht => absurd ht.2 (not_lt.2 ht.1), fun t ht => ?_,
      fun h4 => absurd h4.1 (lt_irrefl _), fun _ => rfl, fun h4 => ?_⟩, fun _ => h3,
      fun h4 => absurd h4 (lt_irrefl _)⟩
    · exact h3.trans_lt (hm h1 ⟨ht.1.le, ht.2⟩ ht.1)
    · by_contra h5
      exact absurd (h4 t₁ ⟨le_rfl, lt_of_le_of_ne h h5⟩) (not_lt.2 h3)
  rcases le_or_gt (tf + F tf) T with h4 | h4
  · refine ⟨tf, ⟨h2, fun t ht => ?_, fun t ht => absurd ht.1 (not_lt.2 ht.2),
      fun h5 => absurd h5.2 (lt_irrefl _), fun h5 => ?_, fun _ => rfl⟩,
      fun h5 => absurd h5 (lt_irrefl _), fun _ => h4⟩
    · exact (hm ⟨ht.1, ht.2.le⟩ h2 ht.2).trans_le h4
    · by_contra h6
      exact absurd (h5 tf ⟨lt_of_le_of_ne h (Ne.symm h6), le_rfl⟩) (not_lt.2 h4)
  obtain ⟨tc, htc, he⟩ := intermediate_value_Ioo h (continuousOn_id.add hc) ⟨h3, h4⟩
  have he' : tc + F tc = T := he
  have h5 : tc ∈ Icc t₁ tf := Ioo_subset_Icc_self htc
  refine ⟨tc, ⟨h5, fun t ht => ?_, fun t ht => ?_, fun _ => he', fun h6 => ?_, fun h6 => ?_⟩,
    fun _ => he'.ge, fun _ => he'.le⟩
  · exact (hm ⟨ht.1, ht.2.le.trans h5.2⟩ h5 ht.2).trans_eq he'
  · exact he'.symm.trans_lt (hm h5 ⟨h5.1.trans ht.1.le, ht.2⟩ ht.1)
  · exact absurd (h6 tc ⟨htc.1, h5.2⟩) (by rw [he']; exact lt_irrefl _)
  · exact absurd (h6 tc ⟨h5.1, htc.2⟩) (by rw [he']; exact lt_irrefl _)

/-- The three-case description of the time at which the optimizer leaves the capacity line. -/
private theorem Arc.switching {p : Parameters} {E e : ℝ → ℝ} {B : Set ℝ} {b m : ℝ}
    (h : Arc p E e B b m) (hp : Std p) (hτ : 0 ≤ p.τ) {a : Intervention} {u v t₁ t₂ μ : ℝ}
    {w : ℝ → ℝ} (hw : CurveRun p E e u v w) (hu : u ∈ Ioo b m) (huv : u ≤ v) (huT : u < w p.T)
    (hK : KKT p E u v) (hbud : bud p E u v ≤ p.γ * (p.σf - p.σs) * p.τ)
    (hxy : ∀ t ∈ Icc 0 p.T, a.x t = cx p E u v w t ∧ a.y t = cy p E u v w t)
    (ht₁ : t₁ ∈ Icc 0 p.T) (h1 : w t₁ = b) (ht₂ : t₂ ∈ Icc 0 p.T) (h2 : w t₂ = u) (hμ : 0 ≤ μ)
    (hμT : t₂ + μ ≤ p.T) (h3 : w (t₂ + μ) = v) :
    (∀ t ∈ Icc t₁ t₂, a.y t = p.K ∧ a.x t = a.x t₁ - p.γ * p.K * (t - t₁)) ∧
    let F := boundaryBudget p t₁ (a.x t₁)
    let tm := min p.T (t₁ + (a.x t₁ - 1 / p.σf) / (p.γ * p.K))
    let G := fun t => min (F t) (p.T - t)
    ∃ tf tc : ℝ,
      IsGreatest {t : ℝ | t ∈ Icc t₁ tm ∧ 0 ≤ F t} tf ∧
      (∀ t ∈ Icc t₁ tm, 0 < 1 - p.γ * p.K * (t - t₁) / a.x t₁) ∧
      StrictMonoOn (fun t => t + F t) (Icc t₁ tf) ∧
      BudgetCrossing p.T t₁ tf tc F ∧ t₂ ∈ Icc t₁ tf ∧ μ = G t₂ ∧
      ∃ X Y : ℝ → ℝ → ℝ,
        (∀ t ∈ Icc t₁ tf,
          ControlledTrajectory p (fourPhaseControl p (X t) t₁ t (G t)) (X t) (Y t) ∧
          (∀ r ∈ Icc 0 p.T, 0 < X t r ∧ 0 < Y t r ∧ X t r + Y t r ≤ 1) ∧
          EqOn (X t) a.x (Icc 0 t₁) ∧ EqOn (Y t) a.y (Icc 0 t₁) ∧
          (∀ r ∈ Icc t₁ t,
            Y t r = p.K ∧ X t r = a.x t₁ - p.γ * p.K * (r - t₁))) ∧
        let wb := fun t => ∫ r in t..(t + G t), (p.σf * X t r - 1) / Y t r
        (wb tc ≤ 0 →
          t₂ ∈ Ioc t₁ tc ∧ wb t₂ = 0 ∧ ∀ t ∈ Ioc t₁ tc, wb t = 0 → t = t₂) ∧
        (0 < wb tc ∧ wb tc ≤ 1 / (p.γ * p.K) → t₂ = tc) ∧
        (1 / (p.γ * p.K) < wb tc →
          t₂ ∈ Ioo tc tf ∧ wb t₂ = 1 / (p.γ * p.K) ∧
            ∀ t ∈ Ioo tc tf, wb t = 1 / (p.γ * p.K) → t = t₂) := by
  have hE := h.bar
  have hγ := hp.hγ
  have hδ : 0 < p.σf - p.σs := sub_pos.2 hp.hσ
  have hf : 0 < p.σf := hp.hσs.trans_lt hp.hσ
  have hK0 : 0 < p.K := hp.hy₀.trans hp.hK
  have hγK : 0 < p.γ * p.K := mul_pos hγ hK0
  have hc : 0 < p.γ * p.K * (p.σf - p.σs) := mul_pos hγK hδ
  have hb0 : 0 ≤ b := h.hb.le
  have hbI : b ∈ Icc b m := ⟨le_rfl, h.hbm.le⟩
  have huI : u ∈ Icc b m := ⟨hu.1.le, hu.2.le⟩
  have hxb : a.x t₁ = p.x₀ + p.y₀ - b - p.K := by
    rw [(hxy t₁ ht₁).1, cx, h1, crv_of_le hu.1.le, h.x_eq hbI]
  have hmf : 1 / p.σf = p.x₀ + p.y₀ - m - p.K := by
    rw [div_eq_iff hf.ne']
    linarith [h.hm]
  have hyp : ∀ {q : ℝ}, q ≤ m → ∀ r ∈ Icc 0 q, 0 < yE p E r := fun hq r hr =>
    h.yE_pos hp ⟨hr.1, hr.2.trans hq⟩
  -- the capacity line as a function of time
  set Z : ℝ → ℝ := fun t => b + p.γ * p.K * (t - t₁) with hZ
  have hZlt : ∀ {t t' : ℝ}, t < t' → Z t < Z t' := fun h4 => by
    have := mul_lt_mul_of_pos_left (sub_lt_sub_right h4 t₁) hγK
    simp only [hZ]
    linarith
  have hZle : ∀ {t t' : ℝ}, t ≤ t' → Z t ≤ Z t' := fun h4 => by
    rcases h4.eq_or_lt with h5 | h5
    · rw [h5]
    · exact (hZlt h5).le
  have hZ1 : Z t₁ = b := by simp only [hZ, sub_self, mul_zero, add_zero]
  have htE1 : tE p E b = p.γ * t₁ := by
    have := hw.tim_run hE hp ht₁
    rwa [h1, CurveRun.tim_low hb0 hu.1.le] at this
  have htE : ∀ t, t₁ ≤ t → Z t ≤ m → tE p E (Z t) = p.γ * t := fun t h4 h5 => by
    have h6 : b ≤ Z t := hZ1 ▸ hZle h4
    rw [h.tE_sub hp hbI ⟨h6, h5⟩ h6, htE1]
    simp only [hZ]
    field_simp
    ring
  have h12 : t₁ < t₂ := by
    rw [← hw.strictMono.lt_iff_lt, h1, h2]
    exact hu.1
  have hZ2 : Z t₂ = u := by
    have h4 := hw.tim_run hE hp ht₂
    rw [h2, CurveRun.tim_low (hb0.trans hu.1.le) le_rfl, h.tE_sub hp hbI huI hu.1.le, htE1] at h4
    have h5 : (u - b) / p.K = p.γ * (t₂ - t₁) := by linarith
    rw [div_eq_iff hK0.ne'] at h5
    simp only [hZ]
    linarith
  have ht₂T : t₂ < p.T := by
    rw [← hw.strictMono.lt_iff_lt, h2]
    exact huT
  -- any curve that leaves the capacity line later runs along it
  have hline : ∀ {z v' : ℝ} {w' : ℝ → ℝ}, CurveRun p E e z v' w' → z ≤ m → ∀ r, t₁ ≤ r →
      r ≤ p.T → Z r ≤ z → w' r = Z r ∧ cy p E z v' w' r = p.K ∧
        cx p E z v' w' r = a.x t₁ - p.γ * p.K * (r - t₁) := fun hw' hzm r h4 h5 h6 => by
    have h7 : b ≤ Z r := hZ1 ▸ hZle h4
    have h8 := hw'.reach hE hp (hb0.trans h7) h6 (hyp (h6.trans hzm)) ⟨ht₁.1.trans h4, h5⟩
      (htE r h4 (h6.trans hzm))
    refine ⟨h8, ?_, ?_⟩
    · rw [cy, h8, crv_of_le h6]
      exact h.on _ ⟨h7, h6.trans hzm⟩
    · rw [cx, h8, crv_of_le h6, h.x_eq ⟨h7, h6.trans hzm⟩, hxb]
      simp only [hZ]
      ring
  refine ⟨fun t ht => ?_, ?_⟩
  · have ht0 : t ∈ Icc 0 p.T := ⟨ht₁.1.trans ht.1, ht.2.trans ht₂.2⟩
    have h4 := (hline hw hu.2.le t ht.1 ht0.2 (hZ2 ▸ hZle ht.2)).2
    rw [(hxy t ht0).1, (hxy t ht0).2]
    exact h4
  intro F tm G
  have hGd : ∀ t, G t = min (F t) (p.T - t) := fun _ => rfl
  have htm : tm = min p.T (t₁ + (a.x t₁ - 1 / p.σf) / (p.γ * p.K)) := rfl
  have hZm : ∀ t, t ≤ tm → Z t ≤ m := fun t h4 => by
    have h5 := h4.trans (min_le_right _ _)
    have h6 : t - t₁ ≤ (a.x t₁ - 1 / p.σf) / (p.γ * p.K) := by linarith
    rw [le_div_iff₀ hγK, hxb, hmf] at h6
    simp only [hZ]
    linarith
  have hF : ∀ t ∈ Icc t₁ tm, F t = p.τ - (E (Z t) - Real.log p.x₀) /
      (p.γ * p.K * (p.σf - p.σs)) ∧ 0 < 1 - p.γ * p.K * (t - t₁) / a.x t₁ := fun t ht => by
    change boundaryBudget p t₁ (a.x t₁) t = _ ∧ _
    have h4 : Z t ∈ Icc b m := ⟨hZ1 ▸ hZle ht.1, hZm t ht.2⟩
    rw [hxb]
    exact h.budget_eq hp h4
  clear_value F tm G
  have ht₂m : t₂ < tm := by
    rw [htm]
    refine lt_min ht₂T ?_
    have h4 : t₂ - t₁ < (a.x t₁ - 1 / p.σf) / (p.γ * p.K) := by
      rw [lt_div_iff₀ hγK, hxb, hmf]
      have h5 := hu.2
      rw [← hZ2] at h5
      simp only [hZ] at h5
      linarith
    linarith
  have htmT : tm ≤ p.T := htm ▸ min_le_left _ _
  have h1m : t₁ ≤ tm := h12.le.trans ht₂m.le
  -- budget and duration of a candidate
  have hvals : ∀ {t g v' : ℝ} {w' : ℝ → ℝ}, t ∈ Icc t₁ tm → 0 ≤ g → t + g ≤ p.T →
      CurveRun p E e (Z t) v' w' → Z t ≤ v' → v' ≤ w' p.T → w' (t + g) = v' →
      tim p E (Z t) v' v' = p.γ * (t + g) ∧ bud p E (Z t) v' =
        p.γ * (p.σf - p.σs) * p.τ - p.γ * (p.σf - p.σs) * (F t - g) :=
    fun {t g v' w'} ht hg htg hw' h4 h5 h6 => by
      have h7 := hw'.tim_run hE hp ⟨by linarith [ht₁.1, ht.1], htg⟩
      rw [h6] at h7
      have h8 := tim_eq hp hE (hb0.trans (hZ1 ▸ hZle ht.1)) h4 (hw'.pos hp h5)
      rw [h7, htE t ht.1 (hZm t ht.2)] at h8
      refine ⟨h7, ?_⟩
      rw [bud, ← (by linarith : p.γ * g = lP (p.x₀ + p.y₀) p.σf (p.σf - p.σs) (Z t) (E (Z t))
        (v' - Z t)), (hF t ht).1]
      field_simp
      ring
  have hFc : ContinuousOn F (Icc t₁ tm) := by
    have hEc := hE.continuous hp.hσ
    have : Continuous fun t => p.τ - (E (Z t) - Real.log p.x₀) /
        (p.γ * p.K * (p.σf - p.σs)) := by
      simp only [hZ]
      fun_prop
    exact this.continuousOn.congr fun t ht => (hF t ht).1
  have hF1 : F t₁ = p.τ := by
    rw [(hF t₁ ⟨le_rfl, h1m⟩).1, hZ1, h.low b le_rfl, sub_self, zero_div, sub_zero]
  have hFanti : ∀ t ∈ Icc t₁ tm, ∀ t' ∈ Icc t₁ tm, t ≤ t' → F t' ≤ F t := fun t ht t' ht' h4 => by
    rw [(hF t ht).1, (hF t' ht').1]
    have := div_le_div_of_nonneg_right (sub_le_sub_right (hE.mono (hZle h4)) (Real.log p.x₀)) hc.le
    linarith
  have hFmono : StrictMonoOn (fun t => t + F t) (Icc t₁ tm) := fun t ht t' ht' h4 => by
    have h5 := (h.slope _ ⟨hZ1 ▸ hZle ht.1, hZm t ht.2⟩ _ ⟨hZ1 ▸ hZle ht'.1, hZm t' ht'.2⟩
      (hZlt h4)).2
    have h6 : (E (Z t') - E (Z t)) / (p.γ * p.K * (p.σf - p.σs)) < t' - t := by
      rw [div_lt_iff₀ hc]
      simp only [hZ] at h5 ⊢
      linarith
    have h7 : (E (Z t') - E (Z t)) / (p.γ * p.K * (p.σf - p.σs)) =
        (E (Z t') - Real.log p.x₀) / (p.γ * p.K * (p.σf - p.σs)) -
          (E (Z t) - Real.log p.x₀) / (p.γ * p.K * (p.σf - p.σs)) := by ring
    simp only [(hF t ht).1, (hF t' ht').1]
    linarith
  -- the last time at which the budget is not exhausted
  obtain ⟨tf, htf⟩ : ∃ tf, IsGreatest {t : ℝ | t ∈ Icc t₁ tm ∧ 0 ≤ F t} tf := by
    have hcl : IsClosed {t : ℝ | t ∈ Icc t₁ tm ∧ 0 ≤ F t} :=
      hFc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    exact (isCompact_Icc.of_isClosed_subset hcl fun t ht => ht.1).exists_isGreatest
      ⟨t₁, ⟨le_rfl, h1m⟩, by rw [hF1]; exact hτ⟩
  have hsub : Icc t₁ tf ⊆ Icc t₁ tm := Icc_subset_Icc le_rfl htf.1.1.2
  obtain ⟨tc, hcross, hc1, hc2⟩ := exists_crossing (T := p.T) htf.1.1.1 (hFc.mono hsub)
    (hFmono.mono hsub)
  have hF0 : ∀ t ∈ Icc t₁ tf, 0 ≤ F t := fun t ht =>
    htf.1.2.trans (hFanti t (hsub ht) tf (hsub ⟨htf.1.1.1, le_rfl⟩) ht.2)
  have hG0 : ∀ t ∈ Icc t₁ tf, 0 ≤ G t := fun t ht => by
    rw [hGd]
    exact le_min (hF0 t ht) (sub_nonneg.2 ((hsub ht).2.trans htmT))
  have hGT : ∀ t, t + G t ≤ p.T := fun t => by
    rw [hGd]
    linarith [min_le_right (F t) (p.T - t)]
  -- the optimizer is one of the candidates
  have hv : v ≤ w p.T := h3 ▸ hw.strictMono.monotone hμT
  have ht₂m' : t₂ ∈ Icc t₁ tm := ⟨h12.le, ht₂m.le⟩
  have hval₂ := hvals (t := t₂) (g := μ) (v' := v) (w' := w) ht₂m' hμ hμT (by rw [hZ2]; exact hw)
    (by rw [hZ2]; exact huv) hv h3
  rw [hZ2] at hval₂
  have hγδ : 0 < p.γ * (p.σf - p.σs) := mul_pos hγ hδ
  have hμF : μ ≤ F t₂ := by
    have h4 : 0 ≤ p.γ * (p.σf - p.σs) * (F t₂ - μ) := by linarith [hval₂.2]
    linarith [nonneg_of_mul_nonneg_right h4 hγδ]
  have ht₂f : t₂ ∈ Icc t₁ tf := ⟨h12.le, htf.2 ⟨ht₂m', hμ.trans hμF⟩⟩
  have hμG : μ = G t₂ := by
    rw [hGd]
    refine le_antisymm (le_min hμF (by linarith)) ?_
    rcases hK.tight with h4 | h4
    · rw [hval₂.1] at h4
      have := le_of_mul_le_mul_left h4 hγ
      exact (min_le_right _ _).trans (by linarith)
    · have h5 : p.γ * (p.σf - p.σs) * (F t₂ - μ) ≤ 0 := by linarith [hval₂.2]
      refine (min_le_left _ _).trans (not_lt.1 fun h6 => ?_)
      exact absurd (mul_pos hγδ (sub_pos.2 h6)) (not_lt.2 h5)
  -- the candidate trajectories
  have hcand : ∀ t, ∃ v' w', t ∈ Icc t₁ tf → Z t ≤ v' ∧ v' ≤ w' p.T ∧
      CurveRun p E e (Z t) v' w' ∧ w' t = Z t ∧ w' (t + G t) = v' := fun t => by
    by_cases ht : t ∈ Icc t₁ tf
    · obtain ⟨v', w', h4⟩ := h.exists_cand hp ⟨hZ1 ▸ hZle ht.1, hZm t (hsub ht).2⟩
        (ht₁.1.trans ht.1) (htE t ht.1 (hZm t (hsub ht).2)) (hG0 t ht) (hGT t)
      exact ⟨v', w', fun _ => h4⟩
    · exact ⟨0, w, fun h4 => absurd h4 ht⟩
  choose V W hVW using hcand
  have hZI : ∀ t ∈ Icc t₁ tf, Z t ∈ Icc b m := fun t ht =>
    ⟨hZ1 ▸ hZle ht.1, hZm t (hsub ht).2⟩
  have hw1 : ∀ t ∈ Icc t₁ tf, W t t₁ = b := fun t ht =>
    (hVW t ht).2.2.1.reach hE hp hb0 (hZI t ht).1 (hyp h.hbm.le) ht₁ htE1
  have hearly : ∀ t ∈ Icc t₁ tf, ∀ r ∈ Icc 0 t₁, W t r = w r ∧ w r ≤ b := fun t ht r hr => by
    have hr' : r ∈ Icc 0 p.T := ⟨hr.1, hr.2.trans ht₁.2⟩
    have h4 : w r ≤ b := h1 ▸ hw.strictMono.monotone hr.2
    refine ⟨((hw.run.eq_of_eqOn (hVW t ht).2.2.1.run hγ (hE.crv_continuous hp.hσ _ _ _)
      (hE.crv_continuous hp.hσ _ _ _) hr') fun q hq => ?_).symm, h4⟩
    rw [crv_of_le ((hq.2.trans h4).trans hu.1.le), crv_of_le ((hq.2.trans h4).trans (hZI t ht).1)]
  have hwb : ∀ t ∈ Icc t₁ tf, ∫ r in t..(t + G t),
      (p.σf * cx p E (Z t) (V t) (W t) r - 1) / cy p E (Z t) (V t) (W t) r =
        wL p E (Z t) (V t) / p.γ := fun t ht =>
    (hVW t ht).2.2.1.switch_int hE hp (ht₁.1.trans ht.1) (by linarith [hG0 t ht]) (hGT t)
      (hVW t ht).2.2.2.1 (hVW t ht).2.2.2.2
  have hcv : ∀ t ∈ Icc t₁ tf, tim p E (Z t) (V t) (V t) = p.γ * (t + G t) ∧
      bud p E (Z t) (V t) =
        p.γ * (p.σf - p.σs) * p.τ - p.γ * (p.σf - p.σs) * (F t - G t) := fun t ht =>
    hvals (hsub ht) (hG0 t ht) (hGT t) (hVW t ht).2.2.1 (hVW t ht).1 (hVW t ht).2.1
      (hVW t ht).2.2.2.2
  have hV2 : V t₂ = v := by
    have h4 := hVW t₂ ht₂f
    rw [hZ2, ← hμG] at h4
    exact h4.2.2.1.end_unique hw hE hp ⟨by linarith [ht₂.1], hμT⟩ h4.2.2.2.2 h3
  have htcI : tc ∈ Icc t₁ tf := hcross.1
  -- which constraint binds
  have T1 : ∀ t ∈ Ioc t₁ tc, bud p E (Z t) (V t) = p.γ * (p.σf - p.σs) * p.τ := fun t ht => by
    have h4 : t + F t ≤ p.T := by
      rcases ht.2.eq_or_lt with h5 | h5
      · rw [h5]
        exact hc2 (h5 ▸ ht.1)
      · exact (hcross.2.1 t ⟨ht.1.le, h5⟩).le
    rw [(hcv t ⟨ht.1.le, ht.2.trans htcI.2⟩).2, hGd, min_eq_left (by linarith)]
    ring
  have T2 : tc < tf → ∀ t ∈ Icc tc tf, tim p E (Z t) (V t) (V t) = p.γ * p.T := fun h4 t ht => by
    have h5 : p.T ≤ t + F t := by
      rcases ht.1.eq_or_lt with h6 | h6
      · rw [← h6]
        exact hc1 h4
      · exact (hcross.2.2.1 t ⟨h6, ht.2⟩).le
    rw [(hcv t ⟨htcI.1.trans ht.1, ht.2⟩).1, hGd, min_eq_right (by linarith), add_sub_cancel]
  have N1 : ∀ t ∈ Ioc t₁ tc, ∀ t' ∈ Ioc t₁ tc, t < t' → wL p E (Z t) (V t) ≤ 0 →
      0 ≤ wL p E (Z t') (V t') → False := fun t ht t' ht' h4 h5 h6 => by
    have h7 : t ∈ Icc t₁ tf := ⟨ht.1.le, ht.2.trans htcI.2⟩
    have h8 : t' ∈ Icc t₁ tf := ⟨ht'.1.le, ht'.2.trans htcI.2⟩
    refine (h.ne_of_sign hp (hZI t h7) (hZI t' h8) (hZlt h4) (hVW t h7).1 (hVW t' h8).1
      ((hVW t h7).2.2.1.pos hp (hVW t h7).2.1) ((hVW t' h8).2.2.1.pos hp (hVW t' h8).2.1)).1
        h5 h6 ?_
    rw [T1 t ht, T1 t' ht']
  have N2 : tc < tf → ∀ t ∈ Icc tc tf, ∀ t' ∈ Icc tc tf, t < t' →
      wL p E (Z t) (V t) ≤ 1 / p.K → 1 / p.K ≤ wL p E (Z t') (V t') → False :=
    fun h0 t ht t' ht' h4 h5 h6 => by
      have h7 : t ∈ Icc t₁ tf := ⟨htcI.1.trans ht.1, ht.2⟩
      have h8 : t' ∈ Icc t₁ tf := ⟨htcI.1.trans ht'.1, ht'.2⟩
      refine (h.ne_of_sign hp (hZI t h7) (hZI t' h8) (hZlt h4) (hVW t h7).1 (hVW t' h8).1
        ((hVW t h7).2.2.1.pos hp (hVW t h7).2.1) ((hVW t' h8).2.2.1.pos hp (hVW t' h8).2.1)).2
          h5 h6 ?_
      rw [T2 h0 t ht, T2 h0 t' ht']
  -- the local conditions at the optimizer
  have hu0 : 0 < u := h.hb.trans hu.1
  have hW2 : wL p E (Z t₂) (V t₂) = wL p E u v := by rw [hZ2, hV2]
  have hyu : yE p E u = p.K := h.yE_eq huI
  have K0 : 0 ≤ wL p E (Z t₂) (V t₂) := hW2 ▸ hK.l1 hu0
  have K1 : wL p E (Z t₂) (V t₂) ≤ 1 / p.K := by
    rw [hW2, ← hyu]
    exact hK.r2
  have K2 : t₂ < tc → wL p E (Z t₂) (V t₂) = 0 := fun h4 => by
    refine le_antisymm (not_lt.1 fun h5 => ?_) K0
    rw [hW2] at h5
    have h6 := hK.r1 h5
    rw [hval₂.1] at h6
    have h7 := le_of_mul_le_mul_left h6 hγ
    have h8 := hcross.2.1 t₂ ⟨h12.le, h4⟩
    linarith
  have K3 : tc < t₂ → wL p E (Z t₂) (V t₂) = 1 / p.K := fun h4 => by
    refine le_antisymm K1 (not_lt.1 fun h5 => ?_)
    rw [hW2, ← hyu] at h5
    have h6 := hK.l2 hu0 h5
    have h7 : p.γ * (p.σf - p.σs) * (F t₂ - μ) ≤ 0 := by linarith [hval₂.2]
    have h8 := hcross.2.2.1 t₂ ⟨h4, ht₂f.2⟩
    exact absurd (mul_pos hγδ (by linarith : 0 < F t₂ - μ)) (not_lt.2 h7)
  have htctf : tc < t₂ → tc < tf := fun h4 => h4.trans_le ht₂f.2
  refine ⟨tf, tc, htf, fun t ht => (hF t ht).2, hFmono.mono hsub, hcross, ht₂f, hμG,
    fun t => cx p E (Z t) (V t) (W t), fun t => cy p E (Z t) (V t) (W t), fun t ht => ?_, ?_⟩
  · obtain ⟨h4, h5, h6, h7, h8⟩ := hVW t ht
    refine ⟨(h6.controlled hE hp (hb0.trans (hZI t ht).1) h4).congr hp.hT.le fun r _ =>
      h.control_eq h6 (hZI t ht) (hw1 t ht) h7 h8 r, fun r hr => h6.positive hp hr,
      fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · obtain ⟨h9, h10⟩ := hearly t ht r hr
      simp only [(hxy r ⟨hr.1, hr.2.trans ht₁.2⟩).1, cx, h9, crv_of_le (h10.trans hu.1.le),
        crv_of_le (h10.trans (hZI t ht).1)]
    · obtain ⟨h9, h10⟩ := hearly t ht r hr
      simp only [(hxy r ⟨hr.1, hr.2.trans ht₁.2⟩).2, cy, h9, crv_of_le (h10.trans hu.1.le),
        crv_of_le (h10.trans (hZI t ht).1)]
    · exact (hline h6 (hZI t ht).2 r hr.1 (hr.2.trans ((hsub ht).2.trans htmT)) (hZle hr.2)).2
  · intro wb
    have hwb' : ∀ t ∈ Icc t₁ tf, wb t = wL p E (Z t) (V t) / p.γ := hwb
    clear_value wb
    have hk : 1 / (p.γ * p.K) = 1 / p.K / p.γ := by field_simp
    have h2z : ∀ t ∈ Icc t₁ tf, (wb t = 0 ↔ wL p E (Z t) (V t) = 0) ∧
        (wb t = 1 / (p.γ * p.K) ↔ wL p E (Z t) (V t) = 1 / p.K) := fun t ht => by
      rw [hwb' t ht, hk, div_left_inj₀ hγ.ne', div_eq_zero_iff]
      exact ⟨or_iff_left hγ.ne', Iff.rfl⟩
    rw [(h2z t₂ ht₂f).1, (h2z t₂ ht₂f).2, hwb' tc htcI, hk, div_le_div_iff_of_pos_right hγ,
      div_lt_div_iff_of_pos_right hγ]
    refine ⟨fun h4 => ?_, fun h4 => ?_, fun h4 => ?_⟩
    · have h4' : wL p E (Z tc) (V tc) ≤ 0 := by
        by_contra h5
        exact absurd (div_pos (not_le.1 h5) hγ) (not_lt.2 h4)
      have h5 : t₂ ≤ tc := not_lt.1 fun h6 => N2 (htctf h6) tc ⟨le_rfl, htcI.2⟩ t₂
        ⟨h6.le, ht₂f.2⟩ h6 (h4'.trans (one_div_pos.2 hK0).le) (K3 h6).ge
      have h6 : wL p E (Z t₂) (V t₂) = 0 := by
        rcases h5.eq_or_lt with h7 | h7
        · exact le_antisymm (by rw [h7]; exact h4') K0
        · exact K2 h7
      refine ⟨⟨h12, h5⟩, h6, fun t ht h7 => ?_⟩
      rw [(h2z t ⟨ht.1.le, ht.2.trans htcI.2⟩).1] at h7
      rcases lt_trichotomy t t₂ with h8 | h8 | h8
      · exact (N1 t ht t₂ ⟨h12, h5⟩ h8 h7.le h6.ge).elim
      · exact h8
      · exact (N1 t₂ ⟨h12, h5⟩ t ht h8 h6.le h7.ge).elim
    · have h4' : 0 < wL p E (Z tc) (V tc) := by
        by_contra h5
        exact absurd (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h5) hγ.le) (not_le.2 h4.1)
      rcases lt_trichotomy t₂ tc with h5 | h5 | h5
      · exact (N1 t₂ ⟨h12, h5.le⟩ tc ⟨h12.trans h5, le_rfl⟩ h5 (K2 h5).le h4'.le).elim
      · exact h5
      · exact (N2 (htctf h5) tc ⟨le_rfl, htcI.2⟩ t₂ ⟨h5.le, ht₂f.2⟩ h5 h4.2 (K3 h5).ge).elim
    · have h5 : tc < t₂ := by
        rcases lt_trichotomy t₂ tc with h6 | h6 | h6
        · exact (N1 t₂ ⟨h12, h6.le⟩ tc ⟨h12.trans h6, le_rfl⟩ h6 (K2 h6).le
            ((one_div_pos.2 hK0).trans h4).le).elim
        · rw [h6] at K1
          exact absurd h4 (not_lt.2 K1)
        · exact h6
      have h0 := htctf h5
      have h6 : t₂ < tf := by
        refine lt_of_le_of_ne ht₂f.2 fun h7 => ?_
        have h8 := hcross.2.2.1 t₂ ⟨h5, ht₂f.2⟩
        have h9 : 0 < F t₂ := by linarith
        have h10 := (hFc.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds h12 ht₂m)
        have h11 := (h10.eventually (lt_mem_nhds h9)).and (gt_mem_nhds ht₂m)
        obtain ⟨q, ⟨h11, h12'⟩, h13⟩ := ((h11.filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin : Ioi t₂ ∈ 𝓝[>] t₂)).exists
        have h13' : t₂ < q := h13
        exact absurd (htf.2 ⟨⟨(h12.trans h13').le, h12'.le⟩, h11.le⟩)
          (not_le.2 (h7 ▸ h13'))
      refine ⟨⟨h5, h6⟩, K3 h5, fun t ht h7 => ?_⟩
      have ht' : t ∈ Icc tc tf := Ioo_subset_Icc_self ht
      have ht2 : t₂ ∈ Icc tc tf := ⟨h5.le, h6.le⟩
      rw [hwb' t ⟨htcI.1.trans ht'.1, ht'.2⟩, div_left_inj₀ hγ.ne'] at h7
      rcases lt_trichotomy t t₂ with h8 | h8 | h8
      · exact (N2 h0 t ht' t₂ ht2 h8 h7.le (K3 h5).ge).elim
      · exact h8
      · exact (N2 h0 t₂ ht2 t ht' h8 (K3 h5).le h7.ge).elim

/-- On the horizon, the control of a curve run is the four-phase control of the optimizer. -/
private theorem Arc.four_phase {p : Parameters} {E e : ℝ → ℝ} {B : Set ℝ} {b m : ℝ}
    (h : Arc p E e B b m) {a : Intervention} {u v t₁ t₂ μ : ℝ} {w : ℝ → ℝ}
    (hw : CurveRun p E e u v w) (hu : u ∈ Icc b m) (h1 : w t₁ = b) (h2 : w t₂ = u)
    (h3 : w (t₂ + μ) = v)
    (hxy : ∀ t ∈ Icc 0 p.T, a.x t = cx p E u v w t ∧ a.y t = cy p E u v w t)
    (hσ : a.σ =ᵐ[volume.restrict (Icc 0 p.T)] cσ p e u v w) :
    a.σ =ᵐ[volume.restrict (Icc 0 p.T)] fourPhaseControl p a.x t₁ t₂ μ := by
  filter_upwards [hσ, ae_restrict_mem measurableSet_Icc] with t h4 h5
  rw [h4, h.control_eq hw hu h1 h2 h3]
  simp only [fourPhaseControl, (hxy t h5).1]

/-- The optimizer follows the free solution until its first capacity hit. -/
private theorem Arc.free_phase {p : Parameters} {E e : ℝ → ℝ} {B : Set ℝ} {b m : ℝ}
    (h : Arc p E e B b m) (hp : Std p) {a : Intervention} {u v t₁ : ℝ} {w : ℝ → ℝ}
    (hw : CurveRun p E e u v w) (hu : b ≤ u)
    (hbK : yC (p.x₀ + p.y₀) p.σf b (Real.log p.x₀) = p.K)
    (hbl : ∀ q < b, yC (p.x₀ + p.y₀) p.σf q (Real.log p.x₀) < p.K)
    (hxy : ∀ t ∈ Icc 0 p.T, a.x t = cx p E u v w t ∧ a.y t = cy p E u v w t)
    (ht₁ : t₁ ∈ Icc 0 p.T) (h1 : w t₁ = b) :
    ∃ S I R : ℝ → ℝ, MathlibExt.Biology.Epidemiology.SIR.IsSolution (p.γ * p.σf) p.γ 1 S I R ∧
      S 0 = p.x₀ ∧ I 0 = p.y₀ ∧ R 0 = 1 - p.x₀ - p.y₀ ∧
      IsLeast {t : ℝ | t ∈ Icc 0 p.T ∧ I t = p.K} t₁ ∧
      EqOn a.x S (Icc 0 t₁) ∧ EqOn a.y I (Icc 0 t₁) := by
  obtain ⟨S, I, R, hs, hS0, hI0, hR0, hr, hSI⟩ := free_solution hp
  have hlow : ∀ t ∈ Icc 0 t₁, w t ≤ b ∧ w t = p.x₀ + p.y₀ - S t - I t := fun t ht => by
    have h2 : w t ≤ b := h1 ▸ hw.strictMono.monotone ht.2
    refine ⟨h2, hw.run.eq_of_eqOn hr hp.hγ (h.bar.crv_continuous hp.hσ _ _ _) continuous_const
      ⟨ht.1, ht.2.trans ht₁.2⟩ fun q hq => ?_⟩
    rw [crv_of_le ((hq.2.trans h2).trans hu), h.low q (hq.2.trans h2)]
  have hx : EqOn a.x S (Icc 0 t₁) := fun t ht => by
    obtain ⟨h2, h3⟩ := hlow t ht
    rw [(hxy t ⟨ht.1, ht.2.trans ht₁.2⟩).1, cx, crv_of_le (h2.trans hu), h.low _ h2,
      (hSI t ht.1).1, ← h3]
  have hy : EqOn a.y I (Icc 0 t₁) := fun t ht => by
    obtain ⟨h2, h3⟩ := hlow t ht
    rw [(hxy t ⟨ht.1, ht.2.trans ht₁.2⟩).2, cy, crv_of_le (h2.trans hu), h.low _ h2,
      (hSI t ht.1).2, ← h3]
  refine ⟨S, I, R, hs, hS0, hI0, hR0, ⟨⟨ht₁, ?_⟩, fun t ht => ?_⟩, hx, hy⟩
  · rw [(hSI t₁ ht₁.1).2, ← (hlow t₁ ⟨ht₁.1, le_rfl⟩).2, h1, hbK]
  · by_contra h2
    push Not at h2
    have h3 := (hSI t ht.1.1).2
    rw [← (hlow t ⟨ht.1.1, h2.le⟩).2, ht.2] at h3
    exact absurd h3 (hbl _ (h1 ▸ hw.strictMono h2)).ne'

/-- Optimal SIR intervention under a hospital-capacity constraint. For given unconstrained
and constrained optimizers — assuming the unconstrained optimum is unique up to a.e. control
equality, the selected constrained optimum ends strictly below `K`, and if the unconstrained
trajectory breaches `K` then `x(s) > 1 / (σf)` holds at every `ContactOrExit` of the selected
trajectory — the constrained control is unique up to almost-everywhere equality and has
free–boundary–strict–free form. An inactive constraint recovers the unconstrained optimizer.
In the active case the boundary begins at the first uncontrolled capacity hit, and the
remaining switching time satisfies the three-case characterization.

The horizon and strict-measure allowance satisfy `0 ≤ τ < T`, with the strict upper bound
required by the source's "with τ < T given". State equations use their integral formulation;
control bounds, uniqueness, and switching formulas are interpreted almost everywhere, so
values at switching times do not affect the optimization problem.
The first zero case uses `(t₁, tc]`, including `w_b(tc) = 0`, as in the source's proof.
Candidate trajectories in `w_b(t)` depend on `t` and need not satisfy capacity after their
strict arc. Positivity and normalization in `Admissible` specify the physical SIR states.

Source: Rocío Balderrama, Mariana Inés Prieto, Constanza Sánchez de la Vega and Federico
Vazquez, *Optimal control for a SIR model with limited hospitalised patients*, Theorems 2.1
and 4.1, arXiv:2406.06770, https://doi.org/10.48550/arXiv.2406.06770;
Mathematical Biosciences 378 (2024), 109317, https://doi.org/10.1016/j.mbs.2024.109317. -/
public theorem optimal_control_and_switching_times (p : Parameters)
    (hγ : 0 < p.γ) (hσs : 0 ≤ p.σs) (hσsf : p.σs < p.σf) (hσs₁ : p.σs < 1)
    (hT : 0 < p.T) (hτ : 0 ≤ p.τ) (hτT : p.τ < p.T)
    (hx₀ : 0 < p.x₀) (hy₀ : 0 < p.y₀) (hpopulation : p.x₀ + p.y₀ ≤ 1)
    (hK : p.y₀ < p.K) (a₀ a : Intervention)
    (hoptimal₀ : Optimal p false a₀)
    (hunique₀ : ∀ b : Intervention, Optimal p false b → SameControl p b a₀)
    (hoptimal : Optimal p true a) (hterminal : a.y p.T < p.K)
    (hcontact : (∃ t ∈ Icc 0 p.T, p.K < a₀.y t) →
      ∀ s : ℝ, ContactOrExit p a.y s → 1 / p.σf < a.x s) :
    (∀ b : Intervention, Optimal p true b → SameControl p b a) ∧
    ∃ t₁ t₂ μ : ℝ,
      0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ 0 ≤ μ ∧ t₂ + μ ≤ p.T ∧
      a.σ =ᵐ[volume.restrict (Icc 0 p.T)] fourPhaseControl p a.x t₁ t₂ μ ∧
      (∀ t ∈ Ioc t₁ t₂, a.y t = p.K) ∧
      ((∀ t ∈ Icc 0 p.T, a₀.y t ≤ p.K) → t₁ = t₂ ∧ SameControl p a a₀) ∧
      ((∃ t ∈ Icc 0 p.T, p.K < a₀.y t) →
        t₁ < t₂ ∧
        ∃ S I R : ℝ → ℝ,
          MathlibExt.Biology.Epidemiology.SIR.IsSolution (p.γ * p.σf) p.γ 1 S I R ∧
          S 0 = p.x₀ ∧ I 0 = p.y₀ ∧ R 0 = 1 - p.x₀ - p.y₀ ∧
          IsLeast {t : ℝ | t ∈ Icc 0 p.T ∧ I t = p.K} t₁ ∧
          EqOn a.x S (Icc 0 t₁) ∧ EqOn a.y I (Icc 0 t₁) ∧
          (∀ t ∈ Icc t₁ t₂,
            a.y t = p.K ∧ a.x t = a.x t₁ - p.γ * p.K * (t - t₁)) ∧
          let F := boundaryBudget p t₁ (a.x t₁)
          let tm := min p.T (t₁ + (a.x t₁ - 1 / p.σf) / (p.γ * p.K))
          let G := fun t => min (F t) (p.T - t)
          ∃ tf tc : ℝ,
            IsGreatest {t : ℝ | t ∈ Icc t₁ tm ∧ 0 ≤ F t} tf ∧
            (∀ t ∈ Icc t₁ tm, 0 < 1 - p.γ * p.K * (t - t₁) / a.x t₁) ∧
            StrictMonoOn (fun t => t + F t) (Icc t₁ tf) ∧
            BudgetCrossing p.T t₁ tf tc F ∧ t₂ ∈ Icc t₁ tf ∧ μ = G t₂ ∧
            ∃ X Y : ℝ → ℝ → ℝ,
              (∀ t ∈ Icc t₁ tf,
                ControlledTrajectory p (fourPhaseControl p (X t) t₁ t (G t)) (X t) (Y t) ∧
                (∀ r ∈ Icc 0 p.T, 0 < X t r ∧ 0 < Y t r ∧ X t r + Y t r ≤ 1) ∧
                EqOn (X t) a.x (Icc 0 t₁) ∧ EqOn (Y t) a.y (Icc 0 t₁) ∧
                (∀ r ∈ Icc t₁ t,
                  Y t r = p.K ∧ X t r = a.x t₁ - p.γ * p.K * (r - t₁))) ∧
              let wb := fun t => ∫ r in t..(t + G t), (p.σf * X t r - 1) / Y t r
              (wb tc ≤ 0 →
                t₂ ∈ Ioc t₁ tc ∧ wb t₂ = 0 ∧ ∀ t ∈ Ioc t₁ tc, wb t = 0 → t = t₂) ∧
              (0 < wb tc ∧ wb tc ≤ 1 / (p.γ * p.K) → t₂ = tc) ∧
              (1 / (p.γ * p.K) < wb tc →
                t₂ ∈ Ioo tc tf ∧ wb t₂ = 1 / (p.γ * p.K) ∧
                  ∀ t ∈ Ioo tc tf, wb t = 1 / (p.γ * p.K) → t = t₂))
    := by
  have hp : Std p := ⟨hγ, hσs, hσsf, hσs₁, hT, hτT, hx₀, hy₀, hpopulation, hK⟩
  by_cases hin : ∀ t ∈ Icc 0 p.T, a₀.y t ≤ p.K
  · obtain ⟨h1, t₁, μ, h2, h3, h4, h5⟩ := inactive_case hp hoptimal₀ hunique₀ hoptimal hin
    have h6 := h1 a hoptimal
    exact ⟨fun b hb => (h1 b hb).trans h6.symm, t₁, t₁, μ, h2, le_rfl, h3, h4, h5,
      fun t ht => absurd ht.2 (not_le.2 ht.1), fun _ => ⟨rfl, h6⟩,
      fun ⟨t, ht, h7⟩ => absurd (hin t ht) (not_le.2 h7)⟩
  · have hact : ∃ t ∈ Icc 0 p.T, p.K < a₀.y t := by
      push Not at hin
      exact hin
    obtain ⟨t₀, ht₀, hK₀⟩ := hact
    obtain ⟨b, hb, hbK, hbx, hbl⟩ := exists_hit hp hoptimal₀.1 ht₀ hK₀
    obtain ⟨E, e, B, hA⟩ := exists_arc hp hb hbK hbx
    obtain ⟨u, v, w, hw, hu, huv, hv, huT, hbud, hL, hxy, hσ, hroom, ht⟩ :=
      hA.start_mem hp hoptimal₀ hoptimal hterminal (hcontact ⟨t₀, ht₀, hK₀⟩) ⟨t₀, ht₀, hK₀⟩
    have hKK := hA.curve_kkt hp hoptimal hw hu huv hv huT hbud hL hroom ht
    have hu0 : 0 ≤ u := hb.le.trans hu.1.le
    obtain ⟨t₁, ht₁, h1⟩ := hw.run.exists_time hT.le ⟨hb.le, hu.1.le.trans (huv.trans hv)⟩
    obtain ⟨t₂, ht₂, h2⟩ := hw.run.exists_time hT.le ⟨hu0, huv.trans hv⟩
    obtain ⟨t₃, ht₃, h3⟩ := hw.run.exists_time hT.le ⟨hu0.trans huv, hv⟩
    have h12 : t₁ < t₂ := by
      rw [← hw.strictMono.lt_iff_lt, h1, h2]
      exact hu.1
    have h23 : t₂ ≤ t₃ := by
      rw [← hw.strictMono.le_iff_le, h2, h3]
      exact huv
    have h3' : w (t₂ + (t₃ - t₂)) = v := by rw [add_sub_cancel, h3]
    have hT₃ : t₂ + (t₃ - t₂) ≤ p.T := by
      rw [add_sub_cancel]
      exact ht₃.2
    obtain ⟨hline, hcases⟩ := hA.switching hp hτ hw hu huv huT hKK hbud hxy ht₁ h1 ht₂ h2
      (sub_nonneg.2 h23) hT₃ h3'
    obtain ⟨S, I, R, hs, hS0, hI0, hR0, hleast, hSx, hIy⟩ :=
      hA.free_phase hp hw hu.1.le hbK hbl hxy ht₁ h1
    exact ⟨fun c hc => hA.active_unique hp hoptimal hc hw hu huv hv hL hσ hKK, t₁, t₂, t₃ - t₂,
      ht₁.1, h12.le, sub_nonneg.2 h23, hT₃,
      hA.four_phase hw ⟨hu.1.le, hu.2.le⟩ h1 h2 h3' hxy hσ,
      fun t ht => (hline t ⟨ht.1.le, ht.2⟩).1, fun h => absurd h hin,
      fun _ => ⟨h12, S, I, R, hs, hS0, hI0, hR0, hleast, hSx, hIy, hline, hcases⟩⟩

end WantedExt.Biology.SIRHospitalCapacity
