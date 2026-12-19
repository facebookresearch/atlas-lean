/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Domains.Biology.Epidemiology.SIRAsymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The SIR model under a fixed-duration lockdown

A social-distancing control `u(t)`, with `u = 1` meaning no restriction and `u = 0` a complete
lockdown, scales the contact rate of the normalized SIR model:

  `S' = -u(t) β S I`,   `I' = u(t) β S I - γ I`,

with transmission rate `β`, removal rate `γ`, basic reproduction number `R₀ = β / γ`
(`basicReproductionNumber`) and herd-immunity threshold `S_herd = γ / β = 1 / R₀`
(`herdImmunityThreshold`). Solutions are taken in integral (Carathéodory) form (`IsSolution`), so
that measurable bounded controls are allowed, in particular the bang-bang lockdown `u_{T,T'}`
equal to `α` on `[T, T']` and to `1` elsewhere (`lockdownControl`). The controls with
`α ≤ u ≤ 1` on a window `[T, T']` and `u = 1` elsewhere form the set `U_{α,T,T'}` (`controlSet`).

The function `Φ_R(S, I) = S + I - R⁻¹ log S` (`finalSizeInvariant`) governs the final size: its
derivative along a trajectory is `(β u / R - γ) I`, so `Φ_{R₀}` is conserved by the uncontrolled
flow and decreases during distancing, and once the control is released for good the limit
`S_∞ = lim S(t)` is the root in `[0, S_herd]` of `Φ_{R₀}(S_∞, 0) = Φ_{R₀}(S, I)` evaluated at the
release time. Maximizing `S_∞`, that is minimizing the final size `1 - S_∞`, therefore amounts
to minimizing `Φ_{R₀}` at the end of the lockdown.

## Main results

* `hasDerivAt_finalSizeInvariant`: at a time where `S ≠ 0` and the controlled equations hold
  classically with `u = c`, `d/dt Φ_R(S, I) = (β c / R - γ) I`.
* `IsSolution.finalSizeInvariant_eq_of_eqOn`: for `β ≠ 0`, on an interval `[a, b]` with `0 ≤ a`
  such that `u = c ≠ 0` on `(a, b)` and `S(a) > 0`, `Φ_{c R₀}` is conserved; for `c = 1` this is
  conservation of `Φ_{R₀}` without distancing.
* `existsUnique_finalSizeInvariant_zero_eq`, `finalSizeInvariant_zero_le_iff`: for `R ≥ 1` every
  value `Φ_R(S, I)` with `S > 0`, `I ≥ 0` equals `Φ_R(x, 0)` for exactly one `x ∈ [0, 1/R]`, and
  on `(0, 1/R]` a larger value of `Φ_R(·, 0)` means a smaller `x`.
* `IsSolution.tendsto_finalSusceptible`: for `γ > 0` and `R₀ > 1`, if `u = 1` after a time
  `T' ≥ 0` with `S(T'), I(T') > 0`, then `S(t) → S_∞`, `I(t) → 0`, `0 < S_∞ < S_herd`, and
  `S_∞` is the unique root in `[0, S_herd]` of `Φ_{R₀}(S_∞, 0) = Φ_{R₀}(S(T'), I(T'))`.
* `IsSolution.finalSizeInvariant_lockdownControl`,
  `IsSolution.finalSizeInvariant_lockdownControl_zero`: for `β ≠ 0`, `0 ≤ T ≤ T'` and
  `S(0) > 0`, the value of `Φ_{R₀}` at the end of the bang-bang lockdown `u_{T,T'}`,
  `Φ_{R₀}(S_0, I_0) + R₀⁻¹ (α⁻¹ - 1) log (S(T') / S(T))` for `α > 0` and
  `Φ_{R₀}(S_0, I_0) + (e^{-γ (T' - T)} - 1) I(T)` for `α = 0`.
* `IsSolution.switchingFunction_eq_zero`: for `α = 0` the switching function `ψ` of the optimal
  start time vanishes under a complete lockdown: `ψ(T) = 0` whenever `u = 0` on `(T, T + D)`,
  `T, D ≥ 0` and `I(T) ≠ 0`.
* `isSolution_of_sir`: a solution of the Kermack–McKendrick model with population `1` is a
  solution without distancing (`u = 1`).

## References

* P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic final
  size?*, arXiv:2009.14648 (2020), Sections 2 and 4.
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Domains.Biology.Epidemiology.FixedDurationLockdownFinalSize

/-! ### Parameters, controls and the invariant -/

/-- **Basic reproduction number of the uncontrolled SIR model.** For transmission rate `β` and
removal rate `γ`, `R₀ = β / γ`; the source assumes `R₀ > 1`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 2 (`R₀ := β / γ > 1`). -/
noncomputable def basicReproductionNumber (β γ : ℝ) : ℝ := β / γ

/-- **Herd-immunity threshold.** `S_herd = γ / β`, which equals `1 / R₀`
(`herdImmunityThreshold_eq_inv`). Where `u = 1` on an open interval of `(0, ∞)`, a solution has
`I' = (β S - γ) I` there (`IsSolution.hasDerivAt_of_eqOn`); so for `β > 0` and `I > 0`, `I' > 0`
exactly when `S > S_herd`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 2, eq. (2). -/
noncomputable def herdImmunityThreshold (β γ : ℝ) : ℝ := γ / β

/-- **Final-size invariant.** `Φ_R(S, I) = S + I - R⁻¹ log S`. It is meaningful for `S > 0`; with
Lean's conventions `log 0 = 0` and `0⁻¹ = 0`, `Φ_R(0, I) = I` and `Φ_0(S, I) = S + I`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 4.1, eq. (10). -/
noncomputable def finalSizeInvariant (R S I : ℝ) : ℝ := S + I - R⁻¹ * log S

/-- **Controlled SIR system.** `(S, I)` solves `S' = -u(t) β S I`, `I' = u(t) β S I - γ I` on
`[0, ∞)` with contact control `u`, in integral (Carathéodory) form: `S` and `I` are continuous on
`[0, ∞)`, the incidence `u β S I` is interval integrable on every `[0, t]`, and for every `t ≥ 0`

  `S(t) = S(0) - ∫₀ᵗ u(s) β S(s) I(s) ds`,  `I(t) = I(0) + ∫₀ᵗ (u(s) β S(s) I(s) - γ I(s)) ds`.

The integral form admits controls that are only measurable and bounded, such as bang-bang
lockdowns, at whose switching times the derivatives of `S` and `I` jump. If `u` is constant on
an open interval `(a, b) ⊆ (0, ∞)`, then at every `t ∈ (a, b)` both `S` and `I` are
differentiable and satisfy the equations (`IsSolution.hasDerivAt_of_eqOn`). The
integrability field rules out Lean's value `0` for the integral of a non-integrable function.
Only the values of `u` on `[0, ∞)` enter, through integrals, so changing `u` on a null set does
not change the solutions.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 2, system (1). -/
structure IsSolution (β γ : ℝ) (u S I : ℝ → ℝ) : Prop where
  /-- The susceptible fraction is continuous on `[0, ∞)`. -/
  continuousOn_susceptible : ContinuousOn S (Ici 0)
  /-- The infective fraction is continuous on `[0, ∞)`. -/
  continuousOn_infected : ContinuousOn I (Ici 0)
  /-- The incidence `u β S I` is interval integrable on every `[0, t]`. -/
  intervalIntegrable_incidence :
    ∀ t, 0 ≤ t → IntervalIntegrable (fun s => u s * β * S s * I s) volume 0 t
  /-- Susceptibles are infected at rate `u β S I`. -/
  susceptible_eq : ∀ t, 0 ≤ t → S t = S 0 - ∫ s in (0 : ℝ)..t, u s * β * S s * I s
  /-- Infectives gain the new infections and are removed at rate `γ`. -/
  infected_eq : ∀ t, 0 ≤ t → I t = I 0 + ∫ s in (0 : ℝ)..t, (u s * β * S s * I s - γ * I s)

/-- **Lockdowns of bounded intensity on a window.** `U_{α,T,T'}` is the set of measurable
controls `u` with `α ≤ u(t) ≤ 1` for `t ∈ [T, T']` and `u(t) = 1` for every other `t`; the
maximal lockdown intensity is `α`, a smaller `α` allowing stricter distancing.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 2 (the set `U_{α,T,T'}` before eq. (3)). -/
def controlSet (α T T' : ℝ) : Set (ℝ → ℝ) :=
  {u | Measurable u ∧ (∀ t ∈ Icc T T', α ≤ u t ∧ u t ≤ 1) ∧ ∀ t ∉ Icc T T', u t = 1}

/-- **Bang-bang lockdown.** `u_{T,T'}(t) = α` for `t ∈ [T, T']` and `u_{T,T'}(t) = 1` otherwise:
maximal distancing during the whole window. For `0 ≤ T ≤ T'`, the source's formula
`1_{[0,T]} + α 1_{[T,T']} + 1_{[T',∞)}` agrees with `u_{T,T'}` on `[0, ∞)` except at the
switching times `T` and `T'`; solutions depend only on the values of the control on `[0, ∞)`
up to a null set.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 2, eq. (3). -/
noncomputable def lockdownControl (α T T' : ℝ) (t : ℝ) : ℝ := if t ∈ Icc T T' then α else 1

/-- **Switching function of the optimal start time.** For the infective fraction `I` of the
solution under the lockdown `u_{T,T+D}`,
`ψ(T) = 1 - I(T + D) / I(T) + (α - 1) γ ∫_T^{T+D} I(T + D) / I(t) dt`. For `D ≥ 0`, only the
values of `I` on `[T, T + D]` enter.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 2, eq. (4). -/
noncomputable def switchingFunction (γ α D : ℝ) (I : ℝ → ℝ) (T : ℝ) : ℝ :=
  1 - I (T + D) / I T + (α - 1) * γ * ∫ t in T..T + D, I (T + D) / I t

/-- **Limit of the susceptible fraction under a control.** `s` is the limit
`S_∞(u) = lim_{t → ∞} S(t)` of a solution of the controlled SIR system with control `u` and
initial state `(S₀, I₀)`; the final size of the epidemic is `1 - s`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 2 (the definition of `S_∞(u)`). -/
def IsFinalSusceptible (β γ S₀ I₀ : ℝ) (u : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ S I : ℝ → ℝ, IsSolution β γ u S I ∧ S 0 = S₀ ∧ I 0 = I₀ ∧ Tendsto S atTop (𝓝 s)

/-- **Optimal value of the fixed-duration lockdown problem.** `v` is the largest limit of the
susceptible fraction that a control with `α ≤ u ≤ 1` on a window of duration `D`, and `u = 1`
elsewhere, can reach:
`v = S_∞(u)` for some start `T ≥ 0` and some `u ∈ U_{α,T,T+D}`, and `S_∞(u) ≤ v` for every
`T ≥ 0` and every `u ∈ U_{α,T,T+D}`. So `v = max_{T ≥ 0} max_{u ∈ U_{α,T,T+D}} S_∞(u)`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 2, problem `(P_{α,D})` and eq. (6). -/
def IsOptimalFinalSusceptible (β γ α D S₀ I₀ v : ℝ) : Prop :=
  (∃ T u, 0 ≤ T ∧ u ∈ controlSet α T (T + D) ∧ IsFinalSusceptible β γ S₀ I₀ u v) ∧
    ∀ T u s, 0 ≤ T → u ∈ controlSet α T (T + D) → IsFinalSusceptible β γ S₀ I₀ u s → s ≤ v

/-- **Optimal start of a maximal lockdown.** `T* ≥ 0`, and the bang-bang lockdown
`u_{T*,T*+D}` reaches the optimal value of the fixed-duration lockdown problem.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Theorem 1 (the optimal control `u_{T*,T*+D}`). -/
def IsOptimalLockdownStart (β γ α D S₀ I₀ Tstar : ℝ) : Prop :=
  0 ≤ Tstar ∧ ∃ v, IsOptimalFinalSusceptible β γ α D S₀ I₀ v ∧
    IsFinalSusceptible β γ S₀ I₀ (lockdownControl α Tstar (Tstar + D)) v

/-- **The herd-immunity threshold is `1 / R₀`.** `γ / β = (β / γ)⁻¹`, for all real `β`, `γ`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 2, eq. (2). -/
theorem herdImmunityThreshold_eq_inv (β γ : ℝ) :
    herdImmunityThreshold β γ = (basicReproductionNumber β γ)⁻¹ :=
  (inv_div β γ).symm

/-- **Bang-bang lockdowns are admissible.** For `α ≤ 1`, `u_{T,T'} ∈ U_{α,T,T'}`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 2 (the functions `u_{T,T'}` of `U_{α,T,T'}`). -/
theorem lockdownControl_mem_controlSet {α T T' : ℝ} (hα : α ≤ 1) :
    lockdownControl α T T' ∈ controlSet α T T' := by
  refine ⟨measurable_const.ite measurableSet_Icc measurable_const, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [lockdownControl, ht, ite_true]
    exact ⟨le_rfl, hα⟩
  · simp only [lockdownControl, ht, ite_false]

private theorem lockdownControl_of_lt {α T T' t : ℝ} (ht : t < T) : lockdownControl α T T' t = 1 :=
  ite_eq_right_iff.2 fun h => absurd h.1 (not_le.2 ht)

private theorem lockdownControl_of_gt {α T T' t : ℝ} (ht : T' < t) :
    lockdownControl α T T' t = 1 :=
  ite_eq_right_iff.2 fun h => absurd h.2 (not_le.2 ht)

private theorem lockdownControl_of_mem {α T T' t : ℝ} (ht : t ∈ Icc T T') :
    lockdownControl α T T' t = α :=
  ite_eq_left_iff.2 fun h => absurd ht h

/-! ### The derivative of the invariant -/

/-- **Derivative of the final-size invariant.** If at time `t` the trajectory satisfies
`S' = -c β S I` and `I' = c β S I - γ I` (the controlled SIR equations with `u(t) = c`) and
`S(t) ≠ 0`, then for every `R`, `d/dt Φ_R(S, I) = (β c / R - γ) I(t)`. For `R = 0`, Lean's
`0⁻¹ = 0` makes both sides `-γ I(t)`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Lemma 1, eq. (11). -/
theorem hasDerivAt_finalSizeInvariant {β γ R c t : ℝ} {S I : ℝ → ℝ}
    (hS : HasDerivAt S (-(c * β * S t * I t)) t)
    (hI : HasDerivAt I (c * β * S t * I t - γ * I t) t) (hSt : S t ≠ 0) :
    HasDerivAt (fun τ => finalSizeInvariant R (S τ) (I τ)) ((β * c / R - γ) * I t) t := by
  have h := (hS.add hI).sub ((hS.log hSt).const_mul R⁻¹)
  refine h.congr_deriv ?_
  have hdiv : -(c * β * S t * I t) / S t = -(c * β * I t) := by
    field_simp
  rw [hdiv, div_eq_mul_inv]
  ring

/-! ### Solutions where the control is constant -/

private theorem hasDerivAt_primitive {f : ℝ → ℝ} {a b t : ℝ}
    (hint : IntervalIntegrable f volume 0 t) (hf : ContinuousOn f (Ioo a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right hint (hf.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hf.continuousAt (isOpen_Ioo.mem_nhds ht))

/-- **Classical derivatives where the control is constant.** Let `(S, I)` solve the controlled
SIR system with control `u`. If `u = c` on an open interval `(a, b)` with `a ≥ 0`, then at every
`t ∈ (a, b)` the solution is differentiable with `S'(t) = -c β S(t) I(t)` and
`I'(t) = c β S(t) I(t) - γ I(t)`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 2, system (1). -/
theorem IsSolution.hasDerivAt_of_eqOn {β γ : ℝ} {u S I : ℝ → ℝ} (h : IsSolution β γ u S I)
    {a b c t : ℝ} (ha : 0 ≤ a) (hu : ∀ s ∈ Ioo a b, u s = c) (ht : t ∈ Ioo a b) :
    HasDerivAt S (-(c * β * S t * I t)) t ∧ HasDerivAt I (c * β * S t * I t - γ * I t) t := by
  have ht0 : 0 < t := ha.trans_lt ht.1
  have hsub : Ioo a b ⊆ Ici 0 := fun s hs => ha.trans hs.1.le
  have hSc : ContinuousOn S (Ioo a b) := h.continuousOn_susceptible.mono hsub
  have hIc : ContinuousOn I (Ioo a b) := h.continuousOn_infected.mono hsub
  have hfc' : ContinuousOn (fun s => c * β * S s * I s) (Ioo a b) := by fun_prop
  have hfc : ContinuousOn (fun s => u s * β * S s * I s) (Ioo a b) :=
    hfc'.congr fun s hs => by simp only [hu s hs]
  have hint := h.intervalIntegrable_incidence t ht0.le
  have hIint : IntervalIntegrable (fun s => γ * I s) volume 0 t :=
    (continuousOn_const.mul (h.continuousOn_infected.mono (by
      rw [uIcc_of_le ht0.le]
      exact Icc_subset_Ici_self))).intervalIntegrable
  have hev : ∀ᶠ x in 𝓝 t, 0 ≤ x := (lt_mem_nhds ht0).mono fun x hx => hx.le
  constructor
  · have hd := (hasDerivAt_primitive hint hfc ht).const_sub (S 0)
    refine (hd.congr_of_eventuallyEq (hev.mono fun x hx => h.susceptible_eq x hx)).congr_deriv ?_
    rw [hu t ht]
  · have hd := (hasDerivAt_primitive (hint.sub hIint) (hfc.sub (continuousOn_const.mul hIc))
      ht).const_add (I 0)
    refine (hd.congr_of_eventuallyEq (hev.mono fun x hx => h.infected_eq x hx)).congr_deriv ?_
    rw [hu t ht]

private theorem eq_mul_exp_integral {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t * f t) t) :
    f b = f a * exp (∫ s in a..b, g s) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hgI : IntegrableOn g (uIcc a b) volume := by
    rw [uIcc_of_le hab]
    exact hg.integrableOn_Icc
  have hGc : ContinuousOn (fun x => ∫ s in a..x, g s) (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval hgI
    rwa [uIcc_of_le hab] at this
  have hGd : ∀ t ∈ Ioo a b, HasDerivAt (fun x => ∫ s in a..x, g s) (g t) t := fun t ht =>
    intervalIntegral.integral_hasDerivAt_right
      ((hg.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hg.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hFc : ContinuousOn (fun x => f x * exp (-∫ s in a..x, g s)) (Icc a b) :=
    hf.mul (continuous_exp.comp_continuousOn hGc.neg)
  have hFd : ∀ t ∈ Ioo a b,
      HasDerivAt (fun x => f x * exp (-∫ s in a..x, g s)) ((fun _ => (0 : ℝ)) t) t :=
    fun t ht => ((hd t ht).mul (hGd t ht).neg.exp).congr_deriv (by ring)
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope _ _ hlt hFc hFd
  rw [eq_div_iff (sub_ne_zero.2 hlt.ne'), zero_mul, intervalIntegral.integral_same, neg_zero,
    exp_zero, mul_one] at hc
  calc f b = f b * exp (-∫ s in a..b, g s) * exp (∫ s in a..b, g s) := by
        rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    _ = f a * exp (∫ s in a..b, g s) := by rw [← sub_eq_zero.1 hc.symm]

/-- **Susceptibles where the control is constant.** Let `(S, I)` solve the controlled SIR system
with control `u`. If `u = c` on `(a, b)` with `0 ≤ a ≤ b`, then
`S(b) = S(a) e^{-∫_a^b c β I}`; in particular `S(b) > 0` when `S(a) > 0`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 2, system (1). -/
theorem IsSolution.susceptible_eq_mul_exp_of_eqOn {β γ : ℝ} {u S I : ℝ → ℝ}
    (h : IsSolution β γ u S I) {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hu : ∀ s ∈ Ioo a b, u s = c) :
    S b = S a * exp (∫ s in a..b, -(c * β * I s)) := by
  have hsub : Icc a b ⊆ Ici 0 := fun s hs => ha.trans hs.1
  exact eq_mul_exp_integral hab (h.continuousOn_susceptible.mono hsub)
    (continuousOn_const.mul (h.continuousOn_infected.mono hsub)).neg
    fun t ht => (h.hasDerivAt_of_eqOn ha hu ht).1.congr_deriv (by ring)

/-- **Infectives where the control is constant.** Let `(S, I)` solve the controlled SIR system
with control `u`. If `u = c` on `(a, b)` with `0 ≤ a ≤ b`, then
`I(b) = I(a) e^{∫_a^b (c β S - γ)}`; in particular `I(b) > 0` when `I(a) > 0`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 4.4, Step 2 (the formula for `I` on the
lockdown window). -/
theorem IsSolution.infected_eq_mul_exp_of_eqOn {β γ : ℝ} {u S I : ℝ → ℝ}
    (h : IsSolution β γ u S I) {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hu : ∀ s ∈ Ioo a b, u s = c) :
    I b = I a * exp (∫ s in a..b, (c * β * S s - γ)) := by
  have hsub : Icc a b ⊆ Ici 0 := fun s hs => ha.trans hs.1
  exact eq_mul_exp_integral hab (h.continuousOn_infected.mono hsub)
    ((continuousOn_const.mul (h.continuousOn_susceptible.mono hsub)).sub continuousOn_const)
    fun t ht => (h.hasDerivAt_of_eqOn ha hu ht).2.congr_deriv (by ring)

/-- **Complete lockdown.** Let `(S, I)` solve the controlled SIR system with control `u`. If
`u = 0` on `(a, b)` with `0 ≤ a ≤ b`, then nobody is infected on `[a, b]` and the infectives decay
at rate `γ`: `S(b) = S(a)` and `I(b) = I(a) e^{-γ (b - a)}`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 4.4, Step 4 (`S` is constant during a lockdown
with `α = 0`). -/
theorem IsSolution.eq_of_eqOn_zero {β γ : ℝ} {u S I : ℝ → ℝ} (h : IsSolution β γ u S I)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hu : ∀ s ∈ Ioo a b, u s = 0) :
    S b = S a ∧ I b = I a * exp (-(γ * (b - a))) := by
  refine ⟨?_, ?_⟩
  · rw [h.susceptible_eq_mul_exp_of_eqOn ha hab hu]
    simp
  · rw [h.infected_eq_mul_exp_of_eqOn ha hab hu]
    simp only [zero_mul, zero_sub, intervalIntegral.integral_const, smul_eq_mul]
    ring_nf

/-- **Conservation of the invariant where the control is constant.** Let `(S, I)` solve the
controlled SIR system with control `u`. If `u = c ≠ 0` on `(a, b)` with `0 ≤ a ≤ b`, `β ≠ 0` and
`S(a) > 0`, then, with `R₀ = β / γ`,
`Φ_{c R₀}(S(b), I(b)) = Φ_{c R₀}(S(a), I(a))`. For `c = 1` (no distancing) this is conservation
of `Φ_{R₀}`. For `γ = 0`, Lean's `β / 0 = 0` makes it conservation of `S + I`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Lemma 1 (the conservation of `Φ_{R₀ u}` on an interval
where `u` is constant). -/
theorem IsSolution.finalSizeInvariant_eq_of_eqOn {β γ : ℝ} {u S I : ℝ → ℝ}
    (h : IsSolution β γ u S I) (hβ : β ≠ 0) {a b c : ℝ} (hc : c ≠ 0) (ha : 0 ≤ a)
    (hab : a ≤ b) (hu : ∀ s ∈ Ioo a b, u s = c) (hS : 0 < S a) :
    finalSizeInvariant (c * basicReproductionNumber β γ) (S b) (I b) =
      finalSizeInvariant (c * basicReproductionNumber β γ) (S a) (I a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  have hpos : ∀ t ∈ Icc a b, 0 < S t := fun t ht => by
    rw [h.susceptible_eq_mul_exp_of_eqOn ha ht.1 fun s hs => hu s ⟨hs.1, hs.2.trans_le ht.2⟩]
    positivity
  have hsub : Icc a b ⊆ Ici 0 := fun s hs => ha.trans hs.1
  have hSc := h.continuousOn_susceptible.mono hsub
  have hIc := h.continuousOn_infected.mono hsub
  have hcont : ContinuousOn
      (fun t => finalSizeInvariant (c * basicReproductionNumber β γ) (S t) (I t)) (Icc a b) :=
    (hSc.add hIc).sub (continuousOn_const.mul (hSc.log fun t ht => (hpos t ht).ne'))
  have hd : ∀ t ∈ Ioo a b, HasDerivAt
      (fun t => finalSizeInvariant (c * basicReproductionNumber β γ) (S t) (I t))
      ((fun _ => (0 : ℝ)) t) t := fun t ht => by
    obtain ⟨hSd, hId⟩ := h.hasDerivAt_of_eqOn ha hu ht
    have hSt := (hpos t (Ioo_subset_Icc_self ht)).ne'
    refine (hasDerivAt_finalSizeInvariant hSd hId hSt).congr_deriv ?_
    simp only [basicReproductionNumber]
    field_simp
    ring
  obtain ⟨d, -, hdd⟩ := exists_hasDerivAt_eq_slope _ _ hlt hcont hd
  rw [eq_div_iff (sub_ne_zero.2 hlt.ne'), zero_mul] at hdd
  linarith

/-! ### The final value -/

private theorem continuousOn_finalSizeInvariant_zero (R : ℝ) :
    ContinuousOn (fun x => finalSizeInvariant R x 0) (Ioi 0) :=
  (continuousOn_id.add continuousOn_const).sub
    (continuousOn_const.mul (continuousOn_id.log fun _ hx => ne_of_gt hx))

/-- **Minimum of the invariant.** For `R > 0`, `S > 0` and `I ≥ 0`,
`Φ_R(1/R, 0) ≤ Φ_R(S, I)`: on `S > 0`, `Φ_R(·, 0)` is smallest at the threshold `1/R`, and
`Φ_R(S, I) = Φ_R(S, 0) + I`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 4.1, eq. (10) (the function `Φ_R`). -/
theorem finalSizeInvariant_inv_le {R S I : ℝ} (hR : 0 < R) (hS : 0 < S) (hI : 0 ≤ I) :
    finalSizeInvariant R R⁻¹ 0 ≤ finalSizeInvariant R S I := by
  have h := log_le_sub_one_of_pos (mul_pos hR hS)
  rw [log_mul hR.ne' hS.ne'] at h
  have key : R⁻¹ * log R + R⁻¹ * log S ≤ S - R⁻¹ := by
    have hRR : R⁻¹ * (R * S - 1) = S - R⁻¹ := by
      field_simp
    rw [← mul_add, ← hRR]
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.2 hR.le)
  simp only [finalSizeInvariant, log_inv, mul_neg, sub_neg_eq_add]
  linarith

/-- **Strict decrease of `Φ_R(·, 0)` below the threshold.** For `R > 0`, the map
`x ↦ Φ_R(x, 0) = x - R⁻¹ log x` is strictly decreasing on `(0, 1/R]`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 4.1 (after Lemma 2: `S ↦ Φ_{R₀}(S, 0)` is
decreasing on `[0, S_herd]`). -/
theorem finalSizeInvariant_zero_strictAntiOn {R : ℝ} (hR : 0 < R) :
    StrictAntiOn (fun x => finalSizeInvariant R x 0) (Ioc 0 R⁻¹) := by
  have hd : ∀ x, 0 < x → HasDerivAt (fun x => finalSizeInvariant R x 0) (1 - R⁻¹ * x⁻¹) x :=
    fun x hx => ((hasDerivAt_id' x).add_const 0).sub ((hasDerivAt_log hx.ne').const_mul R⁻¹)
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 R⁻¹)
    ((continuousOn_finalSizeInvariant_zero R).mono fun x hx => hx.1) fun x hx => ?_
  rw [interior_Ioc] at hx
  rw [(hd x hx.1).deriv, sub_neg]
  have hRx : R * x < 1 := by
    have := mul_lt_mul_of_pos_left hx.2 hR
    rwa [mul_inv_cancel₀ hR.ne'] at this
  rw [← mul_inv, one_lt_inv₀ (mul_pos hR hx.1)]
  exact hRx

/-- **Unique final value in `[0, 1/R]`.** For `R ≥ 1`, `S > 0` and `I ≥ 0` there is exactly one
`x ∈ [0, 1/R]` with `Φ_R(x, 0) = Φ_R(S, I)`. (The point `x = 0`, where Lean's `log 0 = 0` gives
`Φ_R(0, 0) = 0`, is never the solution, as `Φ_R(S, I) ≥ (1 + log R) / R > 0`.) Applied with
`R = R₀` and the state at the end of a lockdown, `x` is the limit `S_∞` of the susceptible
fraction (`IsSolution.tendsto_finalSusceptible`).

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Lemma 2 (the unique solution in `[0, S_herd]`). -/
theorem existsUnique_finalSizeInvariant_zero_eq {R S I : ℝ} (hR : 1 ≤ R) (hS : 0 < S)
    (hI : 0 ≤ I) :
    ∃! x, x ∈ Icc 0 R⁻¹ ∧ finalSizeInvariant R x 0 = finalSizeInvariant R S I := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hlow := finalSizeInvariant_inv_le hR0 hS hI
  have hmin : finalSizeInvariant R R⁻¹ 0 = R⁻¹ * (1 + log R) := by
    simp only [finalSizeInvariant, log_inv]
    ring
  have hlogR : 0 ≤ log R := log_nonneg hR
  have hpos : 0 < finalSizeInvariant R S I := by
    have : 0 < R⁻¹ * (1 + log R) := by positivity
    linarith
  set c := finalSizeInvariant R S I with hc
  have hRc : 1 + log R ≤ R * c := by
    have := mul_le_mul_of_nonneg_left (hmin ▸ hlow) hR0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hR0.ne', one_mul] at this
  have hεpos : 0 < exp (-(R * c)) := exp_pos _
  have hεle : exp (-(R * c)) ≤ R⁻¹ := by
    calc exp (-(R * c)) ≤ exp (-1 + -log R) := exp_le_exp.2 (by linarith)
      _ = exp (-1) * R⁻¹ := by rw [exp_add, exp_neg (log R), exp_log hR0]
      _ ≤ 1 * R⁻¹ := mul_le_mul_of_nonneg_right (exp_le_one_iff.2 (by norm_num))
          (inv_nonneg.2 hR0.le)
      _ = R⁻¹ := one_mul _
  have hfε : c ≤ finalSizeInvariant R (exp (-(R * c))) 0 := by
    have hRR : R⁻¹ * -(R * c) = -c := by
      field_simp
    simp only [finalSizeInvariant, log_exp, hRR]
    linarith
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hεle
    ((continuousOn_finalSizeInvariant_zero R).mono fun y hy => hεpos.trans_le hy.1) ⟨hlow, hfε⟩
  refine ⟨x, ⟨⟨hεpos.le.trans hx.1, hx.2⟩, hfx⟩, ?_⟩
  rintro y ⟨hy, hfy⟩
  have hy0 : 0 < y := by
    rcases hy.1.eq_or_lt with h0 | h0
    · subst h0
      simp only [finalSizeInvariant, log_zero, mul_zero, sub_zero, add_zero] at hfy
      linarith
    · exact h0
  exact (finalSizeInvariant_zero_strictAntiOn hR0).injOn ⟨hy0, hy.2⟩
    ⟨hεpos.trans_le hx.1, hx.2⟩ (hfy.trans hfx.symm)

/-- **Maximizing the final value means minimizing the invariant.** For `R > 0` and
`x, y ∈ (0, 1/R]`, `Φ_R(x, 0) ≤ Φ_R(y, 0)` iff `y ≤ x`. With `R = R₀`, the limit `S_∞` reached
after a lockdown is larger exactly when `Φ_{R₀}` is smaller at the end of the lockdown.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 4.1 (the equivalence of problem `(P_{α,D})` with
problem (12)). -/
theorem finalSizeInvariant_zero_le_iff {R x y : ℝ} (hR : 0 < R) (hx : x ∈ Ioc 0 R⁻¹)
    (hy : y ∈ Ioc 0 R⁻¹) : finalSizeInvariant R x 0 ≤ finalSizeInvariant R y 0 ↔ y ≤ x :=
  (finalSizeInvariant_zero_strictAntiOn hR).le_iff_ge hx hy

/-- **Final value after the release of the control.** Let `γ > 0` and `R₀ = β / γ > 1`, and let
`(S, I)` solve the controlled SIR system with `u(t) = 1` for every `t > T'`, where `T' ≥ 0`,
`S(T') > 0` and `I(T') > 0`. Then `S(t) → S_∞` and `I(t) → 0` as `t → ∞`, with
`0 < S_∞ < S_herd`, `Φ_{R₀}(S_∞, 0) = Φ_{R₀}(S(T'), I(T'))`, and `S_∞` is the only
`x ∈ [0, S_herd]` with `Φ_{R₀}(x, 0) = Φ_{R₀}(S(T'), I(T'))`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Lemma 2 and Section 2 (`S_∞(u) ≤ S_herd` when `u = 1`
after a finite time). -/
theorem IsSolution.tendsto_finalSusceptible {β γ : ℝ} {u S I : ℝ → ℝ}
    (h : IsSolution β γ u S I) (hγ : 0 < γ) (hR₀ : 1 < basicReproductionNumber β γ) {T' : ℝ}
    (hT' : 0 ≤ T') (hu : ∀ t, T' < t → u t = 1) (hS : 0 < S T') (hI : 0 < I T') :
    ∃ s, Tendsto S atTop (𝓝 s) ∧ Tendsto I atTop (𝓝 0) ∧ 0 < s ∧
      s < herdImmunityThreshold β γ ∧
      finalSizeInvariant (basicReproductionNumber β γ) s 0 =
        finalSizeInvariant (basicReproductionNumber β γ) (S T') (I T') ∧
      ∀ x ∈ Icc 0 (herdImmunityThreshold β γ),
        finalSizeInvariant (basicReproductionNumber β γ) x 0 =
          finalSizeInvariant (basicReproductionNumber β γ) (S T') (I T') → x = s := by
  have hRdef : basicReproductionNumber β γ = β / γ := rfl
  have hβ : 0 < β := by
    have : γ < β := (one_lt_div hγ).1 hR₀
    linarith
  have hR₀pos : 0 < basicReproductionNumber β γ := by linarith
  have hherd := herdImmunityThreshold_eq_inv β γ
  have hu' : ∀ b, ∀ s ∈ Ioo T' b, u s = 1 := fun b s hs => hu s hs.1
  have hSpos : ∀ t, T' ≤ t → 0 < S t := fun t ht => by
    rw [h.susceptible_eq_mul_exp_of_eqOn hT' ht (hu' t)]
    positivity
  have hIpos : ∀ t, T' ≤ t → 0 < I t := fun t ht => by
    rw [h.infected_eq_mul_exp_of_eqOn hT' ht (hu' t)]
    positivity
  have hder : ∀ t, T' < t → HasDerivAt S (-(1 * β * S t * I t)) t ∧
      HasDerivAt I (1 * β * S t * I t - γ * I t) t :=
    fun t ht => h.hasDerivAt_of_eqOn hT' (hu' (t + 1)) ⟨ht, lt_add_one t⟩
  -- Conservation from `T'` to `τ = T' + 1`, where the solution is classical on a neighborhood.
  set τ := T' + 1 with hτ
  have hτT : T' < τ := lt_add_one T'
  have hcons : finalSizeInvariant (basicReproductionNumber β γ) (S τ) (I τ) =
      finalSizeInvariant (basicReproductionNumber β γ) (S T') (I T') := by
    have := h.finalSizeInvariant_eq_of_eqOn hβ.ne' one_ne_zero hT' hτT.le (hu' τ) hS
    simpa only [one_mul] using this
  -- From `τ` on, the shifted solution solves the Kermack–McKendrick model with population `1`.
  have hsir : MathlibExt.Biology.Epidemiology.SIR.IsSolution β γ 1 (fun t => S (τ + t))
      (fun t => I (τ + t)) (fun t => S τ + I τ - S (τ + t) - I (τ + t)) := by
    have hd : ∀ t, 0 ≤ t →
        HasDerivAt (fun t => S (τ + t)) (-(1 * β * S (τ + t) * I (τ + t))) t ∧
        HasDerivAt (fun t => I (τ + t)) (1 * β * S (τ + t) * I (τ + t) - γ * I (τ + t)) t :=
      fun t ht => ⟨HasDerivAt.comp_const_add τ t (hder (τ + t) (by linarith)).1,
        HasDerivAt.comp_const_add τ t (hder (τ + t) (by linarith)).2⟩
    refine ⟨fun t ht => (hd t ht).1.congr_deriv (by ring), fun t ht => (hd t ht).2.congr_deriv
      (by ring), fun t ht => (((hasDerivAt_const t (S τ + I τ)).sub (hd t ht).1).sub
        (hd t ht).2).congr_deriv (by ring)⟩
  obtain ⟨Sinf, -, hSlim, hIlim, -, -, -, -, hfs⟩ := hsir.tendsto_final_size hβ.le hγ zero_le_one
    (hSpos (τ + 0) (by linarith)).le (hIpos (τ + 0) (by linarith)).le (by simp)
  simp only [add_zero, div_one] at hfs
  have hshift : Tendsto (fun t : ℝ => t - τ) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b + τ, fun a ha => by linarith⟩
  have hSlim' : Tendsto S atTop (𝓝 Sinf) :=
    (hSlim.comp hshift).congr fun t => by simp
  have hIlim' : Tendsto I atTop (𝓝 0) :=
    (hIlim.comp hshift).congr fun t => by simp
  have hSτ := hSpos τ hτT.le
  have hIτ := hIpos τ hτT.le
  have hSinf : 0 < Sinf := by
    rw [hfs]
    positivity
  -- The invariant at the limit.
  have hΦ : finalSizeInvariant (basicReproductionNumber β γ) Sinf 0 =
      finalSizeInvariant (basicReproductionNumber β γ) (S τ) (I τ) := by
    have hlog := congrArg log hfs
    rw [log_mul hSτ.ne' (exp_pos _).ne', log_exp] at hlog
    simp only [finalSizeInvariant, hRdef]
    rw [hlog]
    field_simp
    ring
  -- `S_∞ ≤ S_herd`: otherwise `I` would increase from `τ` on.
  have hle : Sinf ≤ (basicReproductionNumber β γ)⁻¹ := by
    by_contra! hlt
    have hγS : γ < Sinf * β := by
      rw [hRdef, inv_div] at hlt
      exact (div_lt_iff₀ hβ).1 hlt
    have hSmono := MathlibExt.Biology.Epidemiology.SIR.monotoneOn_Ici_of_hasDerivAt
      (f := fun t => -S t) (a := τ) (fun t ht => (hder t (by linarith)).1.neg) fun t ht => by
        have := (hSpos t (by linarith)).le
        have := (hIpos t (by linarith)).le
        simp only [neg_neg]
        positivity
    have hSge : ∀ t, τ ≤ t → Sinf ≤ S t := fun t ht =>
      le_of_tendsto hSlim' (eventually_atTop.2 ⟨t, fun t' ht' =>
        neg_le_neg_iff.1 (hSmono ht (ht.trans ht') ht')⟩)
    have hImono := MathlibExt.Biology.Epidemiology.SIR.monotoneOn_Ici_of_hasDerivAt
      (f := I) (a := τ) (fun t ht => (hder t (by linarith)).2) fun t ht => by
        have h1 := hSge t ht.le
        have h2 := (hIpos t (by linarith)).le
        nlinarith [mul_nonneg (mul_nonneg hβ.le (sub_nonneg.2 h1)) h2,
          mul_nonneg (sub_nonneg.2 hγS.le) h2]
    have := ge_of_tendsto hIlim' (eventually_atTop.2 ⟨τ, fun t ht => hImono self_mem_Ici ht ht⟩)
    linarith
  -- `S_∞ ≠ S_herd`: `Φ_{R₀}` is smallest at `S_herd`, and `I(τ) > 0`.
  have hne : Sinf ≠ (basicReproductionNumber β γ)⁻¹ := by
    intro heq
    have h1 := finalSizeInvariant_inv_le hR₀pos hSτ (le_refl 0)
    have h2 : finalSizeInvariant (basicReproductionNumber β γ) (S τ) (I τ) =
        finalSizeInvariant (basicReproductionNumber β γ) (S τ) 0 + I τ := by
      simp only [finalSizeInvariant]
      ring
    rw [heq] at hΦ
    linarith
  have hlt : Sinf < herdImmunityThreshold β γ := hherd ▸ lt_of_le_of_ne hle hne
  obtain ⟨x₀, -, huniq⟩ :=
    existsUnique_finalSizeInvariant_zero_eq (R := basicReproductionNumber β γ) hR₀.le hS hI.le
  refine ⟨Sinf, hSlim', hIlim', hSinf, hlt, hΦ.trans hcons, fun x hx hxeq => ?_⟩
  rw [hherd] at hx hlt
  rw [huniq x ⟨hx, hxeq⟩, huniq Sinf ⟨⟨hSinf.le, hlt.le⟩, hΦ.trans hcons⟩]

/-! ### Bang-bang lockdowns -/

/-- **Positivity along a bang-bang lockdown.** Let `0 ≤ T ≤ T'`, and let `(S, I)` solve the
controlled SIR system under `u_{T,T'}` with `S(0) > 0` and `I(0) > 0`. Then `S(t) > 0` and
`I(t) > 0` for every `t ≥ 0`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 2, system (1) and eq. (3). -/
theorem IsSolution.pos_of_lockdownControl {β γ α T T' : ℝ} {S I : ℝ → ℝ}
    (h : IsSolution β γ (lockdownControl α T T') S I) (hT : 0 ≤ T) (hTT' : T ≤ T')
    (hS : 0 < S 0) (hI : 0 < I 0) {t : ℝ} (ht : 0 ≤ t) : 0 < S t ∧ 0 < I t := by
  have step : ∀ {a b c : ℝ}, 0 ≤ a → a ≤ b → (∀ s ∈ Ioo a b, lockdownControl α T T' s = c) →
      0 < S a → 0 < I a → 0 < S b ∧ 0 < I b := fun ha hab hu hSa hIa => by
    rw [h.susceptible_eq_mul_exp_of_eqOn ha hab hu, h.infected_eq_mul_exp_of_eqOn ha hab hu]
    exact ⟨by positivity, by positivity⟩
  have before : ∀ b, b ≤ T → 0 ≤ b → 0 < S b ∧ 0 < I b := fun b hb hb0 =>
    step le_rfl hb0 (fun s hs => lockdownControl_of_lt (hs.2.trans_le hb)) hS hI
  rcases le_or_gt t T with htT | htT
  · exact before t htT ht
  obtain ⟨hST, hIT⟩ := before T le_rfl hT
  rcases le_or_gt t T' with htT' | htT'
  · exact step hT htT.le (fun s hs => lockdownControl_of_mem ⟨hs.1.le, hs.2.le.trans htT'⟩)
      hST hIT
  obtain ⟨hST', hIT'⟩ := step hT hTT' (fun s hs => lockdownControl_of_mem ⟨hs.1.le, hs.2.le⟩)
    hST hIT
  exact step (hT.trans hTT') htT'.le (fun s hs => lockdownControl_of_gt hs.1) hST' hIT'

/-- **Final value of a bang-bang lockdown.** Let `γ > 0`, `R₀ = β / γ > 1` and `0 ≤ T ≤ T'`, and
let `(S, I)` solve the controlled SIR system under `u_{T,T'}` with `S(0) > 0` and `I(0) > 0`.
Then there is `s` such that `IsFinalSusceptible β γ (S 0) (I 0) (lockdownControl α T T') s`
(the susceptible fraction of some solution under `u_{T,T'}` from `(S(0), I(0))` tends to `s`),
`0 < s < S_herd` and `Φ_{R₀}(s, 0) = Φ_{R₀}(S(T'), I(T'))`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Lemma 2. -/
theorem IsSolution.isFinalSusceptible_lockdownControl {β γ α T T' : ℝ} {S I : ℝ → ℝ}
    (h : IsSolution β γ (lockdownControl α T T') S I) (hγ : 0 < γ)
    (hR₀ : 1 < basicReproductionNumber β γ) (hT : 0 ≤ T) (hTT' : T ≤ T') (hS : 0 < S 0)
    (hI : 0 < I 0) :
    ∃ s, IsFinalSusceptible β γ (S 0) (I 0) (lockdownControl α T T') s ∧ 0 < s ∧
      s < herdImmunityThreshold β γ ∧
      finalSizeInvariant (basicReproductionNumber β γ) s 0 =
        finalSizeInvariant (basicReproductionNumber β γ) (S T') (I T') := by
  obtain ⟨hST, hIT⟩ := h.pos_of_lockdownControl hT hTT' hS hI (hT.trans hTT')
  obtain ⟨s, hSlim, -, hs, hsh, hΦ, -⟩ := h.tendsto_finalSusceptible hγ hR₀ (hT.trans hTT')
    (fun t ht => lockdownControl_of_gt ht) hST hIT
  exact ⟨s, ⟨S, I, h, rfl, rfl, hSlim⟩, hs, hsh, hΦ⟩

/-- **The invariant at the end of a lockdown with `α > 0`.** Let `β ≠ 0`, `α > 0`,
`0 ≤ T ≤ T'`, and let `(S, I)` solve the controlled SIR system under `u_{T,T'}` with `S(0) > 0`.
Then, with `R₀ = β / γ`,
`Φ_{R₀}(S(T'), I(T')) = Φ_{R₀}(S(0), I(0)) + R₀⁻¹ (α⁻¹ - 1) log (S(T') / S(T))`.
For `T' = T + D` this is the cost `j(T) = c₀ + (γ / β) (1/α - 1) ln (S^T(T + D) / S^T(T))`, with
`c₀ = Φ_{R₀}(S(0), I(0))`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 4.4, Step 1 (the expression of `j(T)` after
eq. (19)). -/
theorem IsSolution.finalSizeInvariant_lockdownControl {β γ α T T' : ℝ} {S I : ℝ → ℝ}
    (h : IsSolution β γ (lockdownControl α T T') S I) (hβ : β ≠ 0) (hα : 0 < α)
    (hT : 0 ≤ T) (hTT' : T ≤ T') (hS : 0 < S 0) :
    finalSizeInvariant (basicReproductionNumber β γ) (S T') (I T') =
      finalSizeInvariant (basicReproductionNumber β γ) (S 0) (I 0) +
        (basicReproductionNumber β γ)⁻¹ * (α⁻¹ - 1) * log (S T' / S T) := by
  have hu₁ : ∀ s ∈ Ioo 0 T, lockdownControl α T T' s = 1 := fun s hs => lockdownControl_of_lt hs.2
  have hu₂ : ∀ s ∈ Ioo T T', lockdownControl α T T' s = α := fun s hs =>
    lockdownControl_of_mem ⟨hs.1.le, hs.2.le⟩
  have hST : 0 < S T := by
    rw [h.susceptible_eq_mul_exp_of_eqOn le_rfl hT hu₁]
    positivity
  have hST' : 0 < S T' := by
    rw [h.susceptible_eq_mul_exp_of_eqOn hT hTT' hu₂]
    positivity
  have h₁ := h.finalSizeInvariant_eq_of_eqOn hβ one_ne_zero le_rfl hT hu₁ hS
  have h₂ := h.finalSizeInvariant_eq_of_eqOn hβ hα.ne' hT hTT' hu₂ hST
  simp only [finalSizeInvariant] at h₁ h₂ ⊢
  rw [log_div hST'.ne' hST.ne']
  linear_combination h₂ + h₁

/-- **The invariant at the end of a complete lockdown.** Let `β ≠ 0`, `0 ≤ T ≤ T'`, and let
`(S, I)` solve the controlled SIR system under `u_{T,T'}` with `α = 0` and `S(0) > 0`. Then,
with `R₀ = β / γ`, `Φ_{R₀}(S(T'), I(T')) = Φ_{R₀}(S(0), I(0)) + (e^{-γ (T' - T)} - 1) I(T)`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 4.4, Step 4 (`j(T) = (e^{-γD} - 1) I(T) + c₀`). -/
theorem IsSolution.finalSizeInvariant_lockdownControl_zero {β γ T T' : ℝ} {S I : ℝ → ℝ}
    (h : IsSolution β γ (lockdownControl 0 T T') S I) (hβ : β ≠ 0) (hT : 0 ≤ T)
    (hTT' : T ≤ T') (hS : 0 < S 0) :
    finalSizeInvariant (basicReproductionNumber β γ) (S T') (I T') =
      finalSizeInvariant (basicReproductionNumber β γ) (S 0) (I 0) +
        (exp (-(γ * (T' - T))) - 1) * I T := by
  have hu₁ : ∀ s ∈ Ioo 0 T, lockdownControl 0 T T' s = 1 := fun s hs => lockdownControl_of_lt hs.2
  have h₁ := h.finalSizeInvariant_eq_of_eqOn hβ one_ne_zero le_rfl hT hu₁ hS
  obtain ⟨hS₂, hI₂⟩ := h.eq_of_eqOn_zero hT hTT' fun s hs =>
    lockdownControl_of_mem ⟨hs.1.le, hs.2.le⟩
  simp only [finalSizeInvariant, one_mul] at h₁ ⊢
  rw [hS₂, hI₂]
  linear_combination h₁

/-- **The switching function vanishes for a complete lockdown.** Let `(S, I)` solve the
controlled SIR system with control `u`. If `u = 0` on `(T, T + D)` with `T ≥ 0`, `D ≥ 0` and
`I(T) ≠ 0`, then `ψ(T) = 0` for `α = 0`, whatever `γ`: there
`I(T + D) / I(t) = e^{-γ (T + D - t)}`, and `γ ∫_T^{T+D} e^{-γ (T + D - t)} dt = 1 - e^{-γ D}`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 2, eq. (4) (the function `ψ`), and Section 4.4,
Step 4 (the case `α = 0`). -/
theorem IsSolution.switchingFunction_eq_zero {β γ : ℝ} {u S I : ℝ → ℝ}
    (h : IsSolution β γ u S I) {T D : ℝ} (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hu : ∀ s ∈ Ioo T (T + D), u s = 0) (hI : I T ≠ 0) : switchingFunction γ 0 D I T = 0 := by
  have hTD : T ≤ T + D := le_add_of_nonneg_right hD
  have hIt : ∀ t ∈ Icc T (T + D), I t = I T * exp (-(γ * (t - T))) := fun t ht =>
    (h.eq_of_eqOn_zero hT ht.1 fun s hs => hu s ⟨hs.1, hs.2.trans_le ht.2⟩).2
  have hratio : ∀ t ∈ Icc T (T + D), I (T + D) / I t = exp (-(γ * (T + D - t))) :=
    fun t ht => by
      rw [hIt t ht, hIt (T + D) ⟨hTD, le_rfl⟩, mul_div_mul_left _ _ hI, ← exp_sub]
      congr 1
      ring
  have hint : ∫ t in T..T + D, I (T + D) / I t = ∫ t in T..T + D, exp (-(γ * (T + D - t))) :=
    intervalIntegral.integral_congr fun t ht => hratio t (by rwa [uIcc_of_le hTD] at ht)
  have hF : ∀ t, HasDerivAt (fun t => exp (-(γ * (T + D - t))))
      (γ * exp (-(γ * (T + D - t)))) t := fun t =>
    ((((hasDerivAt_id' t).const_sub (T + D)).const_mul γ).neg.exp).congr_deriv (by
      simp only [Pi.neg_apply]
      ring)
  have hFTC : ∫ t in T..T + D, γ * exp (-(γ * (T + D - t))) = 1 - exp (-(γ * D)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [sub_self, mul_zero, neg_zero, exp_zero, add_sub_cancel_left]
  unfold switchingFunction
  rw [hint, hratio T ⟨le_rfl, hTD⟩, add_sub_cancel_left,
    show (0 - 1) * γ * ∫ t in T..T + D, exp (-(γ * (T + D - t))) =
      -∫ t in T..T + D, γ * exp (-(γ * (T + D - t))) by
        rw [intervalIntegral.integral_const_mul]
        ring, hFTC]
  ring

/-! ### The uncontrolled model -/

/-- **Kermack–McKendrick solutions are solutions without distancing.** If `(S, I, R)` solves the
Kermack–McKendrick SIR model with transmission rate `β`, removal rate `γ` and population `1`
(`MathlibExt.Biology.Epidemiology.SIR.IsSolution β γ 1`), then `(S, I)` solves the controlled
SIR system with `u = 1`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Section 2 (the uncontrolled system, `u ≡ 1`). -/
theorem isSolution_of_sir {β γ : ℝ} {S I R : ℝ → ℝ}
    (h : MathlibExt.Biology.Epidemiology.SIR.IsSolution β γ 1 S I R) :
    IsSolution β γ (fun _ => 1) S I := by
  have hSc : ContinuousOn S (Ici 0) := fun t ht =>
    (h.hasDerivAt_susceptible t ht).continuousAt.continuousWithinAt
  have hIc : ContinuousOn I (Ici 0) := fun t ht =>
    (h.hasDerivAt_infected t ht).continuousAt.continuousWithinAt
  have hsub : ∀ {t : ℝ}, 0 ≤ t → uIcc 0 t ⊆ Ici 0 := fun ht => by
    rw [uIcc_of_le ht]
    exact Icc_subset_Ici_self
  have hfint : ∀ t, 0 ≤ t →
      IntervalIntegrable (fun s => (fun _ : ℝ => (1 : ℝ)) s * β * S s * I s) volume 0 t := by
    intro t ht
    have hS' := hSc.mono (hsub ht)
    have hI' := hIc.mono (hsub ht)
    have hcont : ContinuousOn (fun s => (1 : ℝ) * β * S s * I s) (uIcc 0 t) := by fun_prop
    exact hcont.intervalIntegrable
  refine ⟨hSc, hIc, hfint, fun t ht => ?_, fun t ht => ?_⟩
  · have hmem : ∀ x ∈ uIcc 0 t, 0 ≤ x := fun x hx => hsub ht hx
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f' := fun s => -((fun _ : ℝ => (1 : ℝ)) s * β * S s * I s))
      (fun x hx => (h.hasDerivAt_susceptible x (hmem x hx)).congr_deriv (by simp))
      (hfint t ht).neg
    rw [intervalIntegral.integral_neg] at this
    linarith
  · have hmem : ∀ x ∈ uIcc 0 t, 0 ≤ x := fun x hx => hsub ht hx
    have hgint : IntervalIntegrable (fun s => γ * I s) volume 0 t :=
      (continuousOn_const.mul (hIc.mono (hsub ht))).intervalIntegrable
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f' := fun s => (fun _ : ℝ => (1 : ℝ)) s * β * S s * I s - γ * I s)
      (fun x hx => (h.hasDerivAt_infected x (hmem x hx)).congr_deriv (by simp))
      ((hfint t ht).sub hgint)
    linarith

end Domains.Biology.Epidemiology.FixedDurationLockdownFinalSize
