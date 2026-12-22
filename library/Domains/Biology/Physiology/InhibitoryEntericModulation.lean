/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import MathlibExt.Analysis.ODE.LinearFirstOrder

/-!
# Inhibitory enteric modulation of smooth-muscle calcium sensitivity and SK current

Inhibitory enteric stimulation at a frequency `fi` acts on a smooth muscle cell through a
stimulation weight, which modulates the cell's calcium sensitivity and its small-conductance
calcium-activated potassium (SK) current, while the SK gate relaxes towards a steady state set by
the intracellular calcium `caI`. This file gives the ten outputs of that subsystem explicitly, the
SK gate by the integrating-factor formula of its linear equation, and proves that this gate solves
the equation on `[0, tEnd]` when `caSK > 0` and `caI` is continuous and nonnegative there.

## Main definitions

* `ModulationOutputs`: the ten outputs, as real functions of time.
* `skGateSolution caSK nSK dSK₀ caI`: the SK gate, for any parameters and calcium input.
* `inhibitoryEntericModulation`: the outputs, under the assumptions of the subsystem.

## Main results

* `hasDerivWithinAt_skGateSolution`: for `caSK > 0` and a calcium input `caI` that is continuous
  and nonnegative on `[0, tEnd]`, the SK gate has derivative
  `(0.81 caI / (caI ^ nSK + caSK ^ nSK) - skGate) / (1 / (0.047 caI + 0.013))` within
  `[0, tEnd]` at every point of `[0, tEnd]`, for every real `nSK`.

## Implementation notes

The declarations keep the namespace `WantedExt.Biology.InhibitoryEntericModulationWanted` in which
`ModulationOutputs` and `inhibitoryEntericModulation` were stated, so their full names match their
pages. With `b = 0.047 caI + 0.013`, the gate equation is the linear equation
`skGate' = skSteadyState b - b skGate`, since dividing by `1 / b` is multiplying by `b` (also where
`b = 0`, as `x / 0 = 0`); `skGateSolution` is the integrating-factor formula of
`Real.hasDerivWithinAt_integrating_factor_solution` for it, from `dSK₀` at time `0`. For
`caSK > 0` the steady state `0.81 x / (x ^ nSK + caSK ^ nSK)` is continuous in `x ≥ 0` for every
real `nSK`: for `x ≥ 0` it lies between `0` and `0.81 x / caSK ^ nSK`, which gives continuity at
`0`. So the coefficients of the linear equation are continuous on `[0, tEnd]` when `caI` is
continuous and nonnegative there. The construction of `inhibitoryEntericModulation` uses no other
hypothesis; the others are kept from the statement on its page, and the linters for unused
arguments are silenced on that declaration only.
-/

@[expose] public section

open Filter Set Topology

namespace WantedExt.Biology.InhibitoryEntericModulationWanted

/-- **Outputs of the inhibitory smooth-muscle modulation subsystem.** Ten real functions of time:
the SK gate, the gap-junction coupling current, the stimulation weight, the calcium-sensitivity
and SK modulation terms, the calcium sensitivity, the active tension, the SK current, and the SK
time constant and steady state. -/
structure ModulationOutputs where
  skGate : ℝ → ℝ
  couplingCurrent : ℝ → ℝ
  weight : ℝ → ℝ
  calciumSensitivityModulation : ℝ → ℝ
  skModulation : ℝ → ℝ
  calciumSensitivity : ℝ → ℝ
  activeTension : ℝ → ℝ
  skCurrent : ℝ → ℝ
  skTimeConstant : ℝ → ℝ
  skSteadyState : ℝ → ℝ

attribute [nolint docBlame] ModulationOutputs.skGate ModulationOutputs.couplingCurrent
  ModulationOutputs.weight ModulationOutputs.calciumSensitivityModulation
  ModulationOutputs.skModulation ModulationOutputs.calciumSensitivity
  ModulationOutputs.activeTension ModulationOutputs.skCurrent ModulationOutputs.skTimeConstant
  ModulationOutputs.skSteadyState

/-- **Explicit SK gate of the inhibitory smooth-muscle modulation subsystem.** Let $Ca_{SK}$,
$n_{SK}$ and $d_{SK,0}$ be real numbers and $Ca_i$ a real function of time, with no condition on
any of them, and write $b(t) = 0.047\,Ca_i(t) + 0.013$, $B(t) = \int_0^t b(s)\,ds$ and
$d_{SK\infty}(t) = 0.81\,Ca_i(t) / (Ca_i(t)^{n_{SK}} + Ca_{SK}^{n_{SK}})$. The SK gate is the
function

$$d_{SK}(t) = e^{-B(t)} \Big( \int_0^t e^{B(s)}\, d_{SK\infty}(s)\, b(s)\, ds + d_{SK,0} \Big).$$

A division by zero gives zero. Powers have real exponents: $x^y = e^{y \ln x}$ for $x > 0$,
$0^0 = 1$, $0^y = 0$ for $y \neq 0$, and $x^y = e^{y \ln |x|} \cos(\pi y)$ for $x < 0$. Integrals
are oriented, with $\int_0^t = -\int_t^0$ for $t < 0$, and the integral of a function that is not
integrable is zero.

Source: introduced here, by an integrating factor for the equation
$d_{SK}'(t) = (d_{SK\infty}(t) - d_{SK}(t))\, b(t)$ with $d_{SK}(0) = d_{SK,0}$. -/
noncomputable def skGateSolution (caSK nSK dSK₀ : ℝ) (caI : ℝ → ℝ) : ℝ → ℝ := fun t =>
  Real.exp (-∫ s in (0 : ℝ)..t, (0.047 * caI s + 0.013)) *
    ((∫ u in (0 : ℝ)..t, Real.exp (∫ s in (0 : ℝ)..u, (0.047 * caI s + 0.013)) *
      (0.81 * caI u / (caI u ^ nSK + caSK ^ nSK) * (0.047 * caI u + 0.013))) + dSK₀)

-- The SK gate starts at `dSK₀`.
@[simp]
theorem skGateSolution_zero (caSK nSK dSK₀ : ℝ) (caI : ℝ → ℝ) :
    skGateSolution caSK nSK dSK₀ caI 0 = dSK₀ := by
  simp [skGateSolution]

-- The SK steady-state curve `x ↦ 0.81 x / (x ^ nSK + caSK ^ nSK)` is continuous on `[0, ∞)` for
-- every real exponent `nSK` when `caSK > 0`: for `x ≥ 0` it lies between `0` and
-- `0.81 x / caSK ^ nSK`, which gives continuity at `0`.
private theorem continuousOn_steadyState (nSK : ℝ) {caSK : ℝ} (hcaSK : 0 < caSK) :
    ContinuousOn (fun x : ℝ => 0.81 * x / (x ^ nSK + caSK ^ nSK)) (Ici 0) := by
  have hc : 0 < caSK ^ nSK := Real.rpow_pos_of_pos hcaSK nSK
  have hden : ∀ y ∈ Ici (0 : ℝ), caSK ^ nSK ≤ y ^ nSK + caSK ^ nSK := fun y hy =>
    le_add_of_nonneg_left (Real.rpow_nonneg hy nSK)
  intro x hx
  rcases (mem_Ici.1 hx).eq_or_lt with rfl | hx0
  · have hup : Tendsto (fun y : ℝ => 0.81 * y / caSK ^ nSK) (𝓝[Ici 0] 0) (𝓝 0) := by
      have h : Tendsto (fun y : ℝ => 0.81 * y / caSK ^ nSK) (𝓝 0)
          (𝓝 ((0.81 : ℝ) * 0 / caSK ^ nSK)) :=
        ((continuous_const.mul continuous_id).div_const _).tendsto 0
      simpa using h.mono_left nhdsWithin_le_nhds
    have hval : (0.81 : ℝ) * 0 / (0 ^ nSK + caSK ^ nSK) = 0 := by simp
    change Tendsto _ _ (𝓝 ((0.81 : ℝ) * 0 / (0 ^ nSK + caSK ^ nSK)))
    rw [hval]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact div_nonneg (mul_nonneg (by norm_num) hy) (hc.le.trans (hden y hy))
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hy) hc (hden y hy)
  · have hne : x ^ nSK + caSK ^ nSK ≠ 0 := (add_pos (Real.rpow_pos_of_pos hx0 nSK) hc).ne'
    exact ((continuousAt_const.mul continuousAt_id).div
      ((Real.continuousAt_rpow_const x nSK (Or.inl hx0.ne')).add continuousAt_const)
        hne).continuousWithinAt

/-- **The explicit SK gate solves the gate equation.** Let $T$, $n_{SK}$ and $d_{SK,0}$ be real,
let $Ca_{SK} > 0$, and let $Ca_i$ be a real function of time that is continuous on $[0, T]$ with
$Ca_i(t) \ge 0$ for $t \in [0, T]$. Write $b(t) = 0.047\,Ca_i(t) + 0.013$,
$B(t) = \int_0^t b(s)\,ds$, $\tau_{SK}(t) = 1 / b(t)$ and
$d_{SK\infty}(t) = 0.81\,Ca_i(t) / (Ca_i(t)^{n_{SK}} + Ca_{SK}^{n_{SK}})$, where $0^0 = 1$ and
$0^y = 0$ for $y \neq 0$. Then at every $t \in [0, T]$ the gate
$d_{SK}(t) = e^{-B(t)} \big( \int_0^t e^{B(s)}\, d_{SK\infty}(s)\, b(s)\, ds + d_{SK,0} \big)$
has derivative $(d_{SK\infty}(t) - d_{SK}(t)) / \tau_{SK}(t)$ within $[0, T]$, a one-sided
derivative at an endpoint when $T > 0$. For $T < 0$ there is no such $t$, and for $T = 0$ every
number is a derivative within $[0, 0]$.

Source: derived here. -/
theorem hasDerivWithinAt_skGateSolution {caSK tEnd : ℝ} {caI : ℝ → ℝ} (nSK dSK₀ : ℝ)
    (hcaSK : 0 < caSK) (hcaI : ContinuousOn caI (Icc 0 tEnd))
    (hcaINonneg : ∀ t ∈ Icc 0 tEnd, 0 ≤ caI t) {t : ℝ} (ht : t ∈ Icc 0 tEnd) :
    HasDerivWithinAt (skGateSolution caSK nSK dSK₀ caI)
      ((0.81 * caI t / (caI t ^ nSK + caSK ^ nSK) - skGateSolution caSK nSK dSK₀ caI t) /
        (1 / (0.047 * caI t + 0.013))) (Icc 0 tEnd) t := by
  have hrate : ContinuousOn (fun s => 0.047 * caI s + 0.013) (Icc 0 tEnd) :=
    (continuousOn_const.mul hcaI).add continuousOn_const
  have hss : ContinuousOn (fun s => 0.81 * caI s / (caI s ^ nSK + caSK ^ nSK)) (Icc 0 tEnd) :=
    (continuousOn_steadyState nSK hcaSK).comp hcaI fun s hs => hcaINonneg s hs
  have hq : ContinuousOn
      (fun s => 0.81 * caI s / (caI s ^ nSK + caSK ^ nSK) * (0.047 * caI s + 0.013))
      (Icc 0 tEnd) := hss.mul hrate
  refine ((Real.hasDerivWithinAt_integrating_factor_solution ordConnected_Icc
    (left_mem_Icc.2 (ht.1.trans ht.2)) dSK₀ hrate hq).2 t ht).congr_deriv ?_
  have key (X b ss : ℝ) : ss * b - b * X = (ss - X) / (1 / b) := by
    rw [div_div_eq_mul_div, div_one]
    ring
  exact key _ _ _

-- The outputs are explicit, with the SK gate `skGateSolution`, whose equation
-- `hasDerivWithinAt_skGateSolution` needs only `hcaSK`, `hcaI` and `hcaINonneg`; the other
-- hypotheses are kept from the statement on its page.
set_option linter.unusedVariables false in
/-- **Inhibitory enteric modulation of smooth-muscle calcium sensitivity and SK current.** Let
`tEnd > 0`, `fMax > 0`, `pISMC ≠ 0`, `ca0, caSK, h, nSK > 0`, `kICa50, kISK, gCouple, gSK,
tensionMax ≥ 0`, `eK` real and `dSK₀ ∈ [0, 1]`, and let `fi`, `caI`, `vSMC`, `vICC` be continuous on
`[0, tEnd]` with `fi t ∈ [0, 10]` and `caI t ≥ 0` there. This constructs outputs with
`skGate 0 = dSK₀` such that for every `t ∈ [0, tEnd]`: `couplingCurrent = gCouple (vICC − vSMC)`,
`weight = (1 − exp(−pISMC fi/fMax))/(1 − exp(−pISMC))`, `calciumSensitivityModulation =
kICa50 · weight`, `skModulation = kISK · weight`, `calciumSensitivity = ca0 (1 +
calciumSensitivityModulation)`, `activeTension = tensionMax · caI^h/(caI^h + calciumSensitivity^h)`,
`skCurrent = gSK · skGate · skModulation · (vSMC − eK)`, `skTimeConstant = 1/(0.047 caI + 0.013)`,
`skSteadyState = 0.81 caI/(caI^nSK + caSK^nSK)`, and `skGate` has derivative
`(skSteadyState − skGate)/skTimeConstant` within `[0, tEnd]` (one-sided at the endpoints). The
exponents are real; `0.047`, `0.013` and `0.81` are in the source's units, and `fMax` is a fitted
parameter, not the bound 10 Hz.

Source: O. N. Athavale et al., "Neural regulation of slow waves and phasic contractions in the
distal stomach: a mathematical model", Journal of Neural Engineering 20(6) (2023), 066040,
published open-access version, sections 2.2–2.4, Eqs. (1)–(2), (5)–(6), (9), and (16)–(20),
https://doi.org/10.1088/1741-2552/ad1610. -/
@[nolint unusedArguments]
noncomputable def inhibitoryEntericModulation
    (tEnd fMax pISMC ca0 caSK h nSK kICa50 kISK gCouple gSK tensionMax eK dSK₀ : ℝ)
    (fi caI vSMC vICC : ℝ → ℝ)
    (htEnd : 0 < tEnd) (hfMax : 0 < fMax) (hpISMC : pISMC ≠ 0)
    (hca0 : 0 < ca0) (hcaSK : 0 < caSK) (hHill : 0 < h) (hnSK : 0 < nSK)
    (hkICa50 : 0 ≤ kICa50) (hkISK : 0 ≤ kISK)
    (hgCouple : 0 ≤ gCouple) (hgSK : 0 ≤ gSK) (hTensionMax : 0 ≤ tensionMax)
    (hfi : ContinuousOn fi (Set.Icc 0 tEnd))
    (hcaI : ContinuousOn caI (Set.Icc 0 tEnd))
    (hvSMC : ContinuousOn vSMC (Set.Icc 0 tEnd))
    (hvICC : ContinuousOn vICC (Set.Icc 0 tEnd))
    (hfiBounds : ∀ t ∈ Set.Icc 0 tEnd, fi t ∈ Set.Icc 0 10)
    (hcaINonneg : ∀ t ∈ Set.Icc 0 tEnd, 0 ≤ caI t)
    (hdSK₀ : dSK₀ ∈ Set.Icc 0 1) :
    {out : ModulationOutputs //
      out.skGate 0 = dSK₀ ∧
      ∀ t ∈ Set.Icc 0 tEnd,
        out.couplingCurrent t = gCouple * (vICC t - vSMC t) ∧
        out.weight t =
          (1 - Real.exp (-pISMC * fi t / fMax)) / (1 - Real.exp (-pISMC)) ∧
        out.calciumSensitivityModulation t = kICa50 * out.weight t ∧
        out.skModulation t = kISK * out.weight t ∧
        out.calciumSensitivity t = ca0 * (1 + out.calciumSensitivityModulation t) ∧
        out.activeTension t =
          tensionMax * caI t ^ h / (caI t ^ h + out.calciumSensitivity t ^ h) ∧
        out.skCurrent t = gSK * out.skGate t * out.skModulation t * (vSMC t - eK) ∧
        out.skTimeConstant t = 1 / (0.047 * caI t + 0.013) ∧
        out.skSteadyState t = 0.81 * caI t / (caI t ^ nSK + caSK ^ nSK) ∧
        HasDerivWithinAt out.skGate
          ((out.skSteadyState t - out.skGate t) / out.skTimeConstant t)
          (Set.Icc 0 tEnd) t} :=
  let weight : ℝ → ℝ := fun t =>
    (1 - Real.exp (-pISMC * fi t / fMax)) / (1 - Real.exp (-pISMC))
  ⟨{ skGate := skGateSolution caSK nSK dSK₀ caI
     couplingCurrent := fun t => gCouple * (vICC t - vSMC t)
     weight := weight
     calciumSensitivityModulation := fun t => kICa50 * weight t
     skModulation := fun t => kISK * weight t
     calciumSensitivity := fun t => ca0 * (1 + kICa50 * weight t)
     activeTension := fun t =>
       tensionMax * caI t ^ h / (caI t ^ h + (ca0 * (1 + kICa50 * weight t)) ^ h)
     skCurrent := fun t => gSK * skGateSolution caSK nSK dSK₀ caI t * (kISK * weight t) *
       (vSMC t - eK)
     skTimeConstant := fun t => 1 / (0.047 * caI t + 0.013)
     skSteadyState := fun t => 0.81 * caI t / (caI t ^ nSK + caSK ^ nSK) },
    skGateSolution_zero caSK nSK dSK₀ caI, fun t ht =>
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hasDerivWithinAt_skGateSolution nSK dSK₀ hcaSK hcaI hcaINonneg ht⟩⟩

end WantedExt.Biology.InhibitoryEntericModulationWanted
