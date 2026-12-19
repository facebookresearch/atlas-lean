/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Inhibitory enteric modulation of smooth-muscle calcium sensitivity and SK current -/

@[expose] public section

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
def_wanted inhibitoryEntericModulation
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
          (Set.Icc 0 tEnd) t}

end WantedExt.Biology.InhibitoryEntericModulationWanted
