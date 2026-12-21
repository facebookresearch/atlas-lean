/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.HodgkinHuxley
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Two-state kinetic synaptic gating -/

namespace WantedExt.Biology.Neuroscience.SynapticGating

open MathlibExt.Biology.Biophysics.HodgkinHuxley (gate)
open MeasureTheory Set

/-- **Two-state kinetic synaptic gating.** The binding and unbinding rates are `α > 0` and
`β > 0`. The cleft concentration `C` is nonnegative and locally integrable on `[0, ∞)`,
and the initial open fraction `s₀` is in `[0, 1]`. A gating trajectory is absolutely continuous
on each compact time interval starting at zero and satisfies `s(0) = s₀` and
`s' = α C(t) (1 - s) - β s` almost everywhere at positive times. The almost-everywhere
convention allows jumps in `C`, as in rectangular pulses. The rate at fraction zero is
nonnegative and at fraction one is nonpositive. Every such trajectory remains in `[0, 1]`.

The model gives a gating trajectory, the voltage-independent conductance for AMPA and
GABA-A, the NMDA block factor and the NMDA conductance, in that order. The conductance scale
`gMax` denotes the maximal conductance of the receptor type under consideration; its
nonnegativity is a physical condition, not required by the defining equations. At nonnegative
times the voltage-independent conductance is `gMax * s(t)`. For magnesium concentration
`Mg ≥ 0` in mM and voltage `V` in mV, the NMDA block is
`B(V) = 1 / (1 + (Mg / 3.57) * exp (-0.062 * V))` in `(0, 1]`, and the NMDA conductance is
`gMax * B(V) * s(t)`. Time-dependent quantities are specified only for `t ≥ 0`.

On an interval `[a, b] ⊆ [0, ∞)` with constant concentration `q > 0` almost everywhere,
every gating trajectory relaxes exponentially toward `α * q / (α * q + β) ∈ (0, 1)`
with time constant `1 / (α * q + β)` from its value at `a`. With zero concentration almost
everywhere on the interval it decays from that value with time constant `1 / β`.

Sources: A. Destexhe, Z. F. Mainen and T. J. Sejnowski, *An Efficient Method for Computing
Synaptic Conductances Based on a Kinetic Model of Receptor Binding*, Neural Computation 6
(1994), 14–18, https://doi.org/10.1162/neco.1994.6.1.14, p. 15: Eq. (2) for the binding scheme,
Eq. (3) for the gating equation, Eqs. (4) and (5) for the exponential pulse and decay formulas,
and the sentence after Eq. (5) for the conductance; C. E. Jahr and C. F. Stevens, *Voltage
dependence of NMDA-activated macroscopic conductances predicted by single-channel kinetics*,
Journal of Neuroscience 10 (1990), 3178–3182, https://doi.org/10.1523/JNEUROSCI.10-09-03178.1990,
Eq. (5), p. 3179, for the magnesium block, with `V` in mV and `Mg` in mM. The sources do not
prove the signs of the rate at 0 and 1, the invariance of `[0, 1]`, the bounds
`0 < α q / (α q + β) < 1` or the range `(0, 1]` of the block, nor, for locally integrable
input, the existence of the trajectory or that every trajectory follows Eqs. (4) and (5) on an
interval of constant input: Destexhe et al. solve the equation for rectangular pulses only.
Absolute continuity and the almost-everywhere equation specify the solution convention for
locally integrable input. -/
public def_wanted synapticGating (α β gMax Mg s₀ : ℝ) (C : ℝ → ℝ)
    (hα : 0 < α) (hβ : 0 < β) (_hgMax : 0 ≤ gMax) (hMg : 0 ≤ Mg)
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hC : ∀ t : ℝ, 0 ≤ t → 0 ≤ C t)
    (hCInt : LocallyIntegrableOn C (Ici 0) volume) :
    { model : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ → ℝ) //
      let s := model.1
      let gSyn := model.2.1
      let block := model.2.2.1
      let gNMDA := model.2.2.2
      let rate (t y : ℝ) := gate (fun u => α * u) (fun _ => β) (C t) y
      let Solves (x : ℝ → ℝ) :=
        x 0 = s₀ ∧ (∀ b : ℝ, 0 ≤ b → AbsolutelyContinuousOnInterval x 0 b) ∧
          ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt x (rate t (x t)) t
      Solves s ∧
      (∀ V : ℝ, block V = 1 / (1 + Mg / 3.57 * Real.exp (-0.062 * V)) ∧
        block V ∈ Ioc 0 1) ∧
      (∀ t : ℝ, 0 ≤ t → gSyn t = gMax * s t ∧ ∀ V : ℝ, gNMDA t V = gMax * block V * s t) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ rate t 0 ∧ rate t 1 ≤ 0) ∧
      ∀ x : ℝ → ℝ, Solves x →
        (∀ t : ℝ, 0 ≤ t → x t ∈ Icc 0 1) ∧
        (∀ a b q : ℝ, 0 ≤ a → a ≤ b → 0 < q →
          (∀ᵐ u ∂volume.restrict (Icc a b), C u = q) →
          let sInf := α * q / (α * q + β)
          sInf ∈ Ioo 0 1 ∧ ∀ t ∈ Icc a b,
            x t = sInf + (x a - sInf) * Real.exp (-(t - a) * (α * q + β))) ∧
        (∀ a b : ℝ, 0 ≤ a → a ≤ b → (∀ᵐ u ∂volume.restrict (Icc a b), C u = 0) →
          ∀ t ∈ Icc a b, x t = x a * Real.exp (-(t - a) * β)) }

end WantedExt.Biology.Neuroscience.SynapticGating
