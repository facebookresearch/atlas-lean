/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Physics.FirstOrderTransitionProbability

/-!
# Fermi's golden rule in the energy variable

The first-order model retains one Fourier component at a time. The limit concerns
that perturbative expression, not the large-time behavior of an exact probability.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace WantedExt.Physics

/-- Fix `hbar > 0`, initial energy `Ei`, a nonnegative density of states `ρ` on the
real energy axis and a driving frequency `ω > 0`. Positivity of `ω` labels absorption
and emission; the kernel limit itself does not require it. Take the matrix element
`V E` of the retained component: at signed frequency `ν = ω` for absorption, `0` for
a static Hermitian perturbation, or `-ω` for the adjoint component in stimulated
emission. The matrix element can be chosen separately in each case.

For `t > 0`, the squared norm of the first-order amplitude integrated from zero,
weighted by `ρ E`, is nonnegative and equals `‖V E‖² ρ E / hbar²` times the squared
norm of the time integral of `exp(i x s)`, equivalently the transition kernel at
`x = (E - Ef) / hbar`, where `Ef = Ei + hbar ν`. If `g E = ‖V E‖² ρ E` is Lebesgue
integrable and continuous at `Ef`, this transition density is integrable for every
positive time and its integral divided by time tends to `2π g(Ef) / hbar`.

Source: [R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III (§§9–5 and 9–6, Eqs. (9.51)–(9.56))][feynman2010lecturesIII] for the line
shape and averaging over radiation frequencies. The source does not prove this
energy-continuum limit under the stated hypotheses or its static specialization. -/
theorem_wanted fermiGoldenRule_harmonicPerturbation (hbar Ei ω : ℝ) (hh : 0 < hbar)
    (_hω : 0 < ω) (ρ : ℝ → ℝ) (hρ : ∀ E, 0 ≤ ρ E) :
    let channel := fun ν : ℝ => ∀ V : ℝ → ℂ,
      let Ef := Ei + hbar * ν
      let g := fun E : ℝ => ‖V E‖ ^ 2 * ρ E
      let x := fun E : ℝ => (E - Ef) / hbar
      let amplitude := fun t E : ℝ => -Complex.I / hbar *
        ∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * (((E - Ei) * s / hbar : ℝ) : ℂ)) *
          (V E * Complex.exp (-Complex.I * ((ν * s : ℝ) : ℂ)))
      let density := fun t E : ℝ => ‖amplitude t E‖ ^ 2 * ρ E
      (∀ t : ℝ, 0 < t → ∀ E : ℝ,
        0 ≤ density t E ∧
        density t E = ‖V E‖ ^ 2 / hbar ^ 2 *
          ‖∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * ((x E * s : ℝ) : ℂ))‖ ^ 2 * ρ E ∧
        density t E = g E / hbar ^ 2 * firstOrderTransitionKernel t (x E)) ∧
      (Integrable g volume → ContinuousAt g Ef →
        (∀ t : ℝ, 0 < t → Integrable (density t) volume) ∧
        Tendsto (fun t : ℝ => (∫ E : ℝ, density t E) / t) atTop
          (𝓝 (2 * Real.pi / hbar * g Ef)))
    channel ω ∧ channel 0 ∧ channel (-ω)

end WantedExt.Physics
