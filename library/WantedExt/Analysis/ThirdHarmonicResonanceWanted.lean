/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import MathlibExt.Analysis.Series.RiemannRearrangement
public import PhyslibExt.Mechanics.OscillatorResponse

@[expose] public section

namespace WantedExt.Analysis.ThirdHarmonicResonanceWanted

open Set
open scoped BigOperators
open MathlibExt.Analysis.Series.RiemannRearrangementWanted
open PhyslibExt.Mechanics.OscillatorResponse

/-- **Third-harmonic resonance under a square-wave force.** Let $F : \mathbb{R} \to
\mathbb{R}$ have period $2$, equal $-1$ on $(-1,0)$ and $1$ on $(0,1)$. Away from integer
switching times, its sine series converges in increasing harmonic order to $F(t)$:
$F(t)=\sum_{n\geq 1,\ n\text{ odd}}4\sin(n\pi t)/(\pi n)$.
The undamped oscillator $2x''+18\pi^2x=F$ has natural angular frequency $3\pi$.
Its nonresonant displacement series
$r(t)=\sum_{n\geq 1,\ n\text{ odd},\ n\ne 3}2\sin(n\pi t)/(\pi^3n(9-n^2))$
converges in increasing harmonic order for every real $t$ and has period $2$.
The secular term $s(t)=-t\cos(3\pi t)/(9\pi^2)$ satisfies
$2s''+18\pi^2s=4\sin(3\pi t)/(3\pi)$ everywhere, giving the response to the third
sine harmonic. Thus $x_p=s+r$ is a particular displacement. For every $A,B\in\mathbb{R}$,
$x(t)=x_p(t)+A\cos(3\pi t)+B\sin(3\pi t)$ is twice differentiable at every noninteger
$t$ and satisfies the forced equation there. No initial values are prescribed.

Source: Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6,
version 6.12 (December 11, 2026), §4.5.2, Example 4.5.2,
[pp. 229–231](https://www.jirka.org/diffyqs/diffyqs.pdf#page=229); Theorem 4.3.1,
[p. 211](https://www.jirka.org/diffyqs/diffyqs.pdf#page=211), that a piecewise smooth periodic
function equals its Fourier series where it is continuous, for pointwise convergence off the
switches. The twice
differentiability of the series-defined displacement at noninteger $t$, and the forced equation
there, are verified independently, from the uniform convergence on $\mathbb{R}$ of its
once-differentiated series and the uniform convergence, on compact intervals containing no integer,
of its twice-differentiated series. -/
theorem_wanted third_harmonic_resonance
    (F : ℝ → ℝ)
    (hperiodic : Function.Periodic F 2)
    (hnegative : ∀ t ∈ Ioo (-1 : ℝ) 0, F t = -1)
    (hpositive : ∀ t ∈ Ioo (0 : ℝ) 1, F t = 1) :
    let forcingTerm : ℕ → ℝ → ℝ := fun n t =>
      if 0 < n ∧ Odd n then
        4 * Real.sin ((n : ℝ) * Real.pi * t) / (Real.pi * (n : ℝ))
      else 0
    let responseTerm : ℕ → ℝ → ℝ := fun n t =>
      if 0 < n ∧ Odd n ∧ n ≠ 3 then
        2 * Real.sin ((n : ℝ) * Real.pi * t) /
          (Real.pi ^ 3 * (n : ℝ) * (9 - (n : ℝ) ^ 2))
      else 0
    let periodicPart : ℝ → ℝ := fun t => ∑' n : ℕ, responseTerm n t
    let secularPart : ℝ → ℝ := fun t =>
      -(t * Real.cos (3 * Real.pi * t)) / (9 * Real.pi ^ 2)
    let particular : ℝ → ℝ := fun t => secularPart t + periodicPart t
    atlasNaturalFrequency 2 (18 * Real.pi ^ 2) = 3 * Real.pi ∧
    Function.Periodic periodicPart 2 ∧
    (∀ t : ℝ, OrderedHasSum (fun n => responseTerm n t) (periodicPart t)) ∧
    (∀ t : ℝ, 2 * deriv (deriv secularPart) t + 18 * Real.pi ^ 2 * secularPart t =
      4 / (3 * Real.pi) * Real.sin (3 * Real.pi * t)) ∧
    (∀ t : ℝ, (∀ k : ℤ, t ≠ (k : ℝ)) →
      OrderedHasSum (fun n => forcingTerm n t) (F t) ∧
      ∀ A B : ℝ,
        let x : ℝ → ℝ := fun u =>
          particular u + A * Real.cos (3 * Real.pi * u) + B * Real.sin (3 * Real.pi * u)
        DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ (deriv x) t ∧
          2 * deriv (deriv x) t + 18 * Real.pi ^ 2 * x t = F t)

end WantedExt.Analysis.ThirdHarmonicResonanceWanted
