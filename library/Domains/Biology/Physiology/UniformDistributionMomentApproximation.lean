/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.HuxleyMoments
public import Domains.Biology.Physiology.HuxleyMomentEquations
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Uniform distribution-moment approximation

The distribution-moment approximation of a Huxley crossbridge model replaces the attached-bond
density by a density determined by its first moments. With a uniform density, the first three
moments `M0`, `M1`, `M2` obey a closed system of ordinary differential equations. This file
defines, for any time set, shortening velocity and rates, which moment trajectories solve that
system, and realizes the wanted specification `uniform_distribution_moment_approximation` from
that definition.

## Main definitions

* `uniformMomentApproximation I v f g`: the solution predicate of the closed system, for an
  arbitrary time set, velocity and rates.
* `uniform_distribution_moment_approximation`: the wanted specification, under the page's
  assumptions on the time set and the rates.

## Implementation notes

The declarations keep the namespace `WantedExt.Biology.UniformDistributionMomentApproximationWanted`
in which they were stated, so their full names match the page. The construction uses none of the
openness, piecewise-polynomial and integrability assumptions of
`uniform_distribution_moment_approximation`. Those binders are kept verbatim from the wanted
statement, and the linters for unused arguments are silenced on that declaration only.

## References

* [G. M. Donovan, *Generalized distribution-moment approximation for kinetic theories of muscular
  contraction* (Section 2.2.3, pp. 3–4)][donovan2020generalized]: the uniform density (19), its
  partial moments (20)–(21) and the closed system of moment equations.
-/

@[expose] public section

namespace WantedExt.Biology.UniformDistributionMomentApproximationWanted

open MeasureTheory Domains.Biology.Physiology.HuxleyMoments

-- A real function that agrees with a polynomial on each piece of a finite cover of the line.
@[nolint docBlame]
def finitePiecewisePolynomial (f : ℝ → ℝ) : Prop :=
  ∃ m : ℕ, ∃ s : Fin m → Set ℝ, ∃ p : Fin m → Polynomial ℝ,
    (∀ i, (s i).OrdConnected ∧ MeasurableSet (s i)) ∧
    (∀ x, ∃ i, x ∈ s i) ∧
    (∀ i x, x ∈ s i → f x = (p i).eval x)

-- The uniform density with zeroth, first and second moments `M0`, `M1`, `M2`.
@[nolint docBlame]
noncomputable def uniformDensity (M0 M1 M2 x : ℝ) : ℝ :=
  let x0 := M1 / M0
  let Δ := Real.sqrt 3 / M0 * Real.sqrt (M0 * M2 - M1 ^ 2)
  if x ∈ Set.Icc (x0 - Δ) (x0 + Δ) then
    M0 ^ 2 / (2 * Real.sqrt 3 * Real.sqrt (M0 * M2 - M1 ^ 2))
  else 0

-- The `k`-th moment of the detachment-and-attachment loss under the uniform density.
@[nolint docBlame]
noncomputable def uniformLoss (f g : ℝ → ℝ) (k : ℕ) (M0 M1 M2 : ℝ) : ℝ :=
  ∫ x : ℝ, x ^ k * (f x + g x) * uniformDensity M0 M1 M2 x

/-- **The uniform distribution-moment system with arbitrary data.** Take a set $I$ of times, a
shortening velocity $v$ and binding and unbinding rates $f$ and $g$, all real functions, with no
condition on any of them. Three real trajectories $M_0$, $M_1$ and $M_2$ solve the system when,
at every time $t \in I$, $M_0(t) > 0$ and $M_0(t) M_2(t) > M_1(t)^2$, and the trajectories are
differentiable at $t$ with

$$M_0' = b_0 - \tilde\phi_0, \qquad M_1' + v(t) M_0 = b_1 - \tilde\phi_1, \qquad
M_2' + 2 v(t) M_1 = b_2 - \tilde\phi_2.$$

Here $b_k = \int x^k f(x)\,dx$ is the $k$-th binding moment and
$\tilde\phi_k = \int x^k (f(x) + g(x))\, n(x, t)\,dx$, where $n(\cdot, t)$ is the uniform density
with moments $M_0(t)$, $M_1(t)$ and $M_2(t)$: with $x_0 = M_1 / M_0$ and
$\Delta = \sqrt 3 \sqrt{M_0 M_2 - M_1^2} / M_0$, it equals
$M_0^2 / (2 \sqrt 3 \sqrt{M_0 M_2 - M_1^2})$ on $[x_0 - \Delta, x_0 + \Delta]$ and zero
elsewhere.

Integrals are Lebesgue integrals over the real line, and an integral of a function that is not
integrable is zero.

Source: introduced here, for the uniform density and the closed system of [G. M. Donovan,
*Generalized distribution-moment approximation for kinetic theories of muscular contraction*
(Section 2.2.3, pp. 3–4)][donovan2020generalized], which are stated there for binding and
unbinding rates that are typically piecewise linear, with piecewise polynomial rates as a simple
generalization (Section 2.1, p. 2); the positivity conditions are those of the page "Uniform
distribution-moment approximation", whose assumptions on the data are dropped here. -/
def uniformMomentApproximation (I : Set ℝ) (v f g : ℝ → ℝ) :
    (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop :=
  fun M0 M1 M2 => ∀ t ∈ I,
    0 < M0 t ∧ M1 t ^ 2 < M0 t * M2 t ∧
    HasDerivAt M0
      (bindingMoment f 0 - uniformLoss f g 0 (M0 t) (M1 t) (M2 t)) t ∧
    HasDerivAt M1
      (bindingMoment f 1 - uniformLoss f g 1 (M0 t) (M1 t) (M2 t) -
        v t * M0 t) t ∧
    HasDerivAt M2
      (bindingMoment f 2 - uniformLoss f g 2 (M0 t) (M1 t) (M2 t) -
        2 * v t * M1 t) t

-- The construction is `uniformMomentApproximation`, which uses none of the assumptions `hI`,
-- `hf`, `hg` and `hbinding`; they and the name are kept verbatim from the wanted statement.
set_option linter.unusedVariables false in
/-- **Uniform distribution-moment approximation.** For real shortening velocity `v` and
binding and unbinding rates `f`, `g`, define the predicate on three real moment trajectories
on an open time domain `I` by the following conditions at every `t ∈ I`.
The moments satisfy `M0(t) > 0` and `M0(t) M2(t) > M1(t)^2`. With
`x0 = M1 / M0` and `Δ = √3 / M0 * √(M0 M2 - M1^2)`, the attachment field is
`n(x,t) = M0^2 / (2 √3 √(M0 M2 - M1^2))` on `[x0 - Δ, x0 + Δ]` and zero elsewhere.
Writing `φ̃_k = ∫ x, x^k (f(x) + g(x)) n(x,t)` and `b_k = bindingMoment f k`,
the trajectories have ordinary derivatives satisfying
`M0' = b_0 - φ̃_0`, `M1' + v(t) M0 = b_1 - φ̃_1`, and
`M2' + 2 v(t) M1 = b_2 - φ̃_2`.
Finite piecewise polynomiality means a finite cover of the real line by measurable
order-connected sets on each of which the rate equals a real polynomial; singleton
pieces allow arbitrary breakpoint values. Integrability of `x^k f(x)` for `k ≤ 2`
is explicit so the binding moments are finite Lebesgue integrals. The object is the
solution predicate of this closed system, with no assertion of solution existence.

Source: G. M. Donovan, "Generalized distribution-moment approximation for kinetic theories
of muscular contraction", Mathematical Biosciences 329 (2020), 108455,
https://doi.org/10.1016/j.mbs.2020.108455, pp. 2–4, §§2.2.1 and 2.2.3,
uniform form (19), partial moments (20)–(21), and the closed system in §2.2.3. -/
@[nolint unusedArguments defsWithUnderscore]
def uniform_distribution_moment_approximation
    (I : Set ℝ) (hI : IsOpen I) (v f g : ℝ → ℝ)
    (hf : finitePiecewisePolynomial f) (hg : finitePiecewisePolynomial g)
    (hbinding : ∀ k : ℕ, k ≤ 2 → Integrable (fun x : ℝ => x ^ k * f x)) :
    { approximation : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop //
      ∀ M0 M1 M2,
        approximation M0 M1 M2 ↔ ∀ t ∈ I,
          0 < M0 t ∧ M1 t ^ 2 < M0 t * M2 t ∧
          HasDerivAt M0
            (bindingMoment f 0 - uniformLoss f g 0 (M0 t) (M1 t) (M2 t)) t ∧
          HasDerivAt M1
            (bindingMoment f 1 - uniformLoss f g 1 (M0 t) (M1 t) (M2 t) -
              v t * M0 t) t ∧
          HasDerivAt M2
            (bindingMoment f 2 - uniformLoss f g 2 (M0 t) (M1 t) (M2 t) -
              2 * v t * M1 t) t } :=
  ⟨uniformMomentApproximation I v f g, fun _ _ _ => Iff.rfl⟩

end WantedExt.Biology.UniformDistributionMomentApproximationWanted
