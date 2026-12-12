/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.GaussianErf
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Process.HittingTime

/-!
# First passage of one component of a bivariate diffusion

Let `X = (X₁, X₂)` be a bivariate diffusion started at the origin, let `S > 0` be a constant
boundary and let `T = inf {t > 0 : X₁ t ≥ S}` be the first passage time of the first component
through `S`, with probability density `g`. Write `Z ϑ` for the value of `X₂` at the passage time,
conditionally on `T = ϑ`. Under the regularity assumptions of `firstPassage_integral_equation` and,
in the Gauss–Markov case, positive conditional variances, Benedetto, Sacerdote and Zucca show that
`g` solves the first-kind Volterra equation

  `P(X₁ t ≥ S) = ∫₀ᵗ g ϑ ⬝ E_{Z ϑ}[P(X₁ t ≥ S | X₁ ϑ = S, X₂ ϑ)] dϑ`,

that this equation has only one continuous solution, and that for a Gauss–Markov process, whose
conditional first component is Gaussian with mean `m` and variance `v`, it reads

  `1 - erf ((S - m 0 t 0) / √(2 v 0 t 0))
     = ∫₀ᵗ g ϑ ⬝ E_{Z ϑ}[1 - erf ((S - m ϑ t (S, Z ϑ)) / √(2 v ϑ t (S, Z ϑ)))] dϑ`.

The two conditional probabilities are read off a family of transition kernels `κ`: `κ ϑ t y` is
the law of `X t` given `X ϑ = y`, so that `P(X₁ t ≥ S | X₁ ϑ = S, X₂ ϑ = z)` is the mass that
`κ ϑ t (S, z)` gives to `{p | S ≤ p.1}` (`boundaryExceedance`), and the conditional law of `Z ϑ`
is the regular conditional distribution of the second component at the passage time given the
passage time (`passageLaw`).

## Main results

* `firstPassage`, `passageTime`, `passageState`: the first passage time of the first component
  and the state of the process there.
* `boundaryExceedance`, `passageLaw`, `volterraKernel`: the conditional probability of being
  above the boundary when starting from it, the law of the second component at the passage time
  and the kernel of the integral equation.
* `firstPassage_integral_equation`: the integral equation, the uniqueness of its continuous
  solution and its Gauss–Markov form.

## References

* E. Benedetto, L. Sacerdote and C. Zucca, *A first passage problem for a bivariate diffusion
  process: numerical solution with an application to neuroscience when the process is
  Gauss–Markov*, Journal of Computational and Applied Mathematics 242 (2013), 41–52.
-/

@[expose] public section

namespace WantedExt.Biology.BivariateFirstPassageWanted

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **First passage time of the first component.** For a bivariate process `X` and a level `S`,
`firstPassage X S` is the infimum of the nonnegative times at which the first component of `X` is at
least `S`, and `⊤` if there is none; without continuity of the path the infimum need not be such a
time. The source also takes the infimum over `t ≥ 0` (`t ≥ t₀ = 0`). The page takes
the infimum over `t > 0`; for a process started below the level the two infima agree, since the time
`0` belongs to neither set.

Source: E. Benedetto, L. Sacerdote and C. Zucca, "A first passage problem for a bivariate
diffusion process: numerical solution with an application to neuroscience when the process is
Gauss-Markov", Journal of Computational and Applied Mathematics (2013), Section 2, the definition
of `T`; numbering as in arXiv:1204.5307. -/
noncomputable def firstPassage (X : ℝ → Ω → ℝ × ℝ) (S : ℝ) : Ω → WithTop ℝ :=
  hittingAfter (fun t ω => (X t ω).1) (Ici S) 0

/-- The first passage time as a real number, read as `0` on the paths that never reach the
level. -/
noncomputable def passageTime (X : ℝ → Ω → ℝ × ℝ) (S : ℝ) (ω : Ω) : ℝ :=
  (firstPassage X S ω).untopD 0

/-- The state of the process at the first passage time, read at time `0` on the paths that never
reach the level. For a process with continuous paths, its first component is the level itself on the
paths that start below the level and hit it. -/
noncomputable def passageState (X : ℝ → Ω → ℝ × ℝ) (S : ℝ) (ω : Ω) : ℝ × ℝ :=
  X (passageTime X S ω) ω

/-- **Probability of being above the boundary, starting from it.** For transition kernels `κ`,
where `κ ϑ t y` is the law of `X t` given `X ϑ = y`, `boundaryExceedance κ S t ϑ z` is
`P(X₁ t ≥ S | X₁ ϑ = S, X₂ ϑ = z)`, the probability that the first component is at least `S` at
time `t` when at time `ϑ` the process is at the boundary with second component `z`.

Source: Benedetto, Sacerdote and Zucca (2013), Section 3, the conditional probability (15) and
Remark 2; numbering as in arXiv:1204.5307. -/
noncomputable def boundaryExceedance (κ : ℝ → ℝ → Kernel (ℝ × ℝ) (ℝ × ℝ)) (S t ϑ z : ℝ) : ℝ :=
  (κ ϑ t (S, z)).real {p : ℝ × ℝ | S ≤ p.1}

/-- **Law of the second component at the passage time.** The regular conditional distribution of
the second component of `X` at the first passage time given the first passage time: the law of
the random variable `Z ϑ` of the source, whose distribution is that of `X₂ T` conditionally on
`T = ϑ`. A path that never reaches the level has passage time `0`, a value the integral
equation leaves out.

Source: Benedetto, Sacerdote and Zucca (2013), Section 2, the definition (3) of `Z`; numbering as
in arXiv:1204.5307. -/
noncomputable def passageLaw (P : Measure Ω) [IsFiniteMeasure P] (X : ℝ → Ω → ℝ × ℝ) (S : ℝ) :
    Kernel ℝ ℝ :=
  condDistrib (fun ω => (passageState X S ω).2) (passageTime X S) P

/-- **Kernel of the integral equation.** The conditional probability of being above the boundary
at time `t`, starting from the boundary at time `ϑ`, averaged over the second component at the
passage time: `k t ϑ = E_{Z ϑ}[P(X₁ t ≥ S | X₁ ϑ = S, X₂ ϑ)]`.

Source: Benedetto, Sacerdote and Zucca (2013), Section 3, the kernel of the Volterra equation
(16); numbering as in arXiv:1204.5307. -/
noncomputable def volterraKernel (P : Measure Ω) [IsFiniteMeasure P] (X : ℝ → Ω → ℝ × ℝ)
    (κ : ℝ → ℝ → Kernel (ℝ × ℝ) (ℝ × ℝ)) (S t ϑ : ℝ) : ℝ :=
  ∫ z, boundaryExceedance κ S t ϑ z ∂(passageLaw P X S ϑ)

/-- **Integral equation for the first passage time of one component of a bivariate diffusion.**
Let `X = (X₁, X₂)` be a bivariate diffusion on a probability space, started at the origin and with
continuous paths, let `S > 0` and let `T = firstPassage X S` be the first passage time of the first
component through `S`. Let `κ ϑ t` be the transition kernels of the process, so that `κ ϑ t y` is a
version of the law of `X t` given `X ϑ = y`. Assume that for every `t ≥ 0` they are jointly
measurable in the starting time and state: a single Markov kernel on the pairs `(ϑ, y)` has the
value `κ ϑ t y` for `0 ≤ ϑ ≤ t`. Assume also the integrated restart identity at `T`, for every
measurable endpoint set `A` on `{T ≤ t}`: `P(T ≤ t, X t ∈ A) = E[κ T t (X T) A; T ≤ t]`. Let `g` be
the probability density of `T`, that is `P(T < t) = ∫₀ᵗ g ϑ dϑ`. Then:

* `g` solves the first-kind Volterra equation
  `P(X₁ t ≥ S) = ∫₀ᵗ g ϑ ⬝ E_{Z ϑ}[P(X₁ t ≥ S | X₁ ϑ = S, X₂ ϑ)] dϑ` for every `t ≥ 0`, where
  `Z ϑ` is the second component at the passage time conditionally on `T = ϑ`;
* the equation has exactly one continuous solution on `[0, ∞)`, and that solution is a version
  of `g`;
* if the process is Gauss–Markov, so that for `ϑ < t` the first component of `κ ϑ t y` is the
  Gaussian law with mean `m ϑ t y` and nonzero variance `v ϑ t y`, the equation reads, for
  `t > 0`,
  `1 - erf ((S - m 0 t 0) / √(2 v 0 t 0))
     = ∫₀ᵗ g ϑ ⬝ E_{Z ϑ}[1 - erf ((S - m ϑ t (S, Z ϑ)) / √(2 v ϑ t (S, Z ϑ)))] dϑ`,
  both sides being twice the corresponding probabilities. The Gaussian form is asked of the
  transition law only before time `t`: at `ϑ = t` the law of `X t` given `X t` is a Dirac mass,
  whose variance is zero, as the source's conditional variance `Q⁽¹¹⁾(t | y, ϑ)` also is.

The source states the existence and the uniqueness of the solution of the equation; the density
`g` enters here only through `P(T < t) = ∫₀ᵗ g ϑ dϑ` and its integrability, so the uniqueness
reads as a continuous solution that `g` agrees with almost everywhere.

The uniqueness is the uniqueness of the continuous solution of a first-kind Volterra equation
with a regular kernel. Its hypotheses here are the regularity facts that the source's proof
invokes and derives from its continuity assumption (15) on
`P(X₁ t ≥ S | X₁ ϑ = S, X₂ ϑ = z)`: on `0 ≤ ϑ ≤ t` the kernel of the equation agrees almost
everywhere in `ϑ` with a function `k` that is continuous there, has a continuous derivative in
`t`, and does not vanish on the diagonal, and the left-hand side is continuous in `t` with a
continuous derivative. Both derivatives are taken from the right, as the source's `t ≥ ϑ ≥ 0`
asks. The kernel is reached through such a `k` because the conditional law of the second
component at the passage time, like any regular conditional distribution, is itself determined
only almost everywhere. The source's Theorem 4, on the error of the discretized equation with
the expectations estimated by Monte Carlo, is not part of this statement.

Source: E. Benedetto, L. Sacerdote and C. Zucca, "A first passage problem for a bivariate
diffusion process: numerical solution with an application to neuroscience when the process is
Gauss-Markov", Journal of Computational and Applied Mathematics 242 (2013), 41-52,
https://doi.org/10.1016/j.cam.2012.10.014, Theorem 2 and Corollary 3 (with Theorem 1 and the
notation of Section 2); numbering as in the preprint arXiv:1204.5307,
https://doi.org/10.48550/arXiv.1204.5307. -/
public theorem_wanted firstPassage_integral_equation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ → Ω → ℝ × ℝ) (S : ℝ) (κ : ℝ → ℝ → Kernel (ℝ × ℝ) (ℝ × ℝ))
    (g : ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (hS : 0 < S) (hX : ∀ t, Measurable (X t)) (hstart : ∀ ω, X 0 ω = 0)
    (hpath : ∀ ω, Continuous fun t => X t ω)
    (htransition : ∀ ϑ t, 0 ≤ ϑ → ϑ ≤ t →
      (fun y => κ ϑ t y) =ᵐ[P.map (X ϑ)] fun y => condDistrib (X t) (X ϑ) P y)
    (hjoint : ∀ t, 0 ≤ t → ∃ K : Kernel (ℝ × ℝ × ℝ) (ℝ × ℝ), IsMarkovKernel K ∧
      ∀ ϑ y, 0 ≤ ϑ → ϑ ≤ t → K (ϑ, y) = κ ϑ t y)
    (hmarkov : ∀ t : ℝ, 0 ≤ t → ∀ A : Set (ℝ × ℝ), MeasurableSet A →
      P.real {ω | firstPassage X S ω ≤ (t : WithTop ℝ) ∧ X t ω ∈ A} =
        ∫ ω in {ω | firstPassage X S ω ≤ (t : WithTop ℝ)},
          (κ (passageTime X S ω) t (passageState X S ω)).real A ∂P)
    (hdensity : ∀ t : ℝ, 0 ≤ t →
      P.real {ω | firstPassage X S ω < (t : WithTop ℝ)} = ∫ ϑ in (0 : ℝ)..t, g ϑ)
    (hgIntegrable : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable g volume 0 t)
    (hk : ∀ t : ℝ, 0 ≤ t →
      ∀ᵐ ϑ ∂(volume.restrict (Icc 0 t)), k t ϑ = volterraKernel P X κ S t ϑ)
    (hkContinuous : ContinuousOn (fun q : ℝ × ℝ => k q.1 q.2) {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1})
    (hkDeriv : ∃ d : ℝ → ℝ → ℝ, (∀ t ϑ, 0 ≤ ϑ → ϑ ≤ t →
        HasDerivWithinAt (fun s => k s ϑ) (d t ϑ) (Ici ϑ) t) ∧
      ContinuousOn (fun q : ℝ × ℝ => d q.1 q.2) {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1})
    (hkDiagonal : ∀ t, 0 ≤ t → k t t ≠ 0)
    (hexceed : ContinuousOn (fun t => P.real {ω | S ≤ (X t ω).1}) (Ici 0))
    (hexceedDeriv : ∃ d : ℝ → ℝ,
      (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => P.real {ω | S ≤ (X s ω).1}) (d t) (Ici 0) t) ∧
        ContinuousOn d (Ici 0)) :
    (∀ t, 0 ≤ t → P.real {ω | S ≤ (X t ω).1} =
        ∫ ϑ in (0 : ℝ)..t, g ϑ * volterraKernel P X κ S t ϑ) ∧
      (∃ g₀ : ℝ → ℝ, ContinuousOn g₀ (Ici 0) ∧ g =ᵐ[volume.restrict (Ici 0)] g₀ ∧
        ∀ g' : ℝ → ℝ, ContinuousOn g' (Ici 0) →
          (∀ t, 0 ≤ t → P.real {ω | S ≤ (X t ω).1} =
            ∫ ϑ in (0 : ℝ)..t, g' ϑ * volterraKernel P X κ S t ϑ) → EqOn g' g₀ (Ici 0)) ∧
      ∀ (m : ℝ → ℝ → ℝ × ℝ → ℝ) (v : ℝ → ℝ → ℝ × ℝ → ℝ≥0),
        (∀ ϑ t y, 0 ≤ ϑ → ϑ < t → v ϑ t y ≠ 0) →
        (∀ ϑ t y, 0 ≤ ϑ → ϑ < t →
          (κ ϑ t y).map Prod.fst = gaussianReal (m ϑ t y) (v ϑ t y)) →
        ∀ t, 0 < t →
          1 - erf ((S - m 0 t 0) / √(2 * (v 0 t 0 : ℝ))) =
            ∫ ϑ in (0 : ℝ)..t, g ϑ *
              ∫ z, (1 - erf ((S - m ϑ t (S, z)) / √(2 * (v ϑ t (S, z) : ℝ))))
                ∂(passageLaw P X S ϑ)

end WantedExt.Biology.BivariateFirstPassageWanted
