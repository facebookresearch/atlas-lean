/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.KingmanSigned.BirkhoffPointwise

/-!
# Birkhoff's ergodic theorem on an invariant set of finite measure

Let $T$ preserve a measure $\mu$ of any total mass, not necessarily $\sigma$-finite, and let $f$ be
a real $\mu$-integrable function. On a measurable set $E$ with $T^{-1}(E) = E$ and
$\mu(E) < \infty$, the Birkhoff averages of $f$ converge $\mu$-almost everywhere, their limit is
integrable on $E$, and it has the same integral over $E$ as $f$.

## Main results

* `MathlibExt.Dynamics.Ergodic.tendsto_and_setIntegral_birkhoffLimit_of_measure_ne_top`: the
  three claims above, for the Birkhoff limit `birkhoffLimit T f` of
  `MathlibExt/Dynamics/Ergodic/KingmanSigned/BirkhoffPointwise.lean`.

## Implementation notes

The restriction $\mu|_E$ of $\mu$ to $E$ is a finite measure, and $T$ preserves it, because
$T^{-1}(E) = E$ (Mathlib's `MeasureTheory.MeasurePreserving.restrict_preimage`). The pointwise
ergodic theorem for finite measures in `BirkhoffPointwise.lean` then applies to $\mu|_E$.

## References

* [Y. Benoist and F. Paulin, *Systèmes dynamiques élémentaires* (§4.2, Théorème 4.3,
  p. 29)][benoist2010systemes]
* [F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et
  différentiables* (p. 10; §0.2, p. 15; §2.2, Théorème 2.2, pp. 40–41)][paulin2026ergodic]
  (not read; unverified)
-/

@[expose] public section

open MeasureTheory Filter StatMech.BirkhoffAE
open scoped Topology ENNReal

namespace MathlibExt.Dynamics.Ergodic

/-- **Birkhoff's ergodic theorem on an invariant set of finite measure.** Let
$(X, \mathcal{B}, \mu)$ be a measure space, where $\mu(X)$ may be infinite and $\mu$ need not be
$\sigma$-finite, let $T \colon X \to X$ be a measurable map that preserves $\mu$, and let
$f \colon X \to \mathbb{R}$ be $\mu$-integrable. For $n \ge 1$ let
$A_n f(x) = \frac{1}{n} \sum_{k=0}^{n-1} f(T^k x)$ be the Birkhoff averages of $f$, and let
$\tilde f(x)$ be their upper limit as $n \to \infty$, read as a real number (and as $0$ where it is
infinite). Let $E \in \mathcal{B}$ satisfy $T^{-1}(E) = E$ and $\mu(E) < \infty$. Then:

- for $\mu$-almost every $x \in E$, the averages $A_n f(x)$ converge to $\tilde f(x)$;
- $\tilde f$ is integrable on $E$;
- $\displaystyle \int_E f \, d\mu = \int_E \tilde f \, d\mu$, where $\int_E$ is the integral
  against the restriction of $\mu$ to $E$.

Source: [Y. Benoist and F. Paulin, *Systèmes dynamiques élémentaires* (§4.2, Théorème 4.3 (i),
(iii) and (v), p. 29)][benoist2010systemes] and [F. Paulin, *Introduction à la théorie ergodique
et aux systèmes dynamiques topologiques et différentiables* (§2.2, Théorème 2.2 (1), (3) and (5),
pp. 40–41)][paulin2026ergodic], which state this, with almost-everywhere convergence on all of
$X$ and integrability of $\tilde f$ on all of $X$, for every function in $L^1(X, \mu)$. -/
theorem tendsto_and_setIntegral_birkhoffLimit_of_measure_ne_top {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X → X} {f : X → ℝ} (hT : MeasurePreserving T μ μ) (hf : Integrable f μ)
    {E : Set X} (hEm : MeasurableSet E) (hE : IsInvariantSet T E) (hμE : μ E ≠ ∞) :
    (∀ᵐ x ∂μ, x ∈ E →
      Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop (𝓝 (birkhoffLimit T f x))) ∧
    IntegrableOn (birkhoffLimit T f) E μ ∧
    ∫ x in E, f x ∂μ = ∫ x in E, birkhoffLimit T f x ∂μ := by
  have : IsFiniteMeasure (μ.restrict E) := isFiniteMeasure_restrict.2 hμE
  have hTE : MeasurePreserving T (μ.restrict E) (μ.restrict E) := by
    have h := hT.restrict_preimage hEm
    rwa [isInvariantSet_iff_preimage_eq.1 hE] at h
  have hfE : Integrable f (μ.restrict E) := hf.restrict
  refine ⟨(ae_restrict_iff' hEm).1 (tendsto_birkhoffAverage_ae hTE hfE),
    integrable_birkhoffLimit hTE hfE, ?_⟩
  have h := setIntegral_birkhoffLimit hTE hfE MeasurableSet.univ
    (isInvariantSet_iff_preimage_eq.2 Set.preimage_univ)
  simpa only [Measure.restrict_univ] using h

end MathlibExt.Dynamics.Ergodic
