/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The interior weak form of an equation with a split drift

For a second-order equation on an open set $\Omega \subseteq \mathbb{R}^d$ whose drift is split
into a divergence half and a transport half, this file defines what it means for a $C^1$ function
to satisfy the weak formulation against compactly supported $C^1$ tests.

## Main definitions

* `MathlibExt.Analysis.Distribution.IsInteriorWeakFormSplitDrift`: the weak formulation of the
  interior equation with a split drift.

## Implementation notes

The space $\mathbb{R}^d$ is `EuclideanSpace ℝ (Fin d)` with Lebesgue measure `volume`, and the
partial derivative $\partial_j u(x)$ is the Fréchet derivative of $u$ at $x$ applied to the $j$-th
standard basis vector. The coefficients, the forcing and the field are functions on the whole
space whose values off $\Omega$ are not used. The page's data are conjuncts of the definition:
- $\Omega$ is open;
- $u$ is $C^1$ on $\Omega$;
- each coefficient is measurable on $\Omega$, read as almost everywhere strongly measurable for
  Lebesgue measure restricted to $\Omega$;
- the coefficients are locally bounded on $\Omega$: every point of $\Omega$ has a neighbourhood on
  whose intersection with $\Omega$ all of them are bounded by one constant;
- $f$ is locally integrable on $\Omega$.

The tests are the real $C^1$ functions on $\mathbb{R}^d$ with compact support contained in
$\Omega$, that is, the functions of $C^1_c(\Omega)$ extended by zero. Under these data every
displayed integrand is integrable, so the Bochner integrals are the page's integrals.

## References

* [V. Ivrii, *Partial Differential Equations* (§11.4.1, Example 11.4.1, part 2,
  (11.4.3)–(11.4.4), p. 346) (not read; unverified)][ivrii2021pde]
-/

@[expose] public section

open MeasureTheory

namespace MathlibExt.Analysis.Distribution

/-- **Interior weak form of a split drift.** Let $\Omega\subset\mathbb R^d$ be open and
$u\in C^1(\Omega)$ real. Take locally bounded measurable real coefficients $a_{jk},b_j,c$ and
$f\in L^1_{\mathrm{loc}}(\Omega)$. Consider the interior equation

$$\sum_{j,k}\partial_k(a_{jk}\partial_j u)+\tfrac12\sum_j\bigl[\partial_j(b_j u)+b_j\partial_j
u\bigr]+cu=f.$$

Its weak formulation requires, for every real $\varphi\in C_c^1(\Omega)$,

$$\int_\Omega\!\left[-\sum_{j,k}a_{jk}(\partial_j u)(\partial_k\varphi)+\tfrac12\sum_j
b_j\bigl((\partial_j u)\varphi-u\partial_j\varphi\bigr)+cu\varphi\right]dx=\int_\Omega
f\varphi\,dx.$$

Only the divergence half of the drift transfers its derivative to the test. When the coefficients
$a_{jk},b_j,c$, the forcing $f$ and the field $u$ are smooth on $\Omega$, the identity for every
$C^1_c(\Omega)$ test is equivalent to the differential equation holding at every point of
$\Omega$; with discontinuous coefficients the integral identity does not differentiate any
coefficient. No boundary data are imposed.

Source: [V. Ivrii, *Partial Differential Equations* (§11.4.1, Example 11.4.1, part 2,
(11.4.3)–(11.4.4), p. 346) (not read; unverified)][ivrii2021pde]. -/
def IsInteriorWeakFormSplitDrift {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (c f u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 1 u Ω ∧
    ((∀ j k, AEStronglyMeasurable (a j k) (volume.restrict Ω)) ∧
      (∀ j, AEStronglyMeasurable (b j) (volume.restrict Ω)) ∧
      AEStronglyMeasurable c (volume.restrict Ω)) ∧
    (∀ x ∈ Ω, ∃ U ∈ nhds x, ∃ C : ℝ, ∀ y ∈ U ∩ Ω,
      (∀ j k, |a j k y| ≤ C) ∧ (∀ j, |b j y| ≤ C) ∧ |c y| ≤ C) ∧
    LocallyIntegrableOn f Ω ∧
    ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, (-(∑ j, ∑ k, a j k x * fderiv ℝ u x (EuclideanSpace.single j 1) *
              fderiv ℝ φ x (EuclideanSpace.single k 1)) +
            1 / 2 * ∑ j, b j x * (fderiv ℝ u x (EuclideanSpace.single j 1) * φ x -
              u x * fderiv ℝ φ x (EuclideanSpace.single j 1)) +
            c x * u x * φ x) =
        ∫ x in Ω, f x * φ x

end MathlibExt.Analysis.Distribution
