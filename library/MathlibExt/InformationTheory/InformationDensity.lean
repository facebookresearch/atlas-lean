/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Information density

For a measure $P$ on a product $X \times Y$ with marginals $P_X$ and $P_Y$, and a measure $\mu$ on
$X \times Y$, the information density compares the density of $P$ with respect to $\mu$ with that
of the product $P_X P_Y$ of the marginals. It is the logarithm of their ratio where both are
positive, $+\infty$ where only the density of $P$ is positive, $-\infty$ where only that of
$P_X P_Y$ is positive, and $0$ where both vanish, a function with values in $[-\infty, +\infty]$.

## Main definitions

* `InformationTheory.informationDensity`: the information density of `P` with respect to `μ`, in a
  base `b`.

## Main statements

* `InformationTheory.informationDensity_ae_eq_llr`: when `P` is finite, `P ≪ P_X P_Y` and `μ` is
  σ-finite with `P_X P_Y ≪ μ`, the information density is `P`-almost everywhere the log-likelihood
  ratio `MeasureTheory.llr P (P_X P_Y)` divided by `Real.log b`.

## Implementation notes

The densities are Mathlib's Radon–Nikodym derivatives `Measure.rnDeriv` with respect to `μ`, read
as real numbers by `ENNReal.toReal` (a value `∞` becomes `0`). The definition takes no hypotheses on
`P`, `μ` or `b`. For finite alphabets, `InformationTheory.channelInformationDensity` and
`informationDensityFrom` are real-valued versions in base 2, built from probability mass functions.

## References

* [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*
  (§18.1)][polyanskiy2024itbook]
-/

@[expose] public section

open MeasureTheory

namespace InformationTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Information density.** Let $X$ and $Y$ be measurable spaces, let $P$ and $\mu$ be measures on
$X \times Y$, let $P_X$ and $P_Y$ be the marginals of $P$ on $X$ and on $Y$, and let $P_X P_Y$ be
their product measure on $X \times Y$, with Mathlib's convention for products: when $P_Y$ is
s-finite, $P_X P_Y$ is the measure $E \mapsto \int_X P_Y(\{y : (x, y) \in E\}) \, P_X(dx)$ on
measurable sets $E$, so that $(P_X P_Y)(A \times B) = P_X(A) \, P_Y(B)$, and when $P_Y$ is not
s-finite, $P_X P_Y$ is the zero measure. Let $f$ and $\bar f$ be the Radon–Nikodym derivatives of
$P$ and of $P_X P_Y$ with respect to $\mu$, that is, the densities with respect to $\mu$ of the
parts of these measures that are absolutely continuous with respect to $\mu$ (taken to be $0$ when
no Lebesgue decomposition with respect to $\mu$ exists), with a value $+\infty$ read as $0$, so
that $f$ and $\bar f$ take values in $[0, \infty)$. Here $f$ and $\bar f$ are the particular
functions that Mathlib's Radon–Nikodym derivative chooses, not arbitrary versions of these
densities, so the value of the information density at a given point depends on that choice. For
a real number $b$, the information density of $P$ with respect to $\mu$, in base $b$, is the
function $i : X \times Y \to [-\infty, +\infty]$ given by
$$i(x, y) = \begin{cases} \log_b \dfrac{f(x, y)}{\bar f(x, y)}, & f(x, y) > 0 \text{ and }
\bar f(x, y) > 0, \\ +\infty, & f(x, y) > 0 \text{ and } \bar f(x, y) = 0, \\ -\infty,
& f(x, y) = 0 \text{ and } \bar f(x, y) > 0, \\ 0, & f(x, y) = \bar f(x, y) = 0, \end{cases}$$
where $\log_b t = \ln t / \ln b$, with the conventions $\ln 0 = 0$, $\ln s = \ln |s|$ for $s < 0$
and $s / 0 = 0$.

Source: introduced here for all measures $P$ and $\mu$ and every real $b$, as the information
density of [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning* (§18.1,
Definition 18.1 and (18.2), p. 351; the function $\operatorname{Log}$, (2.10),
p. 25)][polyanskiy2024itbook], which is defined there for a joint distribution $P$ and a measure
$\mu$ dominating $P$ and $P_X P_Y$, with logarithms to a common base. -/
noncomputable def informationDensity (b : ℝ) (P μ : Measure (X × Y)) (z : X × Y) : EReal :=
  if 0 < (P.rnDeriv μ z).toReal then
    if 0 < ((P.fst.prod P.snd).rnDeriv μ z).toReal then
      ((Real.logb b ((P.rnDeriv μ z).toReal / ((P.fst.prod P.snd).rnDeriv μ z).toReal) : ℝ) :
        EReal)
    else ⊤
  else if 0 < ((P.fst.prod P.snd).rnDeriv μ z).toReal then ⊥ else 0

/-- **Information density as a log-likelihood ratio.** Let $X$ and $Y$ be measurable spaces, let
$P$ be a finite measure on $X \times Y$ with marginals $P_X$ and $P_Y$, and suppose that $P$ is
absolutely continuous with respect to the product measure $P_X P_Y$. Let $\mu$ be a σ-finite
measure on $X \times Y$ with respect to which $P_X P_Y$ is absolutely continuous, and let $b$ be a
real number. Then for $P$-almost every $(x, y)$ the information density of $P$ with respect to
$\mu$, in base $b$, is the real number
$$\ln \frac{dP}{d(P_X P_Y)}(x, y) \Big/ \ln b,$$
where $\frac{dP}{d(P_X P_Y)}$ is the Radon–Nikodym derivative of $P$ with respect to $P_X P_Y$,
with $\ln b$ read as $\ln |b|$ for $b < 0$ and the quotient read as $0$ when $\ln b = 0$.

Source: derived here. [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*
(§18.1, p. 351)][polyanskiy2024itbook] states the case of a joint distribution $P$ with
$P \ll P_X P_Y$, as the identity $i = \log \frac{dP}{d(P_X P_Y)}$ with $\log 0 = -\infty$. -/
theorem informationDensity_ae_eq_llr (b : ℝ) {P μ : Measure (X × Y)} [IsFiniteMeasure P]
    [SigmaFinite μ] (hQ : P.fst.prod P.snd ≪ μ) (hPQ : P ≪ P.fst.prod P.snd) :
    informationDensity b P μ =ᵐ[P]
      fun z => ((llr P (P.fst.prod P.snd) z / Real.log b : ℝ) : EReal) := by
  have h1 := Measure.rnDeriv_eq_div (hPQ.trans hQ) hQ
  have h2 : ∀ᵐ z ∂(P.fst.prod P.snd), 0 < (P.fst.prod P.snd).rnDeriv μ z :=
    Measure.rnDeriv_pos hQ
  have h3 : ∀ᵐ z ∂(P.fst.prod P.snd), (P.fst.prod P.snd).rnDeriv μ z < ⊤ :=
    hQ.ae_le (Measure.rnDeriv_lt_top _ μ)
  have h4 : ∀ᵐ z ∂(P.fst.prod P.snd), P.rnDeriv μ z < ⊤ :=
    hQ.ae_le (Measure.rnDeriv_lt_top P μ)
  filter_upwards [hPQ.ae_le h1, hPQ.ae_le h2, hPQ.ae_le h3, hPQ.ae_le h4,
    Measure.rnDeriv_pos hPQ] with z e1 e2 e3 e4 e5
  have hf : P.rnDeriv μ z ≠ 0 := by
    intro h
    rw [e1, h, ENNReal.zero_div] at e5
    exact lt_irrefl 0 e5
  have hfr : 0 < (P.rnDeriv μ z).toReal := ENNReal.toReal_pos hf e4.ne
  have hgr : 0 < ((P.fst.prod P.snd).rnDeriv μ z).toReal := ENNReal.toReal_pos e2.ne' e3.ne
  simp only [informationDensity, hfr, hgr, ↓reduceIte]
  rw [llr, e1, ENNReal.toReal_div, Real.logb]

end InformationTheory
