/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.Series.RiemannRearrangement

/-!
# Real Fourier coefficients on a symmetric period

For a real number $L$ and a function $h : \mathbb{R} \to \mathbb{R}$, put $q_n = n\pi/L$. This
module defines the real cosine and sine coefficients
$a_n = \frac{1}{L}\int_{-L}^{L} h(t)\cos(q_n t)\,dt$ and
$b_n = \frac{1}{L}\int_{-L}^{L} h(t)\sin(q_n t)\,dt$, the terms of the Fourier series
$\frac{a_0}{2} + \sum_{n \ge 1}\bigl(a_n\cos(q_n t) + b_n\sin(q_n t)\bigr)$ and its partial sums,
truncated at a common index $N$. Nothing here assumes that the series converges; the series
converges in order (`OrderedHasSum`) exactly when its partial sums converge.

## Main definitions

* `cosCoeff`, `sinCoeff`: the coefficients $a_n$ and $b_n$.
* `fourierSeriesTerm`: the terms of the Fourier series at a point.
* `fourierPartialSum`: its partial sums.

## Main results

* `orderedHasSum_fourierSeriesTerm_iff`: the Fourier series converges in order to $s$ exactly
  when its partial sums tend to $s$.

## Implementation notes

The source's setting is $L > 0$ with $h$ of period $2L$; the page adds that $h$ is integrable on
$[-L, L]$. The formulas need none of these conditions, so the definitions take every real $L$ and
every function $h$, with division by $0$ read as $0$.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§4.2.3, pp. 200–201;
  §4.3.1, p. 208)][lebl2026diffyqs]
-/

@[expose] public section

open MeasureTheory Filter Topology
open MathlibExt.Analysis.Series.RiemannRearrangementWanted

namespace MathlibExt.Analysis.Fourier.RealFourierCoefficients

/-- **Cosine coefficients on a symmetric period.** Let $L$ be a real number, let
$h : \mathbb{R} \to \mathbb{R}$ be a function, and put $q_n = n\pi/L$. For every natural number
$n$, the $n$-th cosine coefficient of $h$ is

$$a_n = \frac{1}{L}\int_{-L}^{L} h(t)\cos(q_n t)\,dt,$$

an oriented interval integral for Lebesgue measure, taken to be $0$ when $t \mapsto h(t)\cos(q_n t)$
is not integrable on the interval between $-L$ and $L$, with division by $0$ read as $0$, so that
every coefficient is $0$ when $L = 0$. When $L > 0$ and $h$ has period $2L$ and is integrable on
$[-L, L]$, these are the cosine coefficients of $h$ for the period $2L$; the formula needs none of
these conditions.

Source: introduced here, for the coefficients of a $2L$-periodic function in
[J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§4.3.1, p. 208)][lebl2026diffyqs],
which are stated there for $L > 0$ and $h$ of period $2L$, with no integrability condition. -/
noncomputable def cosCoeff (L : ℝ) (h : ℝ → ℝ) (n : ℕ) : ℝ :=
  1 / L * ∫ t in -L..L, h t * Real.cos ((n : ℝ) * Real.pi / L * t)

/-- **Sine coefficients on a symmetric period.** Let $L$ be a real number, let
$h : \mathbb{R} \to \mathbb{R}$ be a function, and put $q_n = n\pi/L$. For every natural number
$n$, the $n$-th sine coefficient of $h$ is

$$b_n = \frac{1}{L}\int_{-L}^{L} h(t)\sin(q_n t)\,dt,$$

an oriented interval integral for Lebesgue measure, taken to be $0$ when $t \mapsto h(t)\sin(q_n t)$
is not integrable on the interval between $-L$ and $L$, with division by $0$ read as $0$, so that
every coefficient is $0$ when $L = 0$. The Fourier series uses $b_n$ for $n \ge 1$; for $n = 0$ the
formula gives $b_0 = 0$, since $\sin 0 = 0$. When $L > 0$ and $h$ has period $2L$ and is integrable
on $[-L, L]$, these are the sine coefficients of $h$ for the period $2L$; the formula needs none of
these conditions.

Source: introduced here, for the coefficients of a $2L$-periodic function in
[J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§4.3.1, p. 208)][lebl2026diffyqs],
which are stated there for $n \ge 1$, $L > 0$ and $h$ of period $2L$, with no integrability
condition. -/
noncomputable def sinCoeff (L : ℝ) (h : ℝ → ℝ) (n : ℕ) : ℝ :=
  1 / L * ∫ t in -L..L, h t * Real.sin ((n : ℝ) * Real.pi / L * t)

/-- **Terms of the real Fourier series on a symmetric period.** Let $L$ be a real number, let
$h : \mathbb{R} \to \mathbb{R}$ be a function, put $q_n = n\pi/L$, and let $a_n$ and $b_n$ be the
cosine and sine coefficients of $h$, $a_n = \frac{1}{L}\int_{-L}^{L} h(t)\cos(q_n t)\,dt$ and
$b_n = \frac{1}{L}\int_{-L}^{L} h(t)\sin(q_n t)\,dt$, with each integral taken to be $0$ when its
integrand is not integrable on the interval between $-L$ and $L$, and division by $0$ read as $0$.
At a point $t \in \mathbb{R}$, the Fourier series of $h$,

$$\frac{a_0}{2} + \sum_{n=1}^{\infty}\bigl(a_n\cos(q_n t) + b_n\sin(q_n t)\bigr),$$

has the term $c_0(t) = a_0/2$ and, for every $n \ge 1$, the term
$c_n(t) = a_n\cos(q_n t) + b_n\sin(q_n t)$. The series is the sequence of these terms; writing
it does not assume that it converges. When $L > 0$ and $h$ has period $2L$ and is integrable on
$[-L, L]$, this is the Fourier series of $h$ for the period $2L$.

Source: introduced here, for the Fourier series of a $2L$-periodic function in
[J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§4.3.1, p. 208)][lebl2026diffyqs]
and, for the period $2\pi$, in
[J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§4.2.3, p. 200)][lebl2026diffyqs]. -/
noncomputable def fourierSeriesTerm (L : ℝ) (h : ℝ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then cosCoeff L h 0 / 2
  else cosCoeff L h n * Real.cos ((n : ℝ) * Real.pi / L * t) +
    sinCoeff L h n * Real.sin ((n : ℝ) * Real.pi / L * t)

/-- **Partial sums of the real Fourier series on a symmetric period.** Let $L$ be a real number,
let $h : \mathbb{R} \to \mathbb{R}$ be a function, put $q_n = n\pi/L$, and let $a_n$ and $b_n$ be
the cosine and sine coefficients of $h$, $a_n = \frac{1}{L}\int_{-L}^{L} h(t)\cos(q_n t)\,dt$ and
$b_n = \frac{1}{L}\int_{-L}^{L} h(t)\sin(q_n t)\,dt$, with each integral taken to be $0$ when its
integrand is not integrable on the interval between $-L$ and $L$, and division by $0$ read as $0$.
For a natural number $N$ and a point $t \in \mathbb{R}$, the $N$-th partial sum of the Fourier
series of $h$ truncates its cosine and sine terms at the common index $N$:

$$S_N(t) = \frac{a_0}{2} + \sum_{n=1}^{N}\bigl(a_n\cos(q_n t) + b_n\sin(q_n t)\bigr).$$

For $N = 0$ the sum over $n$ is empty and $S_0(t) = a_0/2$.

Source: introduced here, for the Fourier series of a $2L$-periodic function in
[J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§4.3.1, p. 208)][lebl2026diffyqs]. -/
noncomputable def fourierPartialSum (L : ℝ) (h : ℝ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), fourierSeriesTerm L h t n

/-- **Convergence in order of the real Fourier series.** Let $L$ be a real number, let
$h : \mathbb{R} \to \mathbb{R}$ be a function, put $q_n = n\pi/L$, let $a_n$ and $b_n$ be the
cosine and sine coefficients of $h$, with division by $0$ read as $0$, and let $c_n(t)$ be the
terms of its Fourier series at a point $t \in \mathbb{R}$: $c_0(t) = a_0/2$ and
$c_n(t) = a_n\cos(q_n t) + b_n\sin(q_n t)$ for $n \ge 1$. For every real number $s$, the series
$\sum_n c_n(t)$ converges in order to $s$, that is, $\sum_{n=0}^{N-1} c_n(t) \to s$ as
$N \to \infty$, if and only if the partial sums
$S_N(t) = \frac{a_0}{2} + \sum_{n=1}^{N}\bigl(a_n\cos(q_n t) + b_n\sin(q_n t)\bigr)$ tend to $s$
as $N \to \infty$.

Source: derived here. -/
theorem orderedHasSum_fourierSeriesTerm_iff (L : ℝ) (h : ℝ → ℝ) (t s : ℝ) :
    OrderedHasSum (fourierSeriesTerm L h t) s ↔
      Tendsto (fun N => fourierPartialSum L h N t) atTop (𝓝 s) :=
  (tendsto_add_atTop_iff_nat (f := fun N => ∑ n ∈ Finset.range N,
    fourierSeriesTerm L h t n) 1).symm

end MathlibExt.Analysis.Fourier.RealFourierCoefficients
