/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Piecewise smooth functions on a closed interval

A real function is piecewise smooth on $[a, b]$ when a finite subdivision
$a = t_0 < \dots < t_k = b$ cuts $[a, b]$ into open pieces on each of which the function is
continuously differentiable, with finite limits of the function and of its derivative at both ends
of each piece, taken from inside the piece. The values at the subdivision points are not
constrained, so a piecewise smooth function may jump there, as a square wave does, or have a
corner there, as the absolute value does.

## Main definitions

* `IsPiecewiseSmooth`: piecewise smooth functions on $[a, b]$.

## Implementation notes

The definition takes every pair of real endpoints, while the source works on a closed interval
$[a, b]$. The source first calls a function piecewise continuous when it is continuous on the open
pieces of such a subdivision and has finite one-sided limits at its points, and then calls it
piecewise smooth when, in addition, it is differentiable outside a finite set of points and its
derivative is piecewise continuous. The definition here asks instead, on the open pieces of a
single subdivision, for continuous differentiability and for finite one-sided limits of the
function and of its derivative.

The one-sided limits are taken along `𝓝[Ioo (t j.castSucc) (t j.succ)]` at the two ends of the
piece, the derivative is Mathlib's `deriv`, and continuous differentiability on the open piece is
`ContDiffOn ℝ 1`.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
  (§4.3.2, pp. 210–211)][lebl2026diffyqs]
-/

@[expose] public section

open Filter Set Topology

namespace MathlibExt.Analysis.Fourier

/-- **Piecewise smooth function on a closed interval.** Let $a, b \in \mathbb{R}$ and let
$f : \mathbb{R} \to \mathbb{R}$. The function $f$ is piecewise smooth on $[a, b]$ if there are a
natural number $k$ and real numbers $a = t_0 < t_1 < \dots < t_k = b$ such that, for every $j$ with
$1 \le j \le k$, $f$ is continuously differentiable on the open interval $(t_{j-1}, t_j)$, and
$f$ and its derivative $f'$ have finite limits as the variable tends to $t_{j-1}$ and to $t_j$
from inside $(t_{j-1}, t_j)$. The conditions concern only the open intervals $(t_{j-1}, t_j)$: the
values of $f$ at the points $t_j$ and outside $(a, b)$ are not constrained. The number $k = 0$ is
allowed, which forces $a = b$ and leaves no open interval; when $b < a$ there is no such
subdivision.

Source: introduced here, for the piecewise smooth functions of [J. Lebl, *Notes on Diffy Qs:
Differential Equations for Engineers* (§4.3.2, p. 211)][lebl2026diffyqs], which are defined there
for functions on a closed interval $[a, b]$. -/
def IsPiecewiseSmooth (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ (k : ℕ) (t : Fin (k + 1) → ℝ), t 0 = a ∧ t (Fin.last k) = b ∧ StrictMono t ∧
    ∀ j : Fin k, ContDiffOn ℝ 1 f (Ioo (t j.castSucc) (t j.succ)) ∧
      (∃ l, Tendsto f (𝓝[Ioo (t j.castSucc) (t j.succ)] (t j.castSucc)) (𝓝 l)) ∧
      (∃ l, Tendsto f (𝓝[Ioo (t j.castSucc) (t j.succ)] (t j.succ)) (𝓝 l)) ∧
      (∃ l, Tendsto (deriv f) (𝓝[Ioo (t j.castSucc) (t j.succ)] (t j.castSucc)) (𝓝 l)) ∧
      (∃ l, Tendsto (deriv f) (𝓝[Ioo (t j.castSucc) (t j.succ)] (t j.succ)) (𝓝 l))

end MathlibExt.Analysis.Fourier
