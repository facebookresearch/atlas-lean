/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Bessel functions of the second kind at integer order

For an integer `n` and a real `x`, the Bessel function of the second kind of order `n` at `x` is
the limit, as the real order `p` tends to `n` through noninteger values, of
`(cos (π p) J_p x - J_{-p} x) / sin (π p)`, where `J` is the Bessel function of the first kind.

## Main definitions

* `MathlibExt.Analysis.SpecialFunctions.besselY`: the Bessel function of the second kind of
  integer order.

## Implementation notes

The Bessel function of the first kind is `MetaMathlibExt.besselJ`, which takes a real order and a
complex argument and has complex values; the real point `x` enters as a complex number, so
`besselY n x` is complex. The limit through noninteger orders is `limUnder` along the filter
`𝓝[{p | ∀ k : ℤ, p ≠ k}] n` of neighbourhoods of `n` within the nonintegers. Where that limit
does not exist, `limUnder` returns an unspecified value; the existence of the limit is not proved
here. The definition takes any real `x`; the function is considered for `x > 0`.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
  (§7.3.3, p. 348) (not read; unverified)][leblDiffyQsV611]
-/

@[expose] public section

open Filter Topology Real

namespace MathlibExt.Analysis.SpecialFunctions

/-- **Bessel function of the second kind at integer order.** For $n \in \mathbb Z$ and $x > 0$,
the Bessel function of the second kind of order $n$ is defined by the order limit

$$Y_n(x) = \lim_{p \to n} \frac{\cos(\pi p) J_p(x) - J_{-p}(x)}{\sin(\pi p)}.$$

The argument $x$ stays fixed while the real parameter $p$ approaches $n$ through noninteger
orders. Both $J$ terms are Bessel functions of the first kind. Here the Bessel function of the
first kind has complex values, so $Y_n(x)$ is a complex number; the definition takes any real $x$;
and where the limit does not exist the value is unspecified. The definition does not assert that
the limit exists.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§7.3.3, p. 348) (not read; unverified)][leblDiffyQsV611]. -/
noncomputable def besselY (n : ℤ) (x : ℝ) : ℂ :=
  limUnder (𝓝[{p : ℝ | ∀ k : ℤ, p ≠ k}] (n : ℝ)) fun p : ℝ =>
    ((Real.cos (π * p) : ℂ) * MetaMathlibExt.besselJ p x - MetaMathlibExt.besselJ (-p) x) /
      (Real.sin (π * p) : ℂ)

end MathlibExt.Analysis.SpecialFunctions
