/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.DissipativeSystem
public import MathlibExt.Analysis.Numerical.GStability

/-!
# From one-leg solutions to multistep solutions

For an autonomous field and a fixed step, suppose a sequence satisfies the one-leg
relation at every index. Write `s = σ(1) ≠ 0`. The normalized weighted states
`zₙ = σ(E)yₙ / s`, where `E` shifts the sequence forward by one place, satisfy the
ordinary multistep recurrence at every index. Its right side weights the individual
field values at the shifted states of `z`. The starting values of `z` can differ from
those of `y`.

Süli writes `zₙ = σ(E)yₙ`. The convention in `LinearMultistepData.IsOneLegStep`
divides both coefficient lists by `s` before applying the one-leg formula.
It allows either sign of `s` and recovers the printed map when `s = 1`.

Contractivity need not carry over. In the roadmap example, the scalar field
`f(x) = -max(x, 0)` is dissipative. The implicit midpoint rule has G-stability
witness `G = [1]`, yet a trapezium step of size 6 takes 1 to −2 and 0 to 0,
doubling the distance.

## References

* [E. Süli, *Numerical Solution of Ordinary Differential Equations*, University of
  Oxford, 2 March 2022, §5, (93) and (95)–(96) on p. 60, the unnumbered calculation
  after the operator form of (96) and Definition 17 on p. 61, and Exercise 29 on
  p. 77 for the unit G witness][suli2022numerical].
-/
