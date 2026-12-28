/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OneModDivisorDensity.Basic
import MathlibExt.NumberTheory.OneModDivisorDensity.Subcritical
import MathlibExt.NumberTheory.OneModDivisorDensity.Supercritical

/-!
# The threshold for divisors congruent to one

The density tends to zero below the reciprocal of the natural logarithm of two, and to one above
it. No assertion is made at the critical exponent.

## References

* [R. R. Hall, *On some conjectures of Erdős in Astérisque, I* (pp. 313–319)][hall1992asterisque].
-/

namespace MathlibExt.NumberTheory.OneModDivisorDensityErdosProblem697Wanted

open MathlibExt.NumberTheory.OneModDivisorDensity

/--
**Threshold 1/log 2 for divisors congruent to one modulo m.**
For every real $\alpha < 1/\log 2$, $\delta(m, \alpha) \to 0$ as $m \to \infty$, and for every real
$\alpha > 1/\log 2$, $\delta(m, \alpha) \to 1$, where $\delta(m, \alpha)$ is the natural density of
the natural numbers divisible by some $d \equiv 1 \pmod m$ with $1 < d < \exp(m^\alpha)$ (the limit
of the proportion among $0, \dots, N-1$, which exists since the set is periodic).

It asserts the proposition [Erdős Problem 697 (density of multiples of divisors congruent to
one)](one-mod-divisor-density-threshold.md).

Sources:
- T. F. Bloom, Erdős Problems, Problem #697, https://www.erdosproblems.com/697 (page read 11
  December 2026, in a stored copy of 28 November 2026; records: "This was proved in the affirmative
  with $\beta=1/\log 2$ by Hall [Ha92].").
- R. R. Hall, On some conjectures of P. Erdős in Astérisque. I, J. Number Theory 42 (1992), 313–319.
-/
public theorem oneModDivisorDensityThreshold_holds : oneModDivisorDensityThreshold :=
  ⟨fun _ h => tendsto_oneModDensity_zero h, fun _ h => tendsto_oneModDensity_one h⟩

end MathlibExt.NumberTheory.OneModDivisorDensityErdosProblem697Wanted
