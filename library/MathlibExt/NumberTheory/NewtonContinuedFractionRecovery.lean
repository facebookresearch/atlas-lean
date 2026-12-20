/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

/-!
# Recovering an exact rational root from a Newton approximation

Starting at zero, perform two Newton steps in rational arithmetic. The canonical
continued fraction has a twelve-term prefix just before the large quotient 103.
The corresponding convergent is an exact root of the original polynomial.

## References

* William Stein, *Elementary Number Theory: Primes, Congruences, and Secrets*, §5.6,
  pp. 116–117, <https://wstein.org/ent/ent.pdf>.
-/

namespace MathlibExt.NumberTheory

/-- **Recovering the rational root 9495/3847 after two Newton steps.**
For $f(X)=3847X^2-14808904X+36527265$, start at zero and iterate $x\mapsto x-f(x)/f'(x)$
twice. The first thirteen partial quotients of the regular continued fraction of the result
are $2,2,7,2,1,5,1,1,1,1,1,1,103$. The convergent with index $11$ (counting from $0$), the value
of the twelve-term prefix $[2;2,7,2,1,5,1,1,1,1,1,1]$, is $9495/3847$, and substituting it in
$f$ gives exactly zero.

Source: William Stein, *Elementary Number Theory: Primes, Congruences, and Secrets*, §5.6
and Sage Example 5.6.1, pp. 116–117, <https://wstein.org/ent/ent.pdf>. Stein gives numerical
Newton approximations and the exact recovered fraction; the iteration here is exact. -/
public theorem newton_continued_fraction_recovery_example :
    let f (x : ℚ) := 3847 * x ^ 2 - 14808904 * x + 36527265
    let step (x : ℚ) := x - f x / (7694 * x - 14808904)
    let x := step (step 0)
    let G := GenContFract.of x
    ((List.range 13).map fun i ↦ (GenContFract.IntFractPair.stream x i).map (·.b)) =
        ([2,2,7,2,1,5,1,1,1,1,1,1,103] : List ℤ).map some ∧
      G.convs 11 = 9495 / 3847 ∧ f (G.convs 11) = 0 := by
  decide +kernel

end MathlibExt.NumberTheory
