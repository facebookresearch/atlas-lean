/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.AlternationTrading
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import MathlibExt.Analysis.SpecialFunctions.Trigonometric.TwoMulCosPiDivSeven

/-!
# The limit of alternation-trading proofs

This module states, as a target, that for $c > 1$ the rules R0, R1 and R2 of alternation-trading
proofs give a refutation for the exponent $c$ exactly when $c < 2\cos(\pi/7)$. Refutations are
those of `Cslib.Complexity.AlternationTrading.IsRefutation`.

## Main statements

- `Cslib.Complexity.AlternationTrading.exists_isRefutation_iff_lt_two_mul_cos_pi_div_seven`

## References

- [S. Buss and R. Williams, *Limits on alternation-trading proofs for time-space lower bounds*
  (Theorem 1.1) (not read; unverified)][buss2015alternation]
-/

@[expose] public section

namespace Cslib.Complexity.AlternationTrading

/-- **Alternation-trading proofs stop at exponent $2\cos(\pi/7)$.** Let $c$ be a real number with
$c > 1$. There is a refutation for $c$ if and only if $c < 2\cos(\pi/7)$. Here a refutation for
$c$ is a list of lines that is a derivation for the exponent $c$ (each line follows from the one
before by the rule R0, initial speedup, the rule R1, speedup, or the rule R2, slowdown, or by a
dual form of R1 or R2, and every line strictly between the first and the last has at least one
quantifier block) whose first line ${}^{1}\mathrm{DTS}(n^a)$ and last line
${}^{1}\mathrm{DTS}(n^b)$ have no quantifier block and satisfy $b < a$ (`IsRefutation`). The
exponent $c$ is that of the hypothesis $\mathrm{SAT} \in \mathrm{DTS}(n^c)$ and enters only
through R2. The rules act on the exponents of lines, and the classes of languages that lines
stand for play no part, so this statement is about derivations, not about SAT itself.

For $c > 1$, the condition $c < 2\cos(\pi/7)$ is equivalent to $c^3 - c^2 - 2c + 1 < 0$
(`Real.lt_two_mul_cos_pi_div_seven_iff_cubic_neg`).

Source: [S. Buss and R. Williams, *Limits on alternation-trading proofs for time-space lower
bounds* (Theorem 1.1) (not read; unverified)][buss2015alternation]. -/
public theorem_wanted exists_isRefutation_iff_lt_two_mul_cos_pi_div_seven {c : ℝ} (hc : 1 < c) :
    (∃ lines : List Line, IsRefutation c lines) ↔ c < 2 * Real.cos (Real.pi / 7)

end Cslib.Complexity.AlternationTrading
