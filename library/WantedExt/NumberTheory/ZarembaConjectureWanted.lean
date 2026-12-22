/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Rat.Defs

/-!
# Zaremba's conjecture at bound five

Records Zaremba's conjecture that every integer $d \ge 2$ is the reduced denominator of a finite
simple continued fraction $[0; a_1, \dots, a_k]$ whose partial quotients all lie in
$\{1, 2, 3, 4, 5\}$ (optimization constant `58a`, $C_{58} = 5$).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ZarembaConjectureWanted

/-- **Rational evaluator for a finite continued fraction.** Given a list of natural numbers
$[a_1, \dots, a_k]$, `cfRat [a₁, ..., aₖ]` evaluates
$\frac{1}{a_1 + \frac{1}{a_2 + \dots}}$ in $\mathbb{Q}$ recursively by
`cfRat [] = 0` and `cfRat (a :: l) = 1 / (a + cfRat l)` (zero entries can yield values outside
$[0, 1]$ or trigger Lean's totalized division `1 / 0 = 0`, e.g. `cfRat [0, 2] = 2` and
`cfRat [0] = 0`). When $l$ is nonempty and every $a_i \ge 1$, `cfRat l` lies in $(0, 1]$ (with
`cfRat [1] = 1` and `cfRat l ∈ (0, 1)` whenever $l \ne [1]$) and its reduced denominator is
`(cfRat l).den`. -/
def cfRat : List ℕ → ℚ
  | [] => 0
  | a :: l => 1 / ((a : ℚ) + cfRat l)

/-- **Zaremba's conjecture at bound five.** Every integer $d \ge 2$ is the reduced denominator
`(cfRat l).den` of a finite simple continued fraction $[0; a_1, \dots, a_k]$ (`cfRat l`) whose
partial quotients all satisfy $1 \le a_i \le 5$. Both finite continued-fraction expansions of a
rational (with or without a trailing $1$) are permitted, matching the standard semigroup
$\Gamma_5$ formulation (for example, $5/6 = [0; 1, 4, 1]$ is allowed). Since `cfRat [] = 0` and
`cfRat [1] = 1` both have denominator $1$, any list witnessing $d \ge 2$ automatically yields a
reduced fraction $b/d \in (0, 1)$.

Under this convention $A = 4$ still fails at $d = 54$ and $d = 150$ (direct finite check), giving
$C_{58} \ge 5$, so this statement is equivalent to Zaremba's conjecture $C_{58} = 5$. As of
13 December 2026, *Optimization Constants in Mathematics* (constant 58a, commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`) records density-one theorems for
$A = 50$ (Bourgain and Kontorovich, 2014) and $A = 5$ (Huang, 2015), and notes an unrefereed
preprint claiming a large unspecified finite bound $M < \infty$ (Zhang, arXiv:2605.02518, May
2026), while $C_{58} = 5$ remains open; this `theorem_wanted` target neither proves nor assumes
it.

Source: J. Bourgain and A. Kontorovich, *On Zaremba's conjecture*, Ann. of Math. **180**(1)
(2014), 137–196, https://doi.org/10.4007/annals.2014.180.1.3; S.-Y. Huang, *An improvement to
Zaremba's conjecture*, Geom. Funct. Anal. **25** (2015), 860–914,
https://doi.org/10.1007/s00039-015-0327-6; X. Zhang, *Expansion in
$\mathrm{SL}_2(\mathbb{Z}/q\mathbb{Z})$ and Zaremba's conjecture*, arXiv:2605.02518 (2026,
preprint); D. Davis, P. Ivanisvili, T. Tao and contributors, *Optimization Constants in
Mathematics* (2026), constant 58a at commit `e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/58a.md. -/
public theorem_wanted zarembaConjecture (d : ℕ) (hd : 2 ≤ d) :
    ∃ l : List ℕ, (∀ a ∈ l, 1 ≤ a ∧ a ≤ 5) ∧ (cfRat l).den = d

end MathlibExt.NumberTheory.ZarembaConjectureWanted
