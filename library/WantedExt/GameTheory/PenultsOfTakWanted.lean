/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import MathlibExt.GameTheory.PenultsOfTak.CrossNonempty
public import MathlibExt.GameTheory.PenultsOfTak.DualPenultBound
public import MathlibExt.GameTheory.PenultsOfTak.FifthBound
public import MathlibExt.GameTheory.PenultsOfTak.LargestPenult
public import MathlibExt.GameTheory.PenultsOfTak.TicParity
public import MathlibExt.GameTheory.PenultsOfTak.VariableDiamond
public import MathlibExt.GameTheory.PenultsOfTak.WeightedCrossBound
public import MathlibExt.GameTheory.PenultsOfTakImpartialTakNotFirstPlayerWinsOfEven

namespace MetaMathlibExt

@[expose] public section

/-- **Impartial Tak penults with about $n^2/3$ tokens.** Impartial Tak is the placement game on
the $n \times n$ board whose play ends once the tokens contain a road. For every $n \ge 6$ there
is an Impartial Tak penult $S$ on the $n \times n$ board whose number of tokens $|S|$ satisfies
$3|S| + 8 = n^2 + 4n$ if $n \equiv 1$ or $4 \pmod 6$, $3|S| + 12 = n^2 + 4n$ if
$n \equiv 2$ or $3 \pmod 6$, $3|S| + 16 = n^2 + 6n$ if $n \equiv 5 \pmod 6$, and
$3|S| + 18 = n^2 + 6n$ if $n \equiv 0 \pmod 6$.

That is, $|S|$ is $n^2/3 + 4n/3 - 8/3$, $n^2/3 + 4n/3 - 4$, $n^2/3 + 2n - 16/3$ and
$n^2/3 + 2n - 6$ in the four cases.

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Proposition 7 (`integers-2025-G1-prop-7`). -/
public theorem_wanted impartialTak_exists_snake_penult {n : ℕ} (hn : 6 ≤ n) :
    ∃ S : Finset (Fin n × Fin n), placementPenult takHasRoad S ∧
      (n % 6 = 1 ∨ n % 6 = 4 → 3 * S.card + 8 = n ^ 2 + 4 * n) ∧
      (n % 6 = 2 ∨ n % 6 = 3 → 3 * S.card + 12 = n ^ 2 + 4 * n) ∧
      (n % 6 = 5 → 3 * S.card + 16 = n ^ 2 + 6 * n) ∧
      (n % 6 = 0 → 3 * S.card + 18 = n ^ 2 + 6 * n)

end

end MetaMathlibExt
